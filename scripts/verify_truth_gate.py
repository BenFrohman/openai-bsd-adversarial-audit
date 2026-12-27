#!/usr/bin/env python3
"""Verify the Semantics.lean Truth Gate and axiom log for openai-bsd-adversarial-audit."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_PROOF_TOKENS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"^\s*axiom\s+", "custom axiom declaration"),
]


def extract_def_block(text: str, name: str) -> str:
    pattern = rf"(def\s+{re.escape(name)}\s*:.*?)(?=\n(?:/--|--|def |theorem |lemma |end |$))"
    m = re.search(pattern, text, flags=re.S)
    if not m:
        raise ValueError(f"Could not find definition '{name}' in Semantics.lean")
    return m.group(1).strip()


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_lean_sources(root: Path) -> list[str]:
    errors: list[str] = []
    for lean_file in sorted(root.rglob("*.lean")):
        if ".lake" in lean_file.parts:
            continue
        content = lean_file.read_text(encoding="utf-8")
        # Strip block comments /- ... -/ and line comments -- ...
        stripped = re.sub(r"/-.*?-/", "", content, flags=re.S)
        stripped = re.sub(r"--.*", "", stripped)
        for pat, label in FORBIDDEN_PROOF_TOKENS:
            if re.search(pat, stripped, flags=re.M):
                errors.append(f"{lean_file.relative_to(root)}: forbidden token '{label}'")
    return errors


def verify_lock(root: Path) -> list[str]:
    errors: list[str] = []
    sem_path = root / "Semantics.lean"
    lock_path = root / "truth-gate.lock.json"
    tc_path = root / "lean-toolchain"

    if not sem_path.exists():
        return ["Missing Semantics.lean"]
    if not lock_path.exists():
        return ["Missing truth-gate.lock.json"]

    sem_text = sem_path.read_text(encoding="utf-8")
    lock = json.loads(lock_path.read_text(encoding="utf-8"))

    formal_block = extract_def_block(sem_text, "formal_claim")
    paper_block = extract_def_block(sem_text, "paper_claim")

    if "formal_claim" in paper_block:
        errors.append("paper_claim must not reference or alias formal_claim")

    corr_match = re.search(
        r"theorem\s+intended_correspondence\s*:\s*formal_claim\s*↔\s*paper_claim\s*:=(.*?)(?=\n(?:/--|theorem |def |end |$))",
        sem_text,
        flags=re.S,
    )
    if not corr_match:
        errors.append("Missing theorem intended_correspondence : formal_claim ↔ paper_claim")
    else:
        corr_body = corr_match.group(1)
        if re.search(r"\bIff\.rfl\b|\brfl\b", corr_body):
            errors.append("intended_correspondence must not use Iff.rfl or rfl")

    paper_rel = lock.get("paper_path", "paper/main.tex")
    paper_file = root / paper_rel
    if not paper_file.exists():
        errors.append(f"Missing paper file: {paper_rel}")
    else:
        actual_paper_sha = sha256_file(paper_file)
        if lock.get("paper_sha256") != actual_paper_sha:
            errors.append(
                f"paper_sha256 mismatch: lock={lock.get('paper_sha256')} actual={actual_paper_sha}"
            )
        if actual_paper_sha not in sem_text:
            errors.append("Semantics.lean doc comment must carry the exact paper SHA-256")

    actual_formal_sha = sha256_text(formal_block)
    actual_paper_claim_sha = sha256_text(paper_block)
    if lock.get("formal_claim_sha256") != actual_formal_sha:
        errors.append(
            f"formal_claim_sha256 mismatch: lock={lock.get('formal_claim_sha256')} actual={actual_formal_sha}"
        )
    if lock.get("paper_claim_sha256") != actual_paper_claim_sha:
        errors.append(
            f"paper_claim_sha256 mismatch: lock={lock.get('paper_claim_sha256')} actual={actual_paper_claim_sha}"
        )

    if tc_path.exists():
        actual_tc = tc_path.read_text(encoding="utf-8").strip()
        if lock.get("toolchain") != actual_tc:
            errors.append(f"toolchain mismatch: lock={lock.get('toolchain')} actual={actual_tc}")

    errors.extend(check_lean_sources(root))
    return errors


def verify_axiom_log(log_path: Path) -> list[str]:
    errors: list[str] = []
    text = log_path.read_text(encoding="utf-8")
    # Collapse multiline axiom lists
    matches = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text, flags=re.S)
    if len(matches) < 13:
        errors.append(f"Expected at least 13 audited theorems in axiom log, found {len(matches)}")
    for thm, ax_str in matches:
        axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
        extra = axioms - ALLOWED_AXIOMS
        if extra:
            errors.append(f"{thm}: non-standard axioms detected: {sorted(extra)}")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Semantics.lean Truth Gate.")
    parser.add_argument("--root", default=".", help="Repository root directory")
    parser.add_argument("--axiom-log", default=None, help="Path to captured AxiomAudit.lean output")
    parser.add_argument("--print-hashes", action="store_true", help="Print computed hashes as JSON")
    args = parser.parse_args()

    root = Path(args.root).resolve()
    if args.print_hashes:
        sem_text = (root / "Semantics.lean").read_text(encoding="utf-8")
        out = {
            "formal_claim_sha256": sha256_text(extract_def_block(sem_text, "formal_claim")),
            "paper_claim_sha256": sha256_text(extract_def_block(sem_text, "paper_claim")),
            "paper_sha256": sha256_file(root / "paper/main.tex"),
            "toolchain": (root / "lean-toolchain").read_text(encoding="utf-8").strip(),
        }
        print(json.dumps(out, indent=2))
        return 0

    errors = verify_lock(root)
    if args.axiom_log:
        errors.extend(verify_axiom_log(Path(args.axiom_log)))

    if errors:
        for err in errors:
            print(f"[FAIL] {err}", file=sys.stderr)
        return 1

    print("[PASS] Truth Gate lock, source scan, and axiom checks succeeded.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
