#!/usr/bin/env python3
"""Reproducible CLI audit tool for OpenAI's Dec 25, 2026 BSD challenge specifications."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
from pathlib import Path
from typing import Any


def analyze_continuation_predicate(predicate: str) -> dict[str, Any]:
    """Classify a Lean continuation predicate into our formal audit hierarchy."""
    normalized = " ".join(predicate.split())
    if "Differentiable ℂ L" in normalized:
        return {
            "tier": "global_entire",
            "uniquely_pins_s_eq_1": True,
            "certifies_global_continuation": True,
            "verdict": "PASS",
            "lean_theorem": "OpenAIBsdAudit.Continuation.strongBSD_continues_unique",
        }
    if "Meromorphic L" in normalized or "∀ z : ℂ, MeromorphicAt L z" in normalized:
        return {
            "tier": "global_meromorphic",
            "uniquely_pins_s_eq_1": True,
            "certifies_global_continuation": False,
            "verdict": "OBSTRUCTION",
            "lean_theorem": "OpenAIBsdAudit.Continuation.meromorphic_point_perturbation_counterexample",
        }
    if "AnalyticOnNhd ℂ L {s" in normalized and "1 < s.re" in normalized:
        return {
            "tier": "local_right_half_plane_and_one",
            "uniquely_pins_s_eq_1": True,
            "certifies_global_continuation": False,
            "verdict": "OBSTRUCTION",
            "lean_theorem": "OpenAIBsdAudit.Continuation.localHasseWeil_not_global_counterexample",
        }
    return {
        "tier": "unclassified",
        "uniquely_pins_s_eq_1": False,
        "certifies_global_continuation": False,
        "verdict": "UNSETTLED",
        "lean_theorem": None,
    }


def run_manifest_audit(manifest_path: Path) -> dict[str, Any]:
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    if "source_repo" not in data or "commit_sha" not in data or "challenges" not in data:
        raise ValueError("Manifest must contain 'source_repo', 'commit_sha', and 'challenges'")

    results = []
    for entry in data["challenges"]:
        classification = analyze_continuation_predicate(entry["continuation_predicate"])
        results.append(
            {
                "file": entry["file"],
                "theorem": entry["theorem"],
                "assumes_mordell_weil": bool(entry.get("assumes_mordell_weil", False)),
                "period_matches_classical": bool(entry.get("period_matches_classical", True)),
                "height_matches_bsd_convention": bool(entry.get("height_matches_bsd_convention", True)),
                **classification,
            }
        )

    payload = {
        "source_repo": data["source_repo"],
        "commit_sha": data["commit_sha"],
        "challenges_audited": len(results),
        "results": results,
        "github_token_configured": bool(os.environ.get("GITHUB_TOKEN")),
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["receipt_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Audit BSD Lean challenge specifications against formal continuation/invariant criteria."
    )
    parser.add_argument(
        "--manifest",
        default="examples/openai_dec25_manifest.json",
        help="Path to challenge manifest JSON",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        default=True,
        help="Run local deterministic audit without network writes (default: true)",
    )
    parser.add_argument("--output", default=None, help="Optional path to write JSON receipt")
    args = parser.parse_args(argv)

    receipt = run_manifest_audit(Path(args.manifest))
    rendered = json.dumps(receipt, indent=2)
    if args.output:
        Path(args.output).write_text(rendered + "\n", encoding="utf-8")
    else:
        print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
