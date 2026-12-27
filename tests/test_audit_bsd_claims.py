"""Automated tests for the OpenAI BSD adversarial audit CLI and Truth Gate."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from scripts.audit_bsd_claims import analyze_continuation_predicate, run_manifest_audit
from scripts.verify_truth_gate import verify_lock

ROOT = Path(__file__).resolve().parent.parent


def test_continuation_hierarchy_classification() -> None:
    strong = analyze_continuation_predicate("Differentiable ℂ L ∧ ∀ s, 3 / 2 < s.re → L s = E.LSeries s")
    assert strong["verdict"] == "PASS"
    assert strong["certifies_global_continuation"] is True

    fc = analyze_continuation_predicate("Meromorphic L ∧ ∀ s, 3 / 2 < s.re → L s = E.LSeries s")
    assert fc["verdict"] == "OBSTRUCTION"
    assert fc["uniquely_pins_s_eq_1"] is True
    assert fc["certifies_global_continuation"] is False

    nf = analyze_continuation_predicate("AnalyticOnNhd ℂ L {s | 1 < s.re ∨ s = 1}")
    assert nf["verdict"] == "OBSTRUCTION"
    assert nf["uniquely_pins_s_eq_1"] is True
    assert nf["certifies_global_continuation"] is False


def test_example_manifest_audit_receipt_deterministic() -> None:
    manifest = ROOT / "examples/openai_dec25_manifest.json"
    r1 = run_manifest_audit(manifest)
    r2 = run_manifest_audit(manifest)
    assert r1["challenges_audited"] == 3
    assert r1["receipt_sha256"] == r2["receipt_sha256"]
    verdicts = {item["file"]: item["verdict"] for item in r1["results"]}
    assert verdicts["lean/ComparatorChallenges/StrongBSD.lean"] == "PASS"
    assert verdicts["lean/ComparatorChallenges/FCStrongBSD.lean"] == "OBSTRUCTION"
    assert verdicts["lean/ComparatorChallenges/NumberFieldBSD.lean"] == "OBSTRUCTION"


def test_invalid_manifest_raises(tmp_path: Path) -> None:
    bad = tmp_path / "bad.json"
    bad.write_text(json.dumps({"only": "partial"}), encoding="utf-8")
    with pytest.raises(ValueError, match="Manifest must contain"):
        run_manifest_audit(bad)


def test_truth_gate_lock_passes() -> None:
    errors = verify_lock(ROOT)
    assert errors == [], f"Truth Gate failed: {errors}"
