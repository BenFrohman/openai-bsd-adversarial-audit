# OpenAI BSD Adversarial Audit

[![Lean CI](https://github.com/BenFrohman/openai-bsd-adversarial-audit/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/BenFrohman/openai-bsd-adversarial-audit/actions/workflows/lean-ci.yml)
[![Truth Gate](https://github.com/BenFrohman/openai-bsd-adversarial-audit/actions/workflows/truth-gate.yml/badge.svg)](https://github.com/BenFrohman/openai-bsd-adversarial-audit/actions/workflows/truth-gate.yml)
[![Python CI](https://github.com/BenFrohman/openai-bsd-adversarial-audit/actions/workflows/ci.yml/badge.svg)](https://github.com/BenFrohman/openai-bsd-adversarial-audit/actions/workflows/ci.yml)
[![Citation Check](https://github.com/BenFrohman/openai-bsd-adversarial-audit/actions/workflows/citation-check.yml/badge.svg)](https://github.com/BenFrohman/openai-bsd-adversarial-audit/actions/workflows/citation-check.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-A6CE39.svg)](https://orcid.org/0009-0006-7068-3718)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25735341.svg)](https://doi.org/10.5281/zenodo.25735341)
[![Kernel certificate](https://github.com/BenFrohman/openai-bsd-adversarial-audit/actions/workflows/kernel-certificate.yml/badge.svg)](https://github.com/BenFrohman/openai-bsd-adversarial-audit/actions/runs/52439403447)

An adversarial, kernel-checked Lean 4 semantic audit of the Birch and Swinnerton-Dyer (BSD) challenge specifications published in `openai/math` Pull Request #11 (commit `5fb5af031f96`, merge commit `0364b3e06d1c3b91010358658966a9ae79491f15`, dated December 25, 2026).

## Audited Scope and Verdict

We extracted and tested the Lean 4 specifications of `StrongBSD.lean`, `FCStrongBSD.lean`, `NumberFieldBSD.lean`, and `BSD.lean` from `openai/math` (`0364b3e06d1c`). All theorems below are verified under `leanprover/lean4:v4.26.0` with Mathlib `v4.26.0`, using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`/`admit`/`native_decide`, and external kernel replay via `lean4checker`:

| Audit Axis | Verdict | Formal Lean 4 Theorem |
|---|---|---|
| Global uniqueness of `StrongBSD.Continues` | PASS | `OpenAIBsdAudit.Continuation.strongBSD_continues_unique` |
| Local uniqueness at `s = 1` of `NumberFieldBSD.IsHasseWeilLFunction` | PASS | `OpenAIBsdAudit.Continuation.localHasseWeil_unique_at_one` |
| Global continuation gap in `NumberFieldBSD.IsHasseWeilLFunction` | OBSTRUCTION | `OpenAIBsdAudit.Continuation.localHasseWeil_not_global_counterexample` |
| Single-point perturbation gap in `FCStrongBSD.HasMeromorphicContinuation` | OBSTRUCTION | `OpenAIBsdAudit.Continuation.meromorphic_point_perturbation_counterexample` |
| Equivalence of `StrongBSD.omegaIntegral` and `FCStrongBSD.realPeriod` | PASS | `OpenAIBsdAudit.Period.omegaIntegral_eq_realPeriod` |
| Uniqueness, polarization, and factor-of-2 BSD normalization of height pairing | PASS | `OpenAIBsdAudit.Height.isHeightPairingFor_unique`, `bsd_height_normalization_factor_two` |

In short, while `StrongBSD.lean` pins down the entire $L$-function and both strong BSD challenges align on real period and classical unhalved BSD regulator normalization, `NumberFieldBSD.IsHasseWeilLFunction` admits explicit non-meromorphic functions (it does not certify global continuation to $\mathbb{C}$ or the Hasse--Weil functional equation) and `FCStrongBSD.HasMeromorphicContinuation` admits single-point perturbations while assuming Mordell--Weil as a hypothesis.

## Repository Layout

- `OpenAIBsdAudit/` — Lean 4 audit modules (`ContinuationAudit.lean`, `PeriodAudit.lean`, `HeightAudit.lean`)
- `OpenAIBsdAudit.lean` — Combined `audit_bundle` theorem
- `Semantics.lean` & `truth-gate.lock.json` & `TRUTH_GATE.md` — Semantics lock with independent `paper_claim` and non-trivial `intended_correspondence`
- `AxiomAudit.lean` — `#print axioms` audit over all 13 public theorems
- `scripts/` — Truth Gate verifier (`verify-lock.sh`, `verify_truth_gate.py`), deterministic CLI (`audit_bsd_claims.py`), and citation checker (`citation_check.py`)
- `examples/` — Deterministic manifest (`openai_dec25_manifest.json`)
- `tests/` — Automated `pytest` suite
- `skill/SKILL.md` — Reusable drop-in agent skill
- `paper/` — LaTeX manuscript (`main.tex`, `references.bib`, `main.pdf`)

## Quick Rebuild and Verification

```bash
# 1. Lean 4 build, Truth Gate lock, and #print axioms verification
bash scripts/verify-lock.sh

# 2. External kernel replay with lean4checker
for mod in OpenAIBsdAudit.ContinuationAudit OpenAIBsdAudit.PeriodAudit OpenAIBsdAudit.HeightAudit OpenAIBsdAudit Semantics AxiomAudit; do
  lake exe lean4checker "$mod"
done

# 3. Deterministic CLI dry-run and Python test suite
python3 scripts/audit_bsd_claims.py --manifest examples/openai_dec25_manifest.json --dry-run
PYTHONPATH=. pytest -v
```

## Environment Variables

No credentials are required to run any local verification or test. Optional GitHub API read commands honor `GITHUB_TOKEN` strictly from the environment.

## Citation

Zenodo DOI: [10.5281/zenodo.25735341](https://doi.org/10.5281/zenodo.25735341) (version 1.0.1). See `CITATION.cff` for machine-readable metadata.
- **Machine-checked kernel certificate:** [GitHub Actions run 52439403447](https://github.com/BenFrohman/openai-bsd-adversarial-audit/actions/runs/52439403447), artifact `kernel-certificate`, on commit `05cd6f3e2e38449831f5b6f52168b55ce63cf847`: 20 theorems, 0 `sorry`, axioms within `propext`, `Classical.choice`, `Quot.sound`, stock `lean4checker` replay, replay-coverage gate 6 of 6 source modules replayed (PASS).

```bibtex
@software{frohman_openai_bsd_adversarial_audit_2026,
  author  = {Frohman, Benjamin Stanley},
  title   = {Adversarial Lean 4 Semantic Audit of OpenAI's Christmas Day 2026 Birch and Swinnerton-Dyer Formalizations},
  year    = {2026},
  version = {1.0.1},
  url     = {https://github.com/BenFrohman/openai-bsd-adversarial-audit},
  doi     = {10.5281/zenodo.25735341},
  note    = {ORCID: 0009-0006-7068-3718; Zenodo DOI: 10.5281/zenodo.25735341}
}
```
