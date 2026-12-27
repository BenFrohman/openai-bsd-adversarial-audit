---
name: openai-bsd-adversarial-audit
description: Run and verify the Lean 4 + lean4checker adversarial semantic audit of OpenAI's December 25, 2026 BSD challenge specifications.
---

# OpenAI BSD Adversarial Audit Skill

Use this repository to reproduce the Lean 4 semantic audit, Truth Gate verification, and deterministic manifest audit for OpenAI's December 25, 2026 Birch and Swinnerton-Dyer release (`openai/math` PR #11, commit `0364b3e06d1c3b91010358658966a9ae79491f15`).

## Safe Execution Steps

1. Run the deterministic Python CLI dry-run (no network writes, no secrets required):
   ```bash
   python3 scripts/audit_bsd_claims.py --manifest examples/openai_dec25_manifest.json --dry-run
   ```
2. Run the automated test suite:
   ```bash
   pytest -v
   ```
3. Run the full Lean 4 build, axiom check, Truth Gate, and external `lean4checker` replay:
   ```bash
   bash scripts/verify-lock.sh
   for mod in OpenAIBsdAudit.ContinuationAudit OpenAIBsdAudit.PeriodAudit OpenAIBsdAudit.HeightAudit OpenAIBsdAudit Semantics AxiomAudit; do
     lake exe lean4checker "$mod"
   done
   ```

## Secret Discipline

- Optional GitHub API inspection tokens (e.g. `GITHUB_TOKEN`) must be supplied strictly via environment variables and are never written to receipts or logs.
