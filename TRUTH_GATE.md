# Truth Gate

The Truth Gate is the final semantic verification check for this repository.
Every public claim in `README.md`, `paper/main.tex`, and any release metadata must match the locked proposition in `Semantics.lean`.

## Structure

- `formal_claim` in `Semantics.lean` states the exact Lean 4 audit bundle proved in `OpenAIBsdAudit.lean`.
- `paper_claim` in `Semantics.lean` is an independent, literal Lean 4 transcription of Theorem 2.1 in `paper/main.tex`, written directly over Mathlib primitives without referencing `formal_claim`.
- `intended_correspondence : formal_claim ↔ paper_claim` is proved explicitly by case unpacking and definitional unfolding (never `Iff.rfl` or `rfl`).
- `truth-gate.lock.json` records SHA-256 hashes of `formal_claim`, `paper_claim`, `paper/main.tex`, and the pinned Lean toolchain (`leanprover/lean4:v4.26.0`).

## Running the Gate

```bash
bash scripts/verify-lock.sh
```

The script fails if any Lean file contains `sorry`, `admit`, `native_decide`, or custom `axiom` declarations, if `paper_claim` references `formal_claim`, if `intended_correspondence` uses `rfl`/`Iff.rfl`, if any locked hash differs, or if any public theorem depends on axioms outside `propext`, `Classical.choice`, and `Quot.sound`.
