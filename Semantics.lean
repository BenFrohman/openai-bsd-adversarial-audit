import OpenAIBsdAudit

/-!
# Semantics Lock (Truth Gate)

Locks the correspondence between the formal Lean development (`formal_claim`)
and the independent literal transcription of Theorem 2.1 in `paper/main.tex`
(`paper_claim`).
-/

namespace OpenAIBsdAudit.Semantics

open Filter Topology MeasureTheory OpenAIBsdAudit.Continuation
open OpenAIBsdAudit.Period OpenAIBsdAudit.Height

/-- The formal claim proved by the `OpenAIBsdAudit` Lean 4 development. -/
def formal_claim : Prop :=
  (∀ f L₁ L₂ : ℂ → ℂ, StrongBSDContinues f L₁ → StrongBSDContinues f L₂ → L₁ = L₂) ∧
  (∀ f L₁ L₂ : ℂ → ℂ, LocalHasseWeilAnalytic f L₁ → LocalHasseWeilAnalytic f L₂ →
    analyticOrderAt L₁ 1 = analyticOrderAt L₂ 1 ∧
    ∀ n : ℕ, iteratedDeriv n L₁ 1 = iteratedDeriv n L₂ 1) ∧
  (∀ F : ℂ → ℂ, Differentiable ℂ F →
    ∃ L : ℂ → ℂ, LocalHasseWeilAnalytic F L ∧
      ¬ ContinuousAt L (1 / 2 : ℂ) ∧ ¬ Differentiable ℂ L ∧ ¬ Meromorphic L) ∧
  (∀ F : ℂ → ℂ, Differentiable ℂ F →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation F L ∧ L ≠ F ∧ ¬ Differentiable ℂ L) ∧
  (∀ W : WeierstrassCurve ℝ, omegaIntegral W = realPeriod W) ∧
  (∀ (M : Type) [AddCommGroup M] (h : M → ℝ) (b₁ b₂ : M →ₗ[ℤ] M →ₗ[ℤ] ℝ),
    IsHeightPairingFor h b₁ → IsHeightPairingFor h b₂ → b₁ = b₂)

/--
Independent literal transcription of Theorem 2.1 from `paper/main.tex`.

- Source file: `paper/main.tex`
- Source SHA-256: `d2a3cc5c521949ae1e9e90d86558174e0b228c6dc4c78fb09a83dcf1fdfc9217`
- Location: Section 2, Theorem 2.1 (Adversarial Audit Bundle for OpenAI Dec 25, 2026 BSD Specifications)
- Verbatim English quote:
  "For the continuation predicates, real-period integrals, and height pairings extracted verbatim from openai/math commit 0364b3e06d1c3b91010358658966a9ae79491f15: (1) Any two entire functions on C agreeing with a given function on Re(s) > 3/2 are equal everywhere on C. (2) Any two functions analytic on {s in C | Re(s) > 1 or s = 1} and agreeing on Re(s) > 3/2 have identical analytic order at s = 1 and identical iterated derivatives of all orders at s = 1. (3) For every entire function F : C -> C, there exists L : C -> C analytic on {s in C | Re(s) > 1 or s = 1} and agreeing with F on Re(s) > 3/2 that is discontinuous at s = 1/2, not differentiable on C, and not meromorphic on C. (4) For every entire function F : C -> C, there exists L : C -> C meromorphic on C and agreeing with F on Re(s) > 3/2 such that L != F and L is not differentiable on C. (5) For every real Weierstrass curve W over R, the fiber-sum real period omegaIntegral equals the square-root period realPeriod. (6) On any additive abelian group M, any two symmetric Z-bilinear forms whose diagonals realize the limit lim_{n -> infty} 4^{-n} h(2^n P) are equal."
-/
def paper_claim : Prop :=
  (∀ f L₁ L₂ : ℂ → ℂ,
    (Differentiable ℂ L₁ ∧ ∀ s : ℂ, 3 / 2 < s.re → L₁ s = f s) →
    (Differentiable ℂ L₂ ∧ ∀ s : ℂ, 3 / 2 < s.re → L₂ s = f s) →
    L₁ = L₂) ∧
  (∀ f L₁ L₂ : ℂ → ℂ,
    (AnalyticOnNhd ℂ L₁ {s : ℂ | 1 < s.re ∨ s = 1} ∧ ∀ s : ℂ, 3 / 2 < s.re → L₁ s = f s) →
    (AnalyticOnNhd ℂ L₂ {s : ℂ | 1 < s.re ∨ s = 1} ∧ ∀ s : ℂ, 3 / 2 < s.re → L₂ s = f s) →
    analyticOrderAt L₁ 1 = analyticOrderAt L₂ 1 ∧
    ∀ n : ℕ, iteratedDeriv n L₁ 1 = iteratedDeriv n L₂ 1) ∧
  (∀ F : ℂ → ℂ, Differentiable ℂ F →
    ∃ L : ℂ → ℂ,
      (AnalyticOnNhd ℂ L {s : ℂ | 1 < s.re ∨ s = 1} ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = F s) ∧
      ¬ ContinuousAt L (1 / 2 : ℂ) ∧ ¬ Differentiable ℂ L ∧ ¬ (∀ z : ℂ, MeromorphicAt L z)) ∧
  (∀ F : ℂ → ℂ, Differentiable ℂ F →
    ∃ L : ℂ → ℂ,
      ((∀ z : ℂ, MeromorphicAt L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = F s) ∧
      L ≠ F ∧ ¬ Differentiable ℂ L) ∧
  (∀ W : WeierstrassCurve ℝ,
    (∫ x, (∑' y : {y : ℝ // W.toAffine.Equation x y}, |2 * y.val + W.a₁ * x + W.a₃|⁻¹) ∂volume) =
    2 * ∫ x, (Real.sqrt (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))⁻¹ ∂volume) ∧
  (∀ (M : Type) [AddCommGroup M] (h : M → ℝ) (b₁ b₂ : M →ₗ[ℤ] M →ₗ[ℤ] ℝ),
    ((∀ x y, b₁ x y = b₁ y x) ∧
      ∀ P : M, Tendsto (fun n : ℕ => h ((2 ^ n : ℕ) • P) / (4 : ℝ) ^ n) atTop (𝓝 (b₁ P P))) →
    ((∀ x y, b₂ x y = b₂ y x) ∧
      ∀ P : M, Tendsto (fun n : ℕ => h ((2 ^ n : ℕ) • P) / (4 : ℝ) ^ n) atTop (𝓝 (b₂ P P))) →
    b₁ = b₂)

/-- Non-trivial semantic correspondence between `formal_claim` and `paper_claim`. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f L₁ L₂ hL₁ hL₂
      exact h1 f L₁ L₂ ⟨hL₁.1, hL₁.2⟩ ⟨hL₂.1, hL₂.2⟩
    · intro f L₁ L₂ hL₁ hL₂
      exact h2 f L₁ L₂ ⟨hL₁.1, hL₁.2⟩ ⟨hL₂.1, hL₂.2⟩
    · intro F hF
      obtain ⟨L, hLoc, hNC, hND, hNM⟩ := h3 F hF
      exact ⟨L, ⟨hLoc.1, hLoc.2⟩, hNC, hND, hNM⟩
    · intro F hF
      obtain ⟨L, hMero, hNe, hND⟩ := h4 F hF
      exact ⟨L, ⟨hMero.1, hMero.2⟩, hNe, hND⟩
    · intro W
      simpa only [omegaIntegral, omegaDensity, omegaDenom, realPeriod, realPeriodIntegrand,
        psi2SqEval] using h5 W
    · intro M _ h b₁ b₂ hb₁ hb₂
      exact h6 M h b₁ b₂ ⟨hb₁.1, hb₁.2⟩ ⟨hb₂.1, hb₂.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f L₁ L₂ hL₁ hL₂
      exact h1 f L₁ L₂ ⟨hL₁.1, hL₁.2⟩ ⟨hL₂.1, hL₂.2⟩
    · intro f L₁ L₂ hL₁ hL₂
      exact h2 f L₁ L₂ ⟨hL₁.1, hL₁.2⟩ ⟨hL₂.1, hL₂.2⟩
    · intro F hF
      obtain ⟨L, hLoc, hNC, hND, hNM⟩ := h3 F hF
      exact ⟨L, ⟨hLoc.1, hLoc.2⟩, hNC, hND, hNM⟩
    · intro F hF
      obtain ⟨L, hMero, hNe, hND⟩ := h4 F hF
      exact ⟨L, ⟨hMero.1, hMero.2⟩, hNe, hND⟩
    · intro W
      simpa only [omegaIntegral, omegaDensity, omegaDenom, realPeriod, realPeriodIntegrand,
        psi2SqEval] using h5 W
    · intro M _ h b₁ b₂ hb₁ hb₂
      exact h6 M h b₁ b₂ ⟨hb₁.1, hb₁.2⟩ ⟨hb₂.1, hb₂.2⟩

/-- Proof of `formal_claim`. -/
theorem formal_claim_holds : formal_claim :=
  OpenAIBsdAudit.audit_bundle

/-- Certified paper-side theorem obtained by transporting `formal_claim_holds`
across `intended_correspondence`. -/
theorem paper_claim_holds : paper_claim :=
  intended_correspondence.mp formal_claim_holds

end OpenAIBsdAudit.Semantics
