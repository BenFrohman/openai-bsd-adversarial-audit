import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Real Period Equivalence Audit: `StrongBSD.omegaIntegral` vs `FCStrongBSD.realPeriod`

Verifies that the two independent real-period definitions in OpenAI's Dec 25, 2026
Strong BSD challenge files (`StrongBSD.lean` and `FCStrongBSD.lean`) agree pointwise
on every real Weierstrass curve `W : WeierstrassCurve ℝ` with zero missing factor of 2.
-/

namespace OpenAIBsdAudit.Period

open MeasureTheory WeierstrassCurve

/-- Denominator `2y + a₁x + a₃` of the invariant differential (`StrongBSD.lean`). -/
def omegaDenom (W : WeierstrassCurve ℝ) (x y : ℝ) : ℝ :=
  2 * y + W.a₁ * x + W.a₃

/-- Evaluation of the 2-division polynomial squared `Ψ₂²(x) = 4x³ + b₂x² + 2b₄x + b₆`
(`FCStrongBSD.lean`). -/
def psi2SqEval (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

/-- Real fiber above `x` (`StrongBSD.lean`). -/
abbrev RealFiber (W : WeierstrassCurve ℝ) (x : ℝ) :=
  {y : ℝ // W.toAffine.Equation x y}

/-- Sum of `|2y + a₁x + a₃|⁻¹` over the fiber above `x` (`StrongBSD.lean`). -/
noncomputable def omegaDensity (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ :=
  ∑' y : RealFiber W x, |omegaDenom W x y.val|⁻¹

/-- Integral of `omegaDensity` over `ℝ` (`StrongBSD.lean`). -/
noncomputable def omegaIntegral (W : WeierstrassCurve ℝ) : ℝ :=
  ∫ x, omegaDensity W x ∂volume

/-- Reciprocal square root of `Ψ₂²(x)`, zero where `Ψ₂²(x) ≤ 0` (`FCStrongBSD.lean`). -/
noncomputable def realPeriodIntegrand (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (psi2SqEval W x))⁻¹

/-- Twice the integral of `(√Ψ₂²(x))⁻¹` (`FCStrongBSD.lean`). -/
noncomputable def realPeriod (W : WeierstrassCurve ℝ) : ℝ :=
  2 * ∫ x, realPeriodIntegrand W x ∂volume

/-- Completing the square on a real Weierstrass equation gives `(2y + a₁x + a₃)² = Ψ₂²(x)`. -/
lemma omegaDenom_sq_eq_psi2Sq (W : WeierstrassCurve ℝ) (x y : ℝ) :
    W.toAffine.Equation x y ↔ (omegaDenom W x y) ^ 2 = psi2SqEval W x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [omegaDenom, psi2SqEval, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> nlinarith

/-- **Audit Theorem 5 (PASS — Pointwise Period Density Equivalence)**:
For every real Weierstrass curve `W` and every `x : ℝ`, the fiber sum `omegaDensity W x`
from `StrongBSD.lean` equals `2 * realPeriodIntegrand W x` from `FCStrongBSD.lean`. -/
theorem omegaDensity_eq_two_mul_realPeriodIntegrand (W : WeierstrassCurve ℝ) (x : ℝ) :
    omegaDensity W x = 2 * realPeriodIntegrand W x := by
  classical
  set d : ℝ := psi2SqEval W x with hd_def
  rcases lt_trichotomy d 0 with hd_neg | hd_zero | hd_pos
  · haveI : IsEmpty (RealFiber W x) := ⟨fun ⟨y, hy⟩ => by
      have hsq : (omegaDenom W x y) ^ 2 = d := (omegaDenom_sq_eq_psi2Sq W x y).mp hy
      nlinarith [sq_nonneg (omegaDenom W x y)]⟩
    simp [omegaDensity, realPeriodIntegrand, ← hd_def, Real.sqrt_eq_zero_of_nonpos hd_neg.le]
  · have hzero : ∀ y : RealFiber W x, |omegaDenom W x y.val|⁻¹ = 0 := fun ⟨y, hy⟩ => by
      have hsq : (omegaDenom W x y) ^ 2 = 0 := by
        rw [(omegaDenom_sq_eq_psi2Sq W x y).mp hy, ← hd_def, hd_zero]
      have h0 : omegaDenom W x y = 0 := sq_eq_zero_iff.mp hsq
      simp [h0]
    simp [omegaDensity, realPeriodIntegrand, ← hd_def, hd_zero, hzero]
  · set s : ℝ := Real.sqrt d with hs_def
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
    have hs_sq : s ^ 2 = d := Real.sq_sqrt hd_pos.le
    let y₁ : ℝ := (s - (W.a₁ * x + W.a₃)) / 2
    let y₂ : ℝ := (-s - (W.a₁ * x + W.a₃)) / 2
    have hy₁_den : omegaDenom W x y₁ = s := by simp [omegaDenom, y₁]; ring
    have hy₂_den : omegaDenom W x y₂ = -s := by simp [omegaDenom, y₂]; ring
    have hy₁ : W.toAffine.Equation x y₁ :=
      (omegaDenom_sq_eq_psi2Sq W x y₁).mpr (by rw [hy₁_den, hs_sq])
    have hy₂ : W.toAffine.Equation x y₂ :=
      (omegaDenom_sq_eq_psi2Sq W x y₂).mpr (by rw [hy₂_den, neg_sq, hs_sq])
    let p₁ : RealFiber W x := ⟨y₁, hy₁⟩
    let p₂ : RealFiber W x := ⟨y₂, hy₂⟩
    have hne : p₁ ≠ p₂ := by
      intro h
      have hval : y₁ = y₂ := congr_arg Subtype.val h
      have h1 : omegaDenom W x y₁ = omegaDenom W x y₂ := congr_arg (omegaDenom W x) hval
      rw [hy₁_den, hy₂_den] at h1
      linarith
    have hFib : ∀ y : RealFiber W x, y = p₁ ∨ y = p₂ := fun ⟨y, hy⟩ => by
      have hsq : (omegaDenom W x y) ^ 2 = s ^ 2 := by
        rw [(omegaDenom_sq_eq_psi2Sq W x y).mp hy, ← hd_def, hs_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · left; apply Subtype.ext; dsimp only [p₁]; simp only [omegaDenom] at h; dsimp only [y₁]; linarith
      · right; apply Subtype.ext; dsimp only [p₂]; simp only [omegaDenom] at h; dsimp only [y₂]; linarith
    letI : Fintype (RealFiber W x) := ⟨{p₁, p₂}, fun y => by simp [hFib y]⟩
    rw [omegaDensity, tsum_fintype]
    have hUniv : (Finset.univ : Finset (RealFiber W x)) = {p₁, p₂} := by
      ext y; simp [hFib y]
    rw [hUniv, Finset.sum_pair hne]
    simp only [p₁, p₂, hy₁_den, hy₂_den, abs_neg, abs_of_pos hs_pos,
      realPeriodIntegrand, ← hd_def, ← hs_def]
    ring

/-- **Audit Theorem 6 (PASS — Real Period Integral Equality)**:
`StrongBSD.omegaIntegral W = FCStrongBSD.realPeriod W` for every real Weierstrass curve `W`. -/
theorem omegaIntegral_eq_realPeriod (W : WeierstrassCurve ℝ) :
    omegaIntegral W = realPeriod W := by
  unfold omegaIntegral realPeriod
  simp_rw [omegaDensity_eq_two_mul_realPeriodIntegrand]
  exact MeasureTheory.integral_const_mul 2 (realPeriodIntegrand W)

end OpenAIBsdAudit.Period
