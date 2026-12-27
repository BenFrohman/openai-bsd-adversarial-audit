import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Continuation Domain & Uniqueness Audit of OpenAI's Dec 25, 2026 BSD Claims

Audits the three L-function continuation predicates used in `openai/math`
(PR #11, merge commit `0364b3e06d1c3b91010358658966a9ae79491f15`, Dec 25, 2026):
1. `StrongBSD.lean`: `Differentiable ℂ L ∧ ∀ s, 3 / 2 < s.re → L s = f s`
2. `FCStrongBSD.lean` / `BSD.lean`: `Meromorphic L ∧ ∀ s, 3 / 2 < s.re → L s = f s`
3. `NumberFieldBSD.lean`: `AnalyticOnNhd ℂ L {s | 1 < s.re ∨ s = 1} ∧ ∀ s, 3 / 2 < s.re → L s = f s`
-/

namespace OpenAIBsdAudit.Continuation

open Filter Topology Set

/-- Global meromorphicity on `ℂ`: meromorphic at every point `z : ℂ`. -/
abbrev Meromorphic (L : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, MeromorphicAt L z

/-- Continuation predicate from `openai/math/lean/ComparatorChallenges/StrongBSD.lean`. -/
def StrongBSDContinues (f L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = f s

/-- Continuation predicate from `openai/math/lean/ComparatorChallenges/FCStrongBSD.lean`
and `BSD.lean`. -/
def HasMeromorphicContinuation (f L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = f s

/-- Local continuation predicate from `openai/math/lean/ComparatorChallenges/NumberFieldBSD.lean`. -/
def LocalHasseWeilAnalytic (f L : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L {s : ℂ | 1 < s.re ∨ s = 1} ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = f s

private lemma isOpen_rightHalfPlane (a : ℝ) : IsOpen {s : ℂ | a < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma isPreconnected_rightHalfPlane (a : ℝ) : IsPreconnected {s : ℂ | a < s.re} := by
  have hconv : Convex ℝ {s : ℂ | a < s.re} := by
    intro x hx y hy u v hu hv huv
    simp only [mem_setOf_eq, Complex.add_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; linarith
    · have h1 : u * a < u * x.re := mul_lt_mul_of_pos_left hx hu_pos
      have h2 : v * a ≤ v * y.re := mul_le_mul_of_nonneg_left hy.le hv
      have h3 : u * a + v * a = a := by rw [← add_mul, huv, one_mul]
      linarith
  exact hconv.isPreconnected

/-- **Audit Theorem 1 (PASS — Global Uniqueness of `StrongBSD.Continues`)**:
Any two entire functions agreeing with `f` on `Re s > 3/2` are identically equal on `ℂ`. -/
theorem strongBSD_continues_unique {f L₁ L₂ : ℂ → ℂ}
    (h₁ : StrongBSDContinues f L₁) (h₂ : StrongBSDContinues f L₂) :
    L₁ = L₂ := by
  have hAn₁ : AnalyticOnNhd ℂ L₁ univ := fun z _ => h₁.1.analyticAt z
  have hAn₂ : AnalyticOnNhd ℂ L₂ univ := fun z _ => h₂.1.analyticAt z
  have hEqOn : EqOn L₁ L₂ {s : ℂ | 3 / 2 < s.re} := fun s hs => by
    rw [h₁.2 s hs, h₂.2 s hs]
  have hEv : L₁ =ᶠ[𝓝 (2 : ℂ)] L₂ := by
    filter_upwards [(isOpen_rightHalfPlane (3 / 2)).mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)]
      with s hs
    exact hEqOn hs
  have hUniv : EqOn L₁ L₂ univ :=
    hAn₁.eqOn_of_preconnected_of_eventuallyEq hAn₂ isPreconnected_univ (mem_univ (2 : ℂ)) hEv
  funext z
  exact hUniv (mem_univ z)

/-- **Audit Theorem 2 (PASS — Local Uniqueness at `s = 1` of `NumberFieldBSD.IsHasseWeilLFunction`)**:
Any two functions satisfying `LocalHasseWeilAnalytic f` agree on `{s | 1 < s.re ∨ s = 1}`,
agree on an open neighborhood of `1`, and have identical `analyticOrderAt · 1` and
`iteratedDeriv n · 1` for every `n : ℕ`. -/
theorem localHasseWeil_unique_at_one {f L₁ L₂ : ℂ → ℂ}
    (h₁ : LocalHasseWeilAnalytic f L₁) (h₂ : LocalHasseWeilAnalytic f L₂) :
    (∀ s : ℂ, (1 < s.re ∨ s = 1) → L₁ s = L₂ s) ∧
    (L₁ =ᶠ[𝓝 (1 : ℂ)] L₂) ∧
    analyticOrderAt L₁ 1 = analyticOrderAt L₂ 1 ∧
    ∀ n : ℕ, iteratedDeriv n L₁ 1 = iteratedDeriv n L₂ 1 := by
  have hSub : {s : ℂ | 1 < s.re} ⊆ {s : ℂ | 1 < s.re ∨ s = 1} := fun s hs => Or.inl hs
  have hAn₁R : AnalyticOnNhd ℂ L₁ {s : ℂ | 1 < s.re} := h₁.1.mono hSub
  have hAn₂R : AnalyticOnNhd ℂ L₂ {s : ℂ | 1 < s.re} := h₂.1.mono hSub
  have hEv2 : L₁ =ᶠ[𝓝 (2 : ℂ)] L₂ := by
    filter_upwards [(isOpen_rightHalfPlane (3 / 2)).mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)]
      with s hs
    rw [h₁.2 s hs, h₂.2 s hs]
  have hEqR : EqOn L₁ L₂ {s : ℂ | 1 < s.re} :=
    hAn₁R.eqOn_of_preconnected_of_eventuallyEq hAn₂R (isPreconnected_rightHalfPlane 1)
      (by norm_num : (1 : ℝ) < (2 : ℂ).re) hEv2
  have hA1 : AnalyticAt ℂ L₁ 1 := h₁.1 1 (Or.inr rfl)
  have hA2 : AnalyticAt ℂ L₂ 1 := h₂.1 1 (Or.inr rfl)
  have hU1 : ∀ᶠ z in 𝓝 (1 : ℂ), AnalyticAt ℂ L₁ z := hA1.eventually_analyticAt
  have hU2 : ∀ᶠ z in 𝓝 (1 : ℂ), AnalyticAt ℂ L₂ z := hA2.eventually_analyticAt
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hU1.and hU2)
  have hBall_pre : IsPreconnected (Metric.ball (1 : ℂ) r) :=
    (convex_ball (1 : ℂ) r).isPreconnected
  have hAn₁B : AnalyticOnNhd ℂ L₁ (Metric.ball (1 : ℂ) r) := fun z hz => (hr hz).1
  have hAn₂B : AnalyticOnNhd ℂ L₂ (Metric.ball (1 : ℂ) r) := fun z hz => (hr hz).2
  let z₀ : ℂ := 1 + (r / 2 : ℝ)
  have hz₀_ball : z₀ ∈ Metric.ball (1 : ℂ) r := by
    simp only [Metric.mem_ball, dist_eq_norm, z₀, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
    linarith
  have hz₀_re : (1 : ℝ) < z₀.re := by
    simp only [z₀, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have hEvz₀ : L₁ =ᶠ[𝓝 z₀] L₂ := by
    filter_upwards [(isOpen_rightHalfPlane 1).mem_nhds hz₀_re] with s hs
    exact hEqR hs
  have hEqB : EqOn L₁ L₂ (Metric.ball (1 : ℂ) r) :=
    hAn₁B.eqOn_of_preconnected_of_eventuallyEq hAn₂B hBall_pre hz₀_ball hEvz₀
  have hEv1 : L₁ =ᶠ[𝓝 (1 : ℂ)] L₂ := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hr_pos] with s hs
    exact hEqB hs
  refine ⟨fun s hs => ?_, hEv1, ?_, fun n => ?_⟩
  · rcases hs with hs | rfl
    · exact hEqR hs
    · exact hEv1.eq_of_nhds
  · exact analyticOrderAt_congr hEv1
  · exact hEv1.iteratedDeriv_eq n

private lemma tendsto_add_inv_nat (z : ℂ) :
    Tendsto (fun n : ℕ => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 z) := by
  have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h0c : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h0
  simpa using (tendsto_const_nhds (x := z)).add h0c

/-- **Audit Theorem 3 (OBSTRUCTION / COUNTEREXAMPLE — `NumberFieldBSD.IsHasseWeilLFunction`
Does Not Certify Global Meromorphic Continuation)**:
For every entire function `F : ℂ → ℂ`, there exists `L : ℂ → ℂ` satisfying
`LocalHasseWeilAnalytic F L` that is neither continuous at `1 / 2` nor differentiable on `ℂ`
nor meromorphic on `ℂ`. -/
theorem localHasseWeil_not_global_counterexample (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    ∃ L : ℂ → ℂ, LocalHasseWeilAnalytic F L ∧
      ¬ ContinuousAt L (1 / 2 : ℂ) ∧ ¬ Differentiable ℂ L ∧ ¬ Meromorphic L := by
  let L : ℂ → ℂ := fun s => if (1 / 2 : ℝ) < s.re then F s else F s + 1
  have hEqHalf : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → L s = F s := fun s hs => if_pos hs
  have hLocal : LocalHasseWeilAnalytic F L := by
    refine ⟨fun z hz => ?_, fun s hs => hEqHalf s (by linarith)⟩
    have hz_gt : (1 / 2 : ℝ) < z.re := by
      rcases hz with hz | rfl
      · linarith
      · norm_num
    have hEv : L =ᶠ[𝓝 z] F := by
      filter_upwards [(isOpen_rightHalfPlane (1 / 2)).mem_nhds hz_gt] with s hs
      exact hEqHalf s hs
    exact (hF.analyticAt z).congr hEv.symm
  have hNotCont : ¬ ContinuousAt L (1 / 2 : ℂ) := by
    intro hCont
    let seq : ℕ → ℂ := fun n => (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hTend : Tendsto seq atTop (𝓝 (1 / 2 : ℂ)) := tendsto_add_inv_nat (1 / 2 : ℂ)
    have hLseq : Tendsto (L ∘ seq) atTop (𝓝 (L (1 / 2 : ℂ))) := hCont.tendsto.comp hTend
    have hFseq : Tendsto (F ∘ seq) atTop (𝓝 (F (1 / 2 : ℂ))) :=
      (hF.continuous.continuousAt (x := (1 / 2 : ℂ))).tendsto.comp hTend
    have hEqSeq : L ∘ seq = F ∘ seq := by
      funext n
      change L (seq n) = F (seq n)
      apply hEqHalf
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [seq, Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re]
      linarith
    rw [hEqSeq] at hLseq
    have hEqLim : L (1 / 2 : ℂ) = F (1 / 2 : ℂ) := tendsto_nhds_unique hLseq hFseq
    have hVal : L (1 / 2 : ℂ) = F (1 / 2 : ℂ) + 1 := by
      simp [L]
    rw [hVal] at hEqLim
    have : (1 : ℂ) = 0 := by linear_combination hEqLim
    exact one_ne_zero this
  have hNotDiff : ¬ Differentiable ℂ L := fun hD => hNotCont (hD.continuous.continuousAt)
  have hNotMero : ¬ Meromorphic L := by
    intro hM
    have hM12 : MeromorphicAt L (1 / 2 : ℂ) := hM (1 / 2 : ℂ)
    have hEvAn : ∀ᶠ z in 𝓝[≠] (1 / 2 : ℂ), AnalyticAt ℂ L z := hM12.eventually_analyticAt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hEvAn
    obtain ⟨r, hr_pos, hr⟩ := hEvAn
    let z₁ : ℂ := (1 / 2 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
    have hz₁_ne : z₁ ≠ (1 / 2 : ℂ) := by
      intro h
      have hIm := congr_arg Complex.im h
      simp [z₁] at hIm
      linarith
    have hz₁_dist : dist z₁ (1 / 2 : ℂ) < r := by
      simp only [dist_eq_norm, z₁, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos (half_pos hr_pos)]
      linarith
    have hContZ1 : ContinuousAt L z₁ := (hr hz₁_dist hz₁_ne).continuousAt
    let seq : ℕ → ℂ := fun n => z₁ + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hTend : Tendsto seq atTop (𝓝 z₁) := tendsto_add_inv_nat z₁
    have hLseq : Tendsto (L ∘ seq) atTop (𝓝 (L z₁)) := hContZ1.tendsto.comp hTend
    have hFseq : Tendsto (F ∘ seq) atTop (𝓝 (F z₁)) :=
      (hF.continuous.continuousAt (x := z₁)).tendsto.comp hTend
    have hEqSeq : L ∘ seq = F ∘ seq := by
      funext n
      change L (seq n) = F (seq n)
      apply hEqHalf
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [seq, z₁, Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      linarith
    rw [hEqSeq] at hLseq
    have hEqLim : L z₁ = F z₁ := tendsto_nhds_unique hLseq hFseq
    have hReZ1 : z₁.re = 1 / 2 := by
      simp [z₁]
    have hVal : L z₁ = F z₁ + 1 := by
      simp [L, hReZ1]
    rw [hVal] at hEqLim
    have : (1 : ℂ) = 0 := by linear_combination hEqLim
    exact one_ne_zero this
  exact ⟨L, hLocal, hNotCont, hNotDiff, hNotMero⟩

/-- **Audit Theorem 4 (OBSTRUCTION / COUNTEREXAMPLE — `FCStrongBSD.HasMeromorphicContinuation`
Permits Single-Point Perturbations Forbidden by `StrongBSD.Continues`)**:
For every entire function `F : ℂ → ℂ`, modifying `F` at `0` yields a function `L ≠ F`
that still satisfies `HasMeromorphicContinuation F L` yet fails `Differentiable ℂ L`. -/
theorem meromorphic_point_perturbation_counterexample (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation F L ∧ L ≠ F ∧ ¬ Differentiable ℂ L := by
  classical
  let L : ℂ → ℂ := fun s => if s = 0 then F 0 + 1 else F s
  have hEv (z : ℂ) : L =ᶠ[𝓝[≠] z] F := by
    by_cases hz : z = 0
    · subst hz
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact if_neg hs
    · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)] with s hs
      exact if_neg hs
  have hMero : Meromorphic L := fun z =>
    ((hF.analyticAt z).meromorphicAt).congr (hEv z).symm
  have hRight : ∀ s : ℂ, 3 / 2 < s.re → L s = F s := fun s hs => by
    have hne : s ≠ 0 := by
      intro h0
      subst h0
      simp at hs
      linarith
    exact if_neg hne
  have hNe : L ≠ F := by
    intro hEq
    have h0 := congr_fun hEq 0
    simp [L] at h0
  have hNotDiff : ¬ Differentiable ℂ L := by
    intro hD
    have hCont : ContinuousAt L 0 := hD.continuous.continuousAt
    have hLimL : Tendsto L (𝓝[≠] (0 : ℂ)) (𝓝 (L 0)) :=
      hCont.tendsto.mono_left nhdsWithin_le_nhds
    have hLimF : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) :=
      (hF.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have hLimL' : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (L 0)) := hLimL.congr' (hEv 0)
    have hEq0 : L 0 = F 0 := tendsto_nhds_unique hLimL' hLimF
    simp [L] at hEq0
  exact ⟨L, ⟨hMero, hRight⟩, hNe, hNotDiff⟩

end OpenAIBsdAudit.Continuation
