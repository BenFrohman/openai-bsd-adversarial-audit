import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Néron–Tate Height Pairing & Normalization Audit

Audits the compatibility, uniqueness, and factor-of-2 normalization between:
- `StrongBSD.lean`: `IsNeronTatePairing` (symmetric `ℤ`-bilinear form with diagonal
  `lim_{j → ∞} h(2^j P) / 4^j`), and
- `FCStrongBSD.lean`: `neronTatePairing P Q = (canonicalHeight (P + Q) - canonicalHeight P - canonicalHeight Q) / 2`.
-/

namespace OpenAIBsdAudit.Height

open Filter Topology

variable {M : Type*} [AddCommGroup M]

/-- Polarized pairing from a quadratic height function `q : M → ℝ` (`FCStrongBSD.lean`). -/
noncomputable def polarizedPairing (q : M → ℝ) (P Q : M) : ℝ :=
  (q (P + Q) - q P - q Q) / 2

/-- Abstract `IsNeronTatePairing` specification from `StrongBSD.lean`:
symmetric `ℤ`-bilinear form on `M` whose diagonal is the limit of `4⁻ⁿ h(2ⁿ P)`. -/
def IsHeightPairingFor (h : M → ℝ) (b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ) : Prop :=
  (∀ x y, b x y = b y x) ∧
    ∀ P : M, Tendsto (fun n : ℕ => h ((2 ^ n : ℕ) • P) / (4 : ℝ) ^ n) atTop (𝓝 (b P P))

/-- **Audit Theorem 7 (PASS — Polarization Compatibility)**:
If `b` is a symmetric `ℤ`-bilinear form realizing `q P = b P P`, then
`FCStrongBSD.neronTatePairing` equals `b P Q` identically. -/
theorem polarizedPairing_eq_bilinear {q : M → ℝ} {b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ}
    (hsym : ∀ x y, b x y = b y x) (hdiag : ∀ P, b P P = q P) (P Q : M) :
    polarizedPairing q P Q = b P Q := by
  unfold polarizedPairing
  rw [← hdiag (P + Q), ← hdiag P, ← hdiag Q]
  simp only [map_add, LinearMap.add_apply]
  rw [hsym Q P]
  ring

/-- **Audit Theorem 8 (PASS — Uniqueness of `StrongBSD.IsNeronTatePairing`)**:
Any two symmetric `ℤ`-bilinear forms satisfying `IsHeightPairingFor h` are strictly equal. -/
theorem isHeightPairingFor_unique {h : M → ℝ} {b₁ b₂ : M →ₗ[ℤ] M →ₗ[ℤ] ℝ}
    (h₁ : IsHeightPairingFor h b₁) (h₂ : IsHeightPairingFor h b₂) :
    b₁ = b₂ := by
  have hdiag : ∀ P : M, b₁ P P = b₂ P P := fun P =>
    tendsto_nhds_unique (h₁.2 P) (h₂.2 P)
  ext P Q
  have h1 := polarizedPairing_eq_bilinear h₁.1 (fun x => rfl) P Q
  have h2 := polarizedPairing_eq_bilinear h₂.1 (fun x => (hdiag x).symm) P Q
  rw [← h1, ← h2]

/-- **Audit Theorem 9 (PASS — Classical BSD Factor-of-2 Normalization Check)**:
If `hSil P = b P P / 2` is Silverman's canonical height (half of the `2[O]` height `q P = b P P`),
then `b P Q = hSil (P + Q) - hSil P - hSil Q` — the unhalved classical BSD / Cremona / LMFDB
height pairing — so no factor of `2^r` is missing from the regulator determinant. -/
theorem bsd_height_normalization_factor_two {b : M →ₗ[ℤ] M →ₗ[ℤ] ℝ}
    (hsym : ∀ x y, b x y = b y x) (P Q : M) :
    let hSil : M → ℝ := fun X => b X X / 2
    b P Q = hSil (P + Q) - hSil P - hSil Q ∧ b P P = 2 * hSil P := by
  dsimp only
  constructor
  · simp only [map_add, LinearMap.add_apply]
    rw [hsym Q P]
    ring
  · ring

end OpenAIBsdAudit.Height
