import Mathlib

/-!
# Lemma 4 (part): Fourier uniqueness for `L¹(ℝ)` (Euler)

If `f ∈ L¹(ℝ)` has identically vanishing Fourier transform, then `f = 0` a.e.
Proof: multiplication formula `∫ 𝓕 f * k = ∫ f * 𝓕 k` against Schwartz `k`; every smooth compactly
supported `g` is `𝓕 k` for a Schwartz `k`; then `ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
-/

open MeasureTheory Complex
open scoped FourierTransform ContDiff

namespace TuriMath.TitchmarshConvolution.Lemmas

theorem ae_eq_zero_of_fourier_eq_zero {f : ℝ → ℂ} (hf : Integrable f)
    (h : ∀ w, 𝓕 f w = 0) : ∀ᵐ x, f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hgc
  have hgC : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := ofRealCLM.contDiff.comp hg
  have hgCc : HasCompactSupport (fun x => (g x : ℂ)) :=
    hgc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  let G : SchwartzMap ℝ ℂ := hgCc.toSchwartzMap hgC
  let K : SchwartzMap ℝ ℂ := 𝓕⁻ G
  have hK : 𝓕 K = G := FourierTransform.fourier_fourierInv_eq G
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hf K.integrable (μ := volume) (ν := volume)
  have hK' : ∀ x, 𝓕 (K : ℝ → ℂ) x = (g x : ℂ) := fun x => by
    rw [← SchwartzMap.fourier_coe, hK]; rfl
  have e1 : ∀ ξ, VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) f ξ = 𝓕 f ξ := fun _ => rfl
  have e2 : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    ext; simp
  have e3 : ∀ x, VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ).flip (⇑K) x
      = 𝓕 (K : ℝ → ℂ) x := fun x => by rw [e2]; rfl
  simp only [e1, e3, h, hK', zero_smul, integral_zero] at key
  rw [← key.symm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [Complex.real_smul, mul_comm]

end TuriMath.TitchmarshConvolution.Lemmas
