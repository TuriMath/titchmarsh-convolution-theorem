import Theorems.TitchmarshConvolution.Lemmas.Laplace4

/-!
# Lemma 2 (Euler): growth bound and product estimate for truncated Laplace transforms

With `lap κ ρ s = ∫_{(0,κ)} e^{-st} ρ(t) dt` (defined in `Laplace4.lean`, which also proves it is
entire):

* `norm_lap_le_max`: `‖lap κ ρ s‖ ≤ e^{κ·max(0,-Re s)} ‖ρ‖₁`.
* `norm_lap_mul_lap_le`: if `φ*ψ = 0` a.e. on `(0,κ)`, then for `Re s ≥ 0`,
  `‖F(s) G(s)‖ ≤ e^{-κ Re s} ‖φ‖₁ ‖ψ‖₁`.

Proof of the second: with `φ₀ = φ·1_{(0,κ)}`, `ψ₀` likewise (both in `L¹(ℝ)`),
`F(s)G(s) = ∫ (φ₀ e^{-s·}) ⋆ (ψ₀ e^{-s·}) = ∫ e^{-sx} (φ₀ ⋆ ψ₀)(x) dx`. The convolution
`φ₀ ⋆ ψ₀` vanishes a.e. on `(-∞, κ)`, and on `[κ, ∞)` we have `|e^{-sx}| ≤ e^{-κ Re s}`.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Convolution

namespace TuriMath.TitchmarshConvolution.Lemmas

theorem norm_cexp_neg_mul_le_max {κ t : ℝ} (ht : t ∈ Ioo 0 κ) (s : ℂ) :
    ‖cexp (-(s * t))‖ ≤ Real.exp (κ * max 0 (-s.re)) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  have h1 : (-(s * t)).re = (-s.re) * t := by simp
  rw [h1]
  have h2 : (-s.re) ≤ max 0 (-s.re) := le_max_right _ _
  have h3 : 0 ≤ max 0 (-s.re) := le_max_left _ _
  nlinarith [ht.1, ht.2]

/-- Growth bound: `|F(s)| ≤ C e^{κ max(0,-Re s)}` with `C = ‖ρ‖₁`. -/
theorem norm_lap_le_max {κ : ℝ} {ρ : ℝ → ℂ} (hρ : IntegrableOn ρ (Ioo 0 κ)) (s : ℂ) :
    ‖lap κ ρ s‖ ≤ Real.exp (κ * max 0 (-s.re)) * ∫ t in Ioo 0 κ, ‖ρ t‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hρ.norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_cexp_neg_mul_le_max ht s) (norm_nonneg _)

theorem integrableOn_exp_mul {κ : ℝ} {ρ : ℝ → ℂ} (hρ : IntegrableOn ρ (Ioo 0 κ)) (s : ℂ) :
    IntegrableOn (fun t : ℝ => cexp (-(s * t)) * ρ t) (Ioo 0 κ) := by
  refine Integrable.mono' (hρ.norm.const_mul (Real.exp (κ * ‖s‖))) ?_ ?_
  · exact ((by fun_prop : Continuous fun t : ℝ => cexp (-(s * t))).aestronglyMeasurable).mul hρ.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_cexp_neg_mul_le ht s) (norm_nonneg _)

/-- Truncation to `(0,κ)`. -/
noncomputable def trunc (κ : ℝ) (ρ : ℝ → ℂ) : ℝ → ℂ := (Ioo 0 κ).indicator ρ

theorem integrable_trunc {κ : ℝ} {ρ : ℝ → ℂ} (hρ : IntegrableOn ρ (Ioo 0 κ)) :
    Integrable (trunc κ ρ) :=
  (integrable_indicator_iff measurableSet_Ioo).2 hρ

theorem lap_eq_integral_trunc (κ : ℝ) (ρ : ℝ → ℂ) (s : ℂ) :
    lap κ ρ s = ∫ t : ℝ, cexp (-(s * t)) * trunc κ ρ t := by
  unfold lap trunc
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Ioo 0 κ <;> simp [ht, Set.indicator]

theorem integrable_exp_trunc {κ : ℝ} {ρ : ℝ → ℂ} (hρ : IntegrableOn ρ (Ioo 0 κ)) (s : ℂ) :
    Integrable (fun t : ℝ => cexp (-(s * t)) * trunc κ ρ t) := by
  have := (integrable_indicator_iff measurableSet_Ioo (f := fun t : ℝ => cexp (-(s * t)) * ρ t)
    (μ := volume)).2 (integrableOn_exp_mul hρ s)
  refine this.congr (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Ioo 0 κ <;> simp [ht, trunc, Set.indicator]

theorem convolution_exp_trunc (κ : ℝ) (φ ψ : ℝ → ℂ) (s : ℂ) (x : ℝ) :
    ((fun t : ℝ => cexp (-(s * t)) * trunc κ φ t) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (fun t : ℝ => cexp (-(s * t)) * trunc κ ψ t)) x
      = cexp (-(s * x)) * ((trunc κ φ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (trunc κ ψ)) x := by
  simp only [convolution_def, ContinuousLinearMap.mul_apply', ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  have : cexp (-(s * x)) = cexp (-(s * t)) * cexp (-(s * (x - t : ℝ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

/-- Product of the transforms is the transform of the convolution of the truncations. -/
theorem lap_mul_lap {κ : ℝ} {φ ψ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioo 0 κ))
    (hψ : IntegrableOn ψ (Ioo 0 κ)) (s : ℂ) :
    lap κ φ s * lap κ ψ s
      = ∫ x : ℝ, cexp (-(s * x)) * ((trunc κ φ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (trunc κ ψ)) x := by
  rw [lap_eq_integral_trunc, lap_eq_integral_trunc]
  have := integral_convolution (L := ContinuousLinearMap.mul ℂ ℂ) (ν := volume) (μ := volume)
    (integrable_exp_trunc hφ s) (integrable_exp_trunc hψ s)
  simp only [ContinuousLinearMap.mul_apply'] at this
  rw [← this]
  exact integral_congr_ae (Eventually.of_forall fun x => (convolution_exp_trunc κ φ ψ s x).symm ▸ rfl)

theorem integral_norm_trunc {κ : ℝ} (ρ : ℝ → ℂ) :
    ∫ t, ‖trunc κ ρ t‖ = ∫ t in Ioo 0 κ, ‖ρ t‖ := by
  unfold trunc
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Ioo 0 κ <;> simp [ht, Set.indicator]

/-- `‖φ₀ ⋆ ψ₀‖₁ ≤ ‖φ₀‖₁ ‖ψ₀‖₁`. -/
theorem integral_norm_convolution_le {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ x, ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x‖ ≤ (∫ t, ‖f t‖) * ∫ t, ‖g t‖ := by
  have hC : Integrable (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) :=
    hf.integrable_convolution _ hg
  have hN : Integrable ((fun t => ‖f t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun t => ‖g t‖)) :=
    hf.norm.integrable_convolution _ hg.norm
  have := integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) (ν := volume) (μ := volume)
    hf.norm hg.norm
  simp only [ContinuousLinearMap.mul_apply'] at this
  rw [← this]
  refine integral_mono hC.norm hN fun x => ?_
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp

/-- The convolution of the truncations vanishes a.e. below `κ`, given the hypothesis of A. -/
theorem convolution_trunc_ae_zero {κ : ℝ} {φ ψ : ℝ → ℂ}
    (h : ∀ᵐ x, x ∈ Ioo 0 κ → ∫ t in (0)..x, φ t * ψ (x - t) = 0) :
    ∀ᵐ x : ℝ, x < κ →
      ((trunc κ φ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (trunc κ ψ)) x = 0 := by
  filter_upwards [h] with x hx hxκ
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  by_cases hx0 : 0 < x
  · have h1 := hx ⟨hx0, hxκ⟩
    rw [intervalIntegral.integral_of_le hx0.le, integral_Ioc_eq_integral_Ioo] at h1
    rw [← h1, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioo 0 x
    · have h2 : t ∈ Ioo 0 κ := ⟨ht.1, by linarith [ht.2]⟩
      have h3 : x - t ∈ Ioo 0 κ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp [trunc, ht, h2, h3, Set.indicator]
    · by_cases h2 : t ∈ Ioo 0 κ
      · have h3 : x - t ∉ Ioo 0 κ := fun h3 => ht ⟨h2.1, by linarith [h3.1]⟩
        simp [trunc, ht, h3, Set.indicator]
      · simp [trunc, ht, h2, Set.indicator]
  · push Not at hx0
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    simp only [Pi.zero_apply]
    by_cases ht : t ∈ Ioo 0 κ
    · have : x - t ∉ Ioo 0 κ := fun h => by linarith [h.1, ht.1]
      simp [trunc, this, Set.indicator]
    · simp [trunc, ht, Set.indicator]


/-- **Product estimate.** If `φ*ψ = 0` a.e. on `(0,κ)` then for `Re s ≥ 0`,
`‖F(s) G(s)‖ ≤ e^{-κ Re s} ‖φ‖₁ ‖ψ‖₁`. -/
theorem norm_lap_mul_lap_le {κ : ℝ} {φ ψ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioo 0 κ))
    (hψ : IntegrableOn ψ (Ioo 0 κ))
    (h : ∀ᵐ x, x ∈ Ioo 0 κ → ∫ t in (0)..x, φ t * ψ (x - t) = 0) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖lap κ φ s * lap κ ψ s‖ ≤
      Real.exp (-(κ * s.re)) * ((∫ t in Ioo 0 κ, ‖φ t‖) * ∫ t in Ioo 0 κ, ‖ψ t‖) := by
  rw [lap_mul_lap hφ hψ]
  have hconv := convolution_trunc_ae_zero h
  set C := (trunc κ φ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (trunc κ ψ) with hC
  have h1 : ‖∫ x : ℝ, cexp (-(s * x)) * C x‖ ≤ ∫ x : ℝ, Real.exp (-(κ * s.re)) * ‖C x‖ := by
    refine norm_integral_le_of_norm_le ?_ ?_
    · exact ((integrable_trunc hφ).integrable_convolution _ (integrable_trunc hψ)).norm.const_mul _
    · filter_upwards [hconv] with x hx
      rw [norm_mul]
      by_cases hxκ : x < κ
      · simp [hx hxκ]
      · push Not at hxκ
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Complex.norm_exp, Real.exp_le_exp]
        have : (-(s * x)).re = -(s.re * x) := by simp
        rw [this]
        nlinarith
  refine h1.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have := integral_norm_convolution_le (integrable_trunc hφ) (integrable_trunc hψ)
  rwa [integral_norm_trunc, integral_norm_trunc] at this

end TuriMath.TitchmarshConvolution.Lemmas
