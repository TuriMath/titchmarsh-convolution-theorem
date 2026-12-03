import Mathlib
import Theorems.TitchmarshConvolution.Lemmas.Herglotz
import Theorems.TitchmarshConvolution.Lemmas.LeastMajorant

/-!
# Lemma 3c-3 (Euler): the boundary mass `c(H)` at `1`

For `H` bounded and holomorphic on the unit disc, `H ≢ 0`, put
`c(H) = ½ lim_{r→1⁻} (1-r)(-u*(r))`, where `u* = lhm H` is the least harmonic majorant of `log ‖H‖`.
We show the limit exists (it is `ν({1})` for the Herglotz measure `ν` of `log M - u*`), that `c` is
additive, and that for `a ≥ 0`:
`H · exp(a φ₀)` is bounded on the disc `⟺` `a ≤ c(H)`, with `φ₀(z) = (1+z)/(1-z)`.
-/

open MeasureTheory Complex Set Filter Topology Metric InnerProductSpace
open scoped NNReal ENNReal

namespace TuriMath.TitchmarshConvolution.Lemmas

/-- The boundary mass `c(H) = ½ lim_{r→1⁻} (1-r)(-u*(r))`. -/
noncomputable def bmass (H : ℂ → ℂ) : ℝ :=
  (limUnder (𝓝[<] (1:ℝ)) fun r : ℝ => (1 - r) * (-lhm H (r : ℂ))) / 2

section

variable {H : ℂ → ℂ} {M : ℝ}

/-- A Herglotz measure for `log M - u*`. -/
lemma exists_herglotz_lhm (hH : AnalyticOnNhd ℂ H (ball 0 1)) (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0)
    (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) :
    ∃ ν : Measure Circle, IsFiniteMeasure ν ∧
      ∀ z : ℂ, ‖z‖ < 1 → Real.log M - lhm H z = ∫ ζ, hkern z ζ ∂ν := by
  refine herglotz_exists (w := fun z => Real.log M - lhm H z) ?_ ?_
  · exact (harmonicOnNhd_const _).sub (harmonicOnNhd_lhm hH hne hM)
  · intro z hz
    have := lhm_le_log hH hne hM (z := z) (by simpa using hz)
    show 0 ≤ Real.log M - lhm H z
    linarith

lemma tendsto_boundary_of_repr (hH : AnalyticOnNhd ℂ H (ball 0 1))
    (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0) (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M)
    {ν : Measure Circle} [IsFiniteMeasure ν]
    (hν : ∀ z : ℂ, ‖z‖ < 1 → Real.log M - lhm H z = ∫ ζ, hkern z ζ ∂ν) :
    Tendsto (fun r : ℝ => (1 - r) * (-lhm H (r : ℂ))) (𝓝[<] 1) (𝓝 (2 * ν.real {1})) := by
  have h := tendsto_one_sub_mul_of_representation (w := fun z => Real.log M - lhm H z) hν
  have h0 : Tendsto (fun r : ℝ => (1 - r) * Real.log M) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => (1 - r) * Real.log M) (𝓝 1) (𝓝 ((1 - 1) * Real.log M)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  have := h.sub h0
  simp only [sub_zero] at this
  refine this.congr fun r => ?_
  ring

/-- `c(H) = ν({1})` for any Herglotz measure `ν` of `log M - u*`. -/
lemma bmass_eq (hH : AnalyticOnNhd ℂ H (ball 0 1))
    (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0) (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M)
    {ν : Measure Circle} [IsFiniteMeasure ν]
    (hν : ∀ z : ℂ, ‖z‖ < 1 → Real.log M - lhm H z = ∫ ζ, hkern z ζ ∂ν) :
    bmass H = ν.real {1} := by
  unfold bmass
  rw [(tendsto_boundary_of_repr hH hne hM hν).limUnder_eq]
  ring

/-- The limit defining `c(H)` exists. -/
theorem tendsto_bmass (hH : AnalyticOnNhd ℂ H (ball 0 1))
    (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0) (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) :
    Tendsto (fun r : ℝ => (1 - r) * (-lhm H (r : ℂ))) (𝓝[<] 1) (𝓝 (2 * bmass H)) := by
  obtain ⟨ν, hfin, hν⟩ := exists_herglotz_lhm hH hne hM
  rw [bmass_eq hH hne hM hν]
  exact tendsto_boundary_of_repr hH hne hM hν

theorem bmass_nonneg (hH : AnalyticOnNhd ℂ H (ball 0 1))
    (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0) (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) :
    0 ≤ bmass H := by
  obtain ⟨ν, hfin, hν⟩ := exists_herglotz_lhm hH hne hM
  rw [bmass_eq hH hne hM hν]
  exact measureReal_nonneg

end

/-- **Additivity** of the boundary mass. -/
theorem bmass_mul {H₁ H₂ : ℂ → ℂ} {M₁ M₂ : ℝ} (h₁ : AnalyticOnNhd ℂ H₁ (ball 0 1))
    (h₂ : AnalyticOnNhd ℂ H₂ (ball 0 1)) (hne₁ : ∃ w ∈ ball (0:ℂ) 1, H₁ w ≠ 0)
    (hne₂ : ∃ w ∈ ball (0:ℂ) 1, H₂ w ≠ 0) (hM₁ : ∀ ζ ∈ ball (0:ℂ) 1, ‖H₁ ζ‖ ≤ M₁)
    (hM₂ : ∀ ζ ∈ ball (0:ℂ) 1, ‖H₂ ζ‖ ≤ M₂) :
    bmass (fun ζ => H₁ ζ * H₂ ζ) = bmass H₁ + bmass H₂ := by
  have hp : AnalyticOnNhd ℂ (fun ζ => H₁ ζ * H₂ ζ) (ball 0 1) := h₁.mul h₂
  have hnep := exists_mul_ne_zero h₁ h₂ hne₁ hne₂
  have hMp : ∀ ζ ∈ ball (0:ℂ) 1, ‖H₁ ζ * H₂ ζ‖ ≤ M₁ * M₂ := by
    intro ζ hζ
    rw [norm_mul]
    exact mul_le_mul (hM₁ ζ hζ) (hM₂ ζ hζ) (norm_nonneg _) (M_pos hne₁ hM₁).le
  have t₁ := tendsto_bmass hp hnep hMp
  have t₂ := (tendsto_bmass h₁ hne₁ hM₁).add (tendsto_bmass h₂ hne₂ hM₂)
  have heq : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), (1 - r) * (-lhm (fun ζ => H₁ ζ * H₂ ζ) (r : ℂ))
      = (1 - r) * (-lhm H₁ (r : ℂ)) + (1 - r) * (-lhm H₂ (r : ℂ)) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
    have hz : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2
    rw [lhm_mul h₁ h₂ hne₁ hne₂ hM₁ hM₂ hz]
    ring
  have := tendsto_nhds_unique (t₁.congr' heq) t₂
  linarith

/-- **Main characterization** (Ransford, Cor. 4.2 in the form used): for `a ≥ 0`,
`H · exp(a φ₀)` is bounded on the disc iff `a ≤ c(H)`. -/
theorem bounded_mul_exp_iff {H : ℂ → ℂ} {M : ℝ} (hH : AnalyticOnNhd ℂ H (ball 0 1))
    (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0) (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M)
    {a : ℝ} (ha : 0 ≤ a) :
    (∃ M' : ℝ, ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ * cexp ((a : ℂ) * ((1 + ζ) / (1 - ζ)))‖ ≤ M') ↔
      a ≤ bmass H := by
  have hnorm : ∀ ζ : ℂ, ‖H ζ * cexp ((a : ℂ) * ((1 + ζ) / (1 - ζ)))‖
      = ‖H ζ‖ * Real.exp (a * ((1 + ζ) / (1 - ζ)).re) := by
    intro ζ
    rw [norm_mul, Complex.norm_exp]
    simp
  constructor
  · rintro ⟨M', hM'⟩
    have hbd : ∀ ζ ∈ ball (0:ℂ) 1,
        ‖H ζ‖ ≤ M' * Real.exp (-(a * ((1 + ζ) / (1 - ζ)).re)) := by
      intro ζ hζ
      have := hM' ζ hζ
      rw [hnorm] at this
      have h2 := mul_le_mul_of_nonneg_right this (Real.exp_pos (-(a * ((1 + ζ) / (1 - ζ)).re))).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
    have key := fun z (hz : ‖z‖ < 1) => lhm_add_le_log hH hne hbd (z := z) hz
    have hev : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), a * (1 + r) ≤
        (1 - r) * Real.log M' + (1 - r) * (-lhm H (r : ℂ)) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
      have hz : ‖(r : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2
      have h1 := key _ hz
      have hre : (((1 : ℂ) + (r : ℂ)) / (1 - (r : ℂ))).re = (1 + r) / (1 - r) := by
        have : (((1 : ℂ) + (r : ℂ)) / (1 - (r : ℂ))) = (((1 + r) / (1 - r) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [hre] at h1
      have h1r : 0 < 1 - r := by linarith [hr.2]
      have h2 := mul_le_mul_of_nonneg_left h1 h1r.le
      have h3 : (1 - r) * (a * ((1 + r) / (1 - r))) = a * (1 + r) := by
        field_simp
      nlinarith
    have t1 : Tendsto (fun r : ℝ => a * (1 + r)) (𝓝[<] 1) (𝓝 (a * (1 + 1))) :=
      (((continuous_const.mul (continuous_const.add continuous_id)).tendsto 1)).mono_left
        nhdsWithin_le_nhds
    have t2 : Tendsto (fun r : ℝ => (1 - r) * Real.log M') (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => (1 - r) * Real.log M') (𝓝 1) (𝓝 ((1 - 1) * Real.log M')) :=
        ((continuous_const.sub continuous_id).mul continuous_const).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    have t3 := t2.add (tendsto_bmass hH hne hM)
    have := le_of_tendsto_of_tendsto t1 t3 hev
    linarith
  · intro hac
    obtain ⟨ν, hfin, hν⟩ := exists_herglotz_lhm hH hne hM
    have hc := bmass_eq hH hne hM hν
    have hMp := M_pos hne hM
    refine ⟨M, fun ζ hζ => ?_⟩
    have hz : ‖ζ‖ < 1 := by simpa using hζ
    have hdom : (ENNReal.ofReal a) • Measure.dirac (1 : Circle) ≤ ν := by
      intro s
      simp only [Measure.smul_apply, smul_eq_mul]
      by_cases hs : (1 : Circle) ∈ s
      · rw [Measure.dirac_apply_of_mem hs, mul_one]
        have h1 : ν {1} ≤ ν s := measure_mono (by simpa using hs)
        refine le_trans ?_ h1
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν {1}), ← Measure.real]
        rw [← hc]
        exact ENNReal.ofReal_le_ofReal hac
      · have : Measure.dirac (1 : Circle) s = 0 := by rw [Measure.dirac_apply, Set.indicator_of_notMem hs]
        rw [this]; simp
    have hdom' : ((a.toNNReal : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1 : Circle) ≤ ν := hdom
    have hb := atom_mul_re_le_of_representation (w := fun z => Real.log M - lhm H z) hν hdom' hz
    rw [hnorm]
    by_cases h0 : H ζ = 0
    · simp [h0, hMp.le]
    · have hl := log_norm_le_lhm hH hne hM hz h0
      have hpos : 0 < ‖H ζ‖ := norm_pos_iff.2 h0
      have : Real.log ‖H ζ‖ + a * ((1 + ζ) / (1 - ζ)).re ≤ Real.log M := by
        rw [Real.coe_toNNReal a ha] at hb
        linarith
      have h2 : Real.log (‖H ζ‖ * Real.exp (a * ((1 + ζ) / (1 - ζ)).re)) ≤ Real.log M := by
        rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]; exact this
      exact (Real.log_le_log_iff (mul_pos hpos (Real.exp_pos _)) hMp).1 h2

end TuriMath.TitchmarshConvolution.Lemmas
