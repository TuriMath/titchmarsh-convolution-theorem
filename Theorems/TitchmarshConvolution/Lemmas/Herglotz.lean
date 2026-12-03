import Mathlib

/-!
# Lemma 3c-2 (Euler): Herglotz representation of positive harmonic functions on the disc

Let `w ≥ 0` be harmonic on the open unit disc.  Then there is a finite positive measure `ν` on the
unit circle with `w z = ∫ Re((ζ+z)/(ζ-z)) dν(ζ)`.  Moreover
(a) `(1-r) w(r) → 2 ν({1})` as `r → 1⁻`;
(b) if `a • δ₁ ≤ ν` then `a · Re((1+z)/(1-z)) ≤ w z` on the disc.

Proof of existence: Poisson formula on circles of radius `ρ < 1` gives measures `ν_ρ` with
`w(ρ z) = ∫ kern z dν_ρ` and mass `w 0`; a cluster point of `ν_{ρ_k}` (Mathlib's Prokhorov
compactness) works since the kernel is continuous.
-/

open MeasureTheory Complex Set Filter Topology Metric InnerProductSpace
open scoped NNReal ENNReal

namespace TuriMath.TitchmarshConvolution.Lemmas

/-- The real part of the Herglotz kernel `(ζ+z)/(ζ-z)`. -/
noncomputable def hkern (z : ℂ) (ζ : Circle) : ℝ := (((ζ : ℂ) + z) / ((ζ : ℂ) - z)).re

lemma hkern_eq {z : ℂ} (ζ : Circle) :
    hkern z ζ = (1 - ‖z‖ ^ 2) / ‖(ζ : ℂ) - z‖ ^ 2 := by
  have h := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := z)) (ζ : ℂ)
  simp only [poissonKernel_def, Function.comp_apply, herglotzRieszKernel_def, sub_zero,
    Circle.norm_coe] at h
  unfold hkern
  rw [← h]; simp

lemma norm_sub_pos {z : ℂ} (hz : ‖z‖ < 1) (ζ : Circle) : 0 < ‖(ζ : ℂ) - z‖ := by
  rw [norm_pos_iff, sub_ne_zero]
  rintro h
  rw [← h] at hz; simp at hz

lemma hkern_nonneg {z : ℂ} (hz : ‖z‖ < 1) (ζ : Circle) : 0 ≤ hkern z ζ := by
  rw [hkern_eq]
  have : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  positivity

lemma continuous_hkern {z : ℂ} (hz : ‖z‖ < 1) : Continuous (hkern z) := by
  unfold hkern
  have hc : Continuous (fun ζ : Circle => (ζ : ℂ)) := by fun_prop
  have h2 : Continuous (fun ζ : Circle => ((ζ : ℂ) + z) / ((ζ : ℂ) - z)) := by
    have hne : ∀ ζ : Circle, (ζ : ℂ) - z ≠ 0 := fun ζ h => by
      have := norm_sub_pos hz ζ
      rw [h] at this; simp at this
    exact (hc.add continuous_const).div (hc.sub continuous_const) hne
  exact Complex.continuous_re.comp h2

/-- The measure on the circle with density `(2π)⁻¹ w(ρ ζ)` (w.r.t. arclength). -/
noncomputable def rhoMeasure (w : ℂ → ℝ) (ρ : ℝ) : Measure Circle :=
  Measure.map Circle.exp
    ((volume.restrict (Ioc 0 (2 * Real.pi))).withDensity
      (fun θ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * w (ρ * cexp (θ * I)))))

section rho

variable {w : ℂ → ℝ} {ρ : ℝ}

lemma continuous_rho_density (hw : ContinuousOn w (ball 0 1)) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Continuous (fun θ : ℝ => w (ρ * cexp (θ * I))) := by
  refine hw.comp_continuous (by fun_prop) fun θ => ?_
  simp [abs_of_pos hρ0, hρ1]

lemma isFiniteMeasure_rhoMeasure (hw : ContinuousOn w (ball 0 1)) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsFiniteMeasure (rhoMeasure w ρ) := by
  have hc := continuous_rho_density hw hρ0 hρ1
  have hi : IntegrableOn (fun θ : ℝ => (2 * Real.pi)⁻¹ * w (ρ * cexp (θ * I))) (Ioc 0 (2 * Real.pi)) :=
    (continuous_const.mul hc).integrableOn_Ioc
  have : IsFiniteMeasure ((volume.restrict (Ioc 0 (2 * Real.pi))).withDensity
      (fun θ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * w (ρ * cexp (θ * I))))) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  unfold rhoMeasure
  infer_instance

lemma integral_rhoMeasure (hw : ContinuousOn w (ball 0 1)) (hpos : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ w z)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (f : Circle → ℝ) (hf : Continuous f) :
    ∫ ζ, f ζ ∂(rhoMeasure w ρ) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..2 * Real.pi, w (ρ * cexp (θ * I)) * f (Circle.exp θ) := by
  have hc := continuous_rho_density hw hρ0 hρ1
  have hnn : ∀ θ : ℝ, 0 ≤ w (ρ * cexp (θ * I)) := fun θ =>
    hpos _ (by simp [abs_of_pos hρ0, hρ1])
  unfold rhoMeasure
  rw [integral_map Circle.exp.continuous.aemeasurable hf.aestronglyMeasurable]
  have key := integral_withDensity_eq_integral_toReal_smul₀
    (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
    (f := fun θ : ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * w (ρ * cexp (θ * I))))
    (ENNReal.measurable_ofReal.comp (continuous_const.mul hc).measurable).aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun θ => f (Circle.exp θ))
  rw [key]
  rw [intervalIntegral.integral_of_le (by positivity), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hnn θ))]
  ring

lemma integral_rhoMeasure_hkern (hh : HarmonicOnNhd w (ball 0 1))
    (hpos : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ w z)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ ζ, hkern z ζ ∂(rhoMeasure w ρ) = w (ρ * z) := by
  have hcont : ContinuousOn w (ball 0 1) := fun x hx => (hh x hx).1.continuousAt.continuousWithinAt
  rw [integral_rhoMeasure hcont hpos hρ0 hρ1 _ (continuous_hkern hz)]
  have hcl : HarmonicOnNhd w (closedBall 0 ρ) := hh.mono (closedBall_subset_ball hρ1)
  have hu : (ρ : ℂ) * z ∈ ball (0:ℂ) ρ := by
    simp [abs_of_pos hρ0, hz, hρ0]
  have hP := hcl.circleAverage_re_herglotzRieszKernel_smul hu
  rw [Real.circleAverage_def] at hP
  rw [← hP, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have : herglotzRieszKernel 0 (ρ * z) (ρ * cexp (θ * I)) = (cexp (θ * I) + z) / (cexp (θ * I) - z) := by
    simp only [herglotzRieszKernel_def, sub_zero]
    rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ hρ]
  simp only [Pi.mul_apply, Function.comp_apply, smul_eq_mul, hkern, Circle.coe_exp,
    circleMap_zero, this]
  ring

lemma hkern_zero (ζ : Circle) : hkern 0 ζ = 1 := by
  have : (ζ : ℂ) ≠ 0 := ζ.coe_ne_zero
  simp [hkern, this]

lemma real_univ_rhoMeasure (hh : HarmonicOnNhd w (ball 0 1))
    (hpos : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ w z) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (rhoMeasure w ρ).real univ = w 0 := by
  have := integral_rhoMeasure_hkern hh hpos hρ0 hρ1 (z := 0) (by simp)
  simpa [hkern_zero] using this

end rho

theorem herglotz_exists {w : ℂ → ℝ} (hh : HarmonicOnNhd w (ball 0 1))
    (hpos : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ w z) :
    ∃ ν : Measure Circle, IsFiniteMeasure ν ∧ ∀ z : ℂ, ‖z‖ < 1 → w z = ∫ ζ, hkern z ζ ∂ν := by
  have hcont : ContinuousOn w (ball 0 1) := fun x hx => (hh x hx).1.continuousAt.continuousWithinAt
  set ρ : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2) with hρdef
  have hk2 : ∀ k : ℕ, (2 : ℝ) ≤ (k : ℝ) + 2 := fun k => by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hρ0 : ∀ k, 0 < ρ k := fun k => by
    have := hk2 k
    simp only [hρdef]
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hρ1 : ∀ k, ρ k < 1 := fun k => by
    have := hk2 k
    simp only [hρdef]
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hρlim : Tendsto ρ atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr fun k => by
        simp; ring_nf
    simpa [hρdef] using (tendsto_const_nhds (x := (1:ℝ))).sub this
  have hfin : ∀ k, IsFiniteMeasure (rhoMeasure w (ρ k)) := fun k =>
    isFiniteMeasure_rhoMeasure hcont (hρ0 k) (hρ1 k)
  let m : ℕ → FiniteMeasure Circle := fun k => ⟨rhoMeasure w (ρ k), hfin k⟩
  have hmass : ∀ k, (m k).mass ≤ (w 0).toNNReal := fun k => by
    rw [← NNReal.coe_le_coe]
    have h1 := real_univ_rhoMeasure hh hpos (hρ0 k) (hρ1 k)
    have h2 : ((m k).mass : ℝ) = (rhoMeasure w (ρ k)).real univ := by
      simp [FiniteMeasure.mass, m, Measure.real, ENNReal.coe_toNNReal_eq_toReal]
    rw [h2, h1, Real.coe_toNNReal']
    exact le_max_left _ _
  obtain ⟨ν, -, hν⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace Circle
    (w 0).toNNReal).exists_mapClusterPt (f := atTop) (u := m)
    (tendsto_principal.2 (Eventually.of_forall hmass))
  refine ⟨(ν : Measure Circle), inferInstance, fun z hz => ?_⟩
  have hF : Continuous fun μ : FiniteMeasure Circle => ∫ ζ, hkern z ζ ∂(μ : Measure Circle) :=
    FiniteMeasure.continuous_integral_continuousMap (⟨hkern z, continuous_hkern hz⟩ : C(Circle, ℝ))
  have h1 := hν.continuousAt_comp hF.continuousAt
  have hlim : Tendsto ((fun μ : FiniteMeasure Circle => ∫ ζ, hkern z ζ ∂(μ : Measure Circle)) ∘ m)
      atTop (𝓝 (w z)) := by
    have hzb : z ∈ ball (0:ℂ) 1 := by simpa using hz
    have hc : ContinuousAt w z := (hh z hzb).1.continuousAt
    have h3 : Tendsto (fun k => (ρ k : ℂ) * z) atTop (𝓝 z) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp hρlim).mul_const z
    refine (hc.tendsto.comp h3).congr fun k => ?_
    simp only [Function.comp_apply]
    exact (integral_rhoMeasure_hkern hh hpos (hρ0 k) (hρ1 k) hz).symm
  have : ClusterPt (∫ ζ, hkern z ζ ∂(ν : Measure Circle)) (𝓝 (w z)) := ClusterPt.mono h1 hlim
  exact (eq_of_nhds_neBot this).symm

/-- `(1-r) · Re K(r, ζ)` as an explicit expression. -/
lemma one_sub_mul_hkern {r : ℝ} (ζ : Circle) :
    (1 - r) * hkern (r : ℂ) ζ = (1 - r) * (1 - r ^ 2) / ‖(ζ : ℂ) - r‖ ^ 2 := by
  rw [hkern_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

lemma norm_sub_ge {r : ℝ} (hr : 0 < r) (ζ : Circle) : 1 - r ≤ ‖(ζ : ℂ) - r‖ := by
  have := norm_sub_norm_le (ζ : ℂ) (r : ℂ)
  have h2 := norm_sub_rev (r : ℂ) (ζ : ℂ)
  rw [Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at *
  linarith [norm_sub_norm_le (ζ : ℂ) (r : ℂ)]

/-- **(a)** The atom of `ν` at `1` is the radial limit of `(1-r) w(r)`, up to the factor 2. -/
theorem tendsto_one_sub_mul_of_representation {w : ℂ → ℝ} {ν : Measure Circle} [IsFiniteMeasure ν]
    (hw : ∀ z : ℂ, ‖z‖ < 1 → w z = ∫ ζ, hkern z ζ ∂ν) :
    Tendsto (fun r : ℝ => (1 - r) * w r) (𝓝[<] 1) (𝓝 (2 * ν.real {1})) := by
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr using hr
  let G : ℝ → Circle → ℝ := fun r ζ => (1 - r) * (1 - r ^ 2) / ‖(ζ : ℂ) - r‖ ^ 2
  have hcongr : ∀ᶠ r : ℝ in 𝓝[<] 1, (1 - r) * w r = ∫ ζ, G r ζ ∂ν := by
    filter_upwards [hev] with r hr
    rw [hw r (by simpa [abs_of_pos hr.1] using hr.2), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ζ => one_sub_mul_hkern ζ)
  have hind : ∫ ζ, (({1} : Set Circle).indicator (fun _ => (2:ℝ)) ζ) ∂ν = 2 * ν.real {1} := by
    rw [integral_indicator_const _ (measurableSet_singleton _)]
    simp [mul_comm]
  rw [← hind]
  refine Tendsto.congr' (hcongr.mono fun r h => h.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ)) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun r => Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [hev] with r hr
    refine Eventually.of_forall fun ζ => ?_
    have hd := norm_sub_ge hr.1 ζ
    have hd2 : (1 - r) ^ 2 ≤ ‖(ζ : ℂ) - r‖ ^ 2 := by
      have : 0 ≤ 1 - r := by linarith [hr.2]
      exact pow_le_pow_left₀ this hd 2
    have hpos : 0 < (1 - r) ^ 2 := by have : 0 < 1 - r := by linarith [hr.2]
                                      positivity
    have hnn : 0 ≤ (1 - r) * (1 - r ^ 2) := by
      have : 0 < 1 - r := by linarith [hr.2]
      have : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      positivity
    have hnn2 : 0 ≤ G r ζ := by simp only [G]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn2]
    simp only [G]
    rw [div_le_iff₀ (lt_of_lt_of_le hpos hd2)]
    nlinarith [hr.1, hr.2]
  · refine Eventually.of_forall fun ζ => ?_
    by_cases h1 : ζ = 1
    · subst h1
      have : Tendsto (fun r : ℝ => 1 + r) (𝓝[<] 1) (𝓝 2) := by
        have := ((tendsto_const_nhds (x := (1:ℝ))).add tendsto_id).mono_left
          (nhdsWithin_le_nhds (s := Iio (1:ℝ)) (a := 1))
        norm_num at this
        simpa [one_add_one_eq_two] using this
      rw [Set.indicator_of_mem (Set.mem_singleton _)]
      refine this.congr' ?_
      filter_upwards [hev] with r hr
      have h1r : 0 < 1 - r := by linarith [hr.2]
      have : ‖((1 : Circle) : ℂ) - r‖ = 1 - r := by
        simp only [Circle.coe_one]
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h1r]
      simp only [G, this]
      field_simp
      ring
    · have hne : ‖(ζ : ℂ) - ((1 : ℝ) : ℂ)‖ ≠ 0 := by
        rw [norm_ne_zero_iff, sub_ne_zero]
        intro h; apply h1; apply Subtype.ext; simpa using h
      have hca : ContinuousAt (fun r : ℝ => G r ζ) 1 := by
        simp only [G]
        have hc1 : Continuous fun r : ℝ => (1 - r) * (1 - r ^ 2) :=
          (continuous_const.sub continuous_id).mul (continuous_const.sub (continuous_id.pow 2))
        have hc2 : Continuous fun r : ℝ => ‖(ζ : ℂ) - r‖ ^ 2 :=
          ((continuous_const.sub Complex.continuous_ofReal).norm).pow 2
        exact hc1.continuousAt.div hc2.continuousAt (by simpa using pow_ne_zero 2 hne)
      have := hca.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)) (a := 1))
      simpa [G, Set.indicator_of_notMem (show ζ ∉ ({1} : Set Circle) from h1)] using this

/-- **(b)** If `ν ≥ a δ₁` then `w ≥ a · Re φ₀`, where `Re φ₀(z) = Re((1+z)/(1-z))`. -/
theorem atom_mul_re_le_of_representation {w : ℂ → ℝ} {ν : Measure Circle} [IsFiniteMeasure ν]
    (hw : ∀ z : ℂ, ‖z‖ < 1 → w z = ∫ ζ, hkern z ζ ∂ν) {a : ℝ≥0}
    (ha : (a : ℝ≥0∞) • Measure.dirac (1 : Circle) ≤ ν) {z : ℂ} (hz : ‖z‖ < 1) :
    (a : ℝ) * ((1 + z) / (1 - z)).re ≤ w z := by
  rw [hw z hz]
  have hint : Integrable (hkern z) ν :=
    (continuous_hkern hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have := integral_mono_measure ha (Eventually.of_forall (hkern_nonneg hz)) hint
  rw [integral_smul_measure, integral_dirac] at this
  simpa [hkern] using this

end TuriMath.TitchmarshConvolution.Lemmas
