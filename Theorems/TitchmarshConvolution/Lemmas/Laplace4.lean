import Mathlib

/-!
# Lemma 4 (part): Laplace transforms on `(0, κ)` are entire, with growth bounds (Euler)
Self-contained (does not depend on the Lemma 2 file).
-/

open MeasureTheory Complex Set Filter Topology

namespace TuriMath.TitchmarshConvolution.Lemmas

/-- `lap κ ρ s = ∫_{(0,κ)} e^{-st} ρ(t) dt`. -/
noncomputable def lap (κ : ℝ) (ρ : ℝ → ℂ) (s : ℂ) : ℂ := ∫ t in Ioo 0 κ, cexp (-(s * t)) * ρ t

theorem norm_cexp_neg_mul_le {κ t : ℝ} (ht : t ∈ Ioo 0 κ) (s : ℂ) :
    ‖cexp (-(s * t))‖ ≤ Real.exp (κ * ‖s‖) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  have h1 : (-(s * t)).re = -(s.re * t) := by simp
  rw [h1]
  have : |s.re| ≤ ‖s‖ := abs_re_le_norm s
  nlinarith [ht.1, ht.2, neg_abs_le s.re, abs_nonneg s.re, norm_nonneg s, le_abs_self (-s.re)]

theorem differentiable_lap {κ : ℝ} {ρ : ℝ → ℂ} (hρ : IntegrableOn ρ (Ioo 0 κ)) :
    Differentiable ℂ (lap κ ρ) := by
  intro x₀
  have hκ : ∀ t ∈ Ioo 0 κ, (0:ℝ) ≤ t := fun t ht => ht.1.le
  let bound : ℝ → ℝ := fun t => κ * Real.exp (κ * (‖x₀‖ + 1)) * ‖ρ t‖
  have hmeas : ∀ x : ℂ, AEStronglyMeasurable (fun t : ℝ => cexp (-(x * t)) * ρ t)
      (volume.restrict (Ioo 0 κ)) := fun x =>
    (by fun_prop : Continuous fun t : ℝ => cexp (-(x * t))).aestronglyMeasurable.mul hρ.1
  have hint : ∀ x : ℂ, Integrable (fun t : ℝ => cexp (-(x * t)) * ρ t) (volume.restrict (Ioo 0 κ)) :=
    fun x => by
      refine Integrable.mono' (hρ.norm.const_mul (Real.exp (κ * ‖x‖))) (hmeas x) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_cexp_neg_mul_le ht x) (norm_nonneg _)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo 0 κ))
    (F := fun (x : ℂ) (t : ℝ) => cexp (-(x * t)) * ρ t)
    (F' := fun (x : ℂ) (t : ℝ) => (-(t:ℂ)) * cexp (-(x * t)) * ρ t)
    (bound := bound) (x₀ := x₀) (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall hmeas) (hint x₀) ?_ ?_ ?_ ?_
  · exact this.2.differentiableAt
  · have hc : Continuous fun t : ℝ => (-(t:ℂ)) * cexp (-(x₀ * t)) := by fun_prop
    exact hc.aestronglyMeasurable.mul hρ.1 |>.congr (Eventually.of_forall fun t => by simp [mul_assoc])
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht x hx
    have hx' : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have := Metric.mem_ball.1 hx
      have h4 := norm_sub_norm_le x x₀
      rw [dist_eq_norm] at this
      linarith
    have h1 := norm_cexp_neg_mul_le ht x
    have h2 : Real.exp (κ * ‖x‖) ≤ Real.exp (κ * (‖x₀‖ + 1)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx' (by linarith [ht.1, ht.2]))
    have h3 : ‖(-(t:ℂ))‖ ≤ κ := by simpa [abs_of_pos ht.1] using ht.2.le
    simp only [bound, norm_mul]
    have h5 : ‖cexp (-(x * t))‖ ≤ Real.exp (κ * (‖x₀‖ + 1)) := h1.trans h2
    have h6 : (0:ℝ) ≤ κ := by linarith [ht.1, ht.2]
    gcongr
  · exact (hρ.norm.const_mul (κ * Real.exp (κ * (‖x₀‖ + 1)))).congr (by
      filter_upwards with t; simp [bound, mul_assoc])
  · filter_upwards with t x _
    have h : HasDerivAt (fun x : ℂ => -(x * (t:ℂ))) (-(t:ℂ)) x := by
      have := ((hasDerivAt_id' x).mul_const (t:ℂ)).fun_neg
      simpa using this
    have h2 := (h.cexp).mul_const (ρ t)
    convert h2 using 1
    ring

end TuriMath.TitchmarshConvolution.Lemmas
