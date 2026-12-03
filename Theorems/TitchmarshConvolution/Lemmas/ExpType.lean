import Mathlib
import Theorems.TitchmarshConvolution.Lemmas.BoundaryMass

/-!
# Lemma 3c-4 (Euler): Ransford's Proposition 3.1 on the half-plane

If `F, G` are holomorphic on `{Re z > 0}` with `‖F z‖ ≤ A e^{a Re z}`, `‖G z‖ ≤ B e^{b Re z}`
(`a, b ≥ 0`) and both are unbounded, then `F · G` is unbounded.
Proof: pull back by `φ₀(ζ) = (1+ζ)/(1-ζ)`, use the boundary mass `c` of Lemma 3c-3.
-/

open MeasureTheory Complex Set Filter Topology Metric

namespace TuriMath.TitchmarshConvolution.Lemmas

/-- The Cayley map `φ₀(ζ) = (1+ζ)/(1-ζ)` from the disc to the right half-plane. -/
noncomputable def phi0 (ζ : ℂ) : ℂ := (1 + ζ) / (1 - ζ)

lemma one_sub_ne_zero_of_norm_lt {ζ : ℂ} (hζ : ‖ζ‖ < 1) : (1 : ℂ) - ζ ≠ 0 := by
  intro h
  have : ζ = 1 := by linear_combination -h
  rw [this] at hζ; simp at hζ

lemma re_phi0_pos {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 0 < (phi0 ζ).re := by
  have h1 := one_sub_ne_zero_of_norm_lt hζ
  have hns : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.2 h1
  unfold phi0
  rw [Complex.div_re]
  have hn : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hlt : ζ.re ^ 2 + ζ.im ^ 2 < 1 := by
    rw [← hn]; nlinarith [norm_nonneg ζ]
  have : ((1 + ζ).re * (1 - ζ).re / Complex.normSq (1 - ζ)
      + (1 + ζ).im * (1 - ζ).im / Complex.normSq (1 - ζ))
      = (1 - (ζ.re ^ 2 + ζ.im ^ 2)) / Complex.normSq (1 - ζ) := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
      Complex.one_im]
    rw [← add_div]; congr 1; ring
  rw [this]
  exact div_pos (by linarith) hns

lemma phi0_surj {z : ℂ} (hz : 0 < z.re) : ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ phi0 ζ = z := by
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  refine ⟨(z - 1) / (z + 1), ?_, ?_⟩
  · rw [norm_div, div_lt_one (norm_pos_iff.2 hz1)]
    have h1 : ‖z - 1‖ ^ 2 < ‖z + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
        Complex.one_im]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1
  · unfold phi0
    field_simp
    ring

lemma differentiableOn_phi0 : DifferentiableOn ℂ phi0 (ball 0 1) := by
  intro ζ hζ
  have hz : ‖ζ‖ < 1 := by simpa using hζ
  have := one_sub_ne_zero_of_norm_lt hz
  unfold phi0
  exact ((differentiableAt_const _).add differentiableAt_id).div
    ((differentiableAt_const _).sub differentiableAt_id) this |>.differentiableWithinAt

/-- The pulled-back, normalized function. -/
noncomputable def Hfun (F : ℂ → ℂ) (a : ℝ) (ζ : ℂ) : ℂ := F (phi0 ζ) * cexp (-(a : ℂ) * phi0 ζ)

lemma Hfun_mul_exp (F : ℂ → ℂ) (a : ℝ) (ζ : ℂ) :
    Hfun F a ζ * cexp ((a : ℂ) * ((1 + ζ) / (1 - ζ))) = F (phi0 ζ) := by
  unfold Hfun phi0
  rw [mul_assoc, ← Complex.exp_add]
  have : -(a : ℂ) * ((1 + ζ) / (1 - ζ)) + (a : ℂ) * ((1 + ζ) / (1 - ζ)) = 0 := by ring
  rw [this, Complex.exp_zero, mul_one]

section
variable {F : ℂ → ℂ} {A a : ℝ}

lemma analytic_Hfun (hF : DifferentiableOn ℂ F {z | 0 < z.re}) (a : ℝ) :
    AnalyticOnNhd ℂ (Hfun F a) (ball 0 1) := by
  have hd : DifferentiableOn ℂ (Hfun F a) (ball 0 1) := by
    unfold Hfun
    refine DifferentiableOn.mul ?_ ?_
    · refine hF.comp differentiableOn_phi0 ?_
      intro ζ hζ
      exact re_phi0_pos (by simpa using hζ)
    · exact (((differentiableOn_const _).mul differentiableOn_phi0).cexp)
  exact hd.analyticOnNhd isOpen_ball

lemma norm_Hfun_le (hbd : ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ A * Real.exp (a * z.re)) {ζ : ℂ}
    (hζ : ‖ζ‖ < 1) : ‖Hfun F a ζ‖ ≤ A := by
  unfold Hfun
  rw [norm_mul, Complex.norm_exp]
  have h := hbd _ (re_phi0_pos hζ)
  have : (-(a : ℂ) * phi0 ζ).re = -(a * (phi0 ζ).re) := by simp
  rw [this]
  calc ‖F (phi0 ζ)‖ * Real.exp (-(a * (phi0 ζ).re))
      ≤ A * Real.exp (a * (phi0 ζ).re) * Real.exp (-(a * (phi0 ζ).re)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = A := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma exists_ne_zero_Hfun (hunb : ¬∃ M : ℝ, ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M) :
    ∃ w ∈ ball (0:ℂ) 1, Hfun F a w ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hunb
  refine ⟨0, fun z hz => ?_⟩
  obtain ⟨ζ, hζ, rfl⟩ := phi0_surj hz
  have := hcon ζ (by simpa using hζ)
  unfold Hfun at this
  rcases mul_eq_zero.1 this with h | h
  · simp [h]
  · exact absurd h (Complex.exp_ne_zero _)

lemma bmass_lt (hF : DifferentiableOn ℂ F {z | 0 < z.re})
    (hbd : ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ A * Real.exp (a * z.re)) (ha : 0 ≤ a)
    (hunb : ¬∃ M : ℝ, ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M) :
    bmass (Hfun F a) < a := by
  by_contra hge
  push_neg at hge
  have hiff := bounded_mul_exp_iff (analytic_Hfun hF a) (exists_ne_zero_Hfun hunb)
    (fun ζ hζ => norm_Hfun_le hbd (by simpa using hζ)) ha
  obtain ⟨M', hM'⟩ := hiff.2 hge
  apply hunb
  refine ⟨M', fun z hz => ?_⟩
  obtain ⟨ζ, hζ, rfl⟩ := phi0_surj hz
  have := hM' ζ (by simpa using hζ)
  rwa [Hfun_mul_exp] at this

end

/-- **Ransford, Prop. 3.1 (half-plane form).** -/
theorem not_bounded_mul {F G : ℂ → ℂ} {A B a b : ℝ}
    (hF : DifferentiableOn ℂ F {z | 0 < z.re}) (hG : DifferentiableOn ℂ G {z | 0 < z.re})
    (hFb : ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ A * Real.exp (a * z.re))
    (hGb : ∀ z : ℂ, 0 < z.re → ‖G z‖ ≤ B * Real.exp (b * z.re))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hFu : ¬∃ M : ℝ, ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M)
    (hGu : ¬∃ M : ℝ, ∀ z : ℂ, 0 < z.re → ‖G z‖ ≤ M) :
    ¬∃ M : ℝ, ∀ z : ℂ, 0 < z.re → ‖F z * G z‖ ≤ M := by
  rintro ⟨M, hM⟩
  have h₁ := analytic_Hfun hF a
  have h₂ := analytic_Hfun hG b
  have hne₁ := exists_ne_zero_Hfun (a := a) hFu
  have hne₂ := exists_ne_zero_Hfun (a := b) hGu
  have hM₁ : ∀ ζ ∈ ball (0:ℂ) 1, ‖Hfun F a ζ‖ ≤ A := fun ζ hζ =>
    norm_Hfun_le hFb (by simpa using hζ)
  have hM₂ : ∀ ζ ∈ ball (0:ℂ) 1, ‖Hfun G b ζ‖ ≤ B := fun ζ hζ =>
    norm_Hfun_le hGb (by simpa using hζ)
  have hlt₁ := bmass_lt hF hFb ha hFu
  have hlt₂ := bmass_lt hG hGb hb hGu
  have hadd := bmass_mul h₁ h₂ hne₁ hne₂ hM₁ hM₂
  have hp : AnalyticOnNhd ℂ (fun ζ => Hfun F a ζ * Hfun G b ζ) (ball 0 1) := h₁.mul h₂
  have hnep := exists_mul_ne_zero h₁ h₂ hne₁ hne₂
  have hMp : ∀ ζ ∈ ball (0:ℂ) 1, ‖Hfun F a ζ * Hfun G b ζ‖ ≤ A * B := by
    intro ζ hζ
    rw [norm_mul]
    exact mul_le_mul (hM₁ ζ hζ) (hM₂ ζ hζ) (norm_nonneg _) (M_pos hne₁ hM₁).le
  have hiff := bounded_mul_exp_iff hp hnep hMp (add_nonneg ha hb)
  have : ∃ M' : ℝ, ∀ ζ ∈ ball (0:ℂ) 1,
      ‖(fun ζ => Hfun F a ζ * Hfun G b ζ) ζ *
        cexp (((a + b : ℝ) : ℂ) * ((1 + ζ) / (1 - ζ)))‖ ≤ M' := by
    refine ⟨M, fun ζ hζ => ?_⟩
    have e1 := Hfun_mul_exp F a ζ
    have e2 := Hfun_mul_exp G b ζ
    have : Hfun F a ζ * Hfun G b ζ * cexp (((a + b : ℝ) : ℂ) * ((1 + ζ) / (1 - ζ)))
        = F (phi0 ζ) * G (phi0 ζ) := by
      rw [← e1, ← e2]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
    simp only
    rw [this]
    exact hM _ (re_phi0_pos (by simpa using hζ))
  have := hiff.1 this
  linarith

end TuriMath.TitchmarshConvolution.Lemmas
