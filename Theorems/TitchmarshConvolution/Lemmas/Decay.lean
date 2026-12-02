import Theorems.TitchmarshConvolution.Lemmas.Laplace4
import Theorems.TitchmarshConvolution.Lemmas.FourierUniq

/-!
# Lemma 4 (Euler): decay rate along the positive real axis forces vanishing on `(0, λ)`

If `φ ∈ L¹(0,κ)` and `F(x) = ∫₀^κ φ(t) e^{-xt} dt` satisfies `|F(x)| ≤ C e^{-λx}` for real `x ≥ 0`
(with `0 ≤ λ ≤ κ`), then `φ = 0` a.e. on `(0, λ)`.

Proof. `H(s) = e^{λs} F(s)` is entire of exponential type, bounded by `‖φ‖₁` on `iℝ` and bounded
on `[0,∞)`, so Phragmén–Lindelöf gives `|H| ≤ ‖φ‖₁` on `Re s ≥ 0`. Split `φ = φ₁ + φ₂` with
`φ₁ = φ·1_{(0,λ)}`, `φ₂ = φ·1_{[λ,∞)}`. The `φ₂` part `R` of `H` is bounded by `‖φ‖₁` on `Re s ≥ 0`,
the `φ₁` part `G` is bounded by `‖φ‖₁` on `Re s ≤ 0`; so `G = H - R` is bounded entire, hence
constant (Liouville), and tends to `0` along `-n`, so `G = 0`. Then the Fourier transform of `φ₁`
vanishes and `φ₁ = 0` a.e.
-/

open MeasureTheory Complex Set Filter Topology
open scoped FourierTransform

namespace TuriMath.TitchmarshConvolution.Lemmas

/-- `E l κ ψ s = e^{ls} ∫_{(0,κ)} e^{-st} ψ(t) dt = ∫_{(0,κ)} e^{s(l-t)} ψ(t) dt`. -/
theorem exp_mul_lap_eq (l κ : ℝ) (ψ : ℝ → ℂ) (s : ℂ) :
    cexp (l * s) * lap κ ψ s = ∫ t in Ioo 0 κ, cexp (s * (l - t)) * ψ t := by
  unfold lap
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem norm_exp_mul_sub (s : ℂ) (l t : ℝ) : ‖cexp (s * (l - t))‖ = Real.exp (s.re * (l - t)) := by
  rw [Complex.norm_exp]; simp

theorem norm_exp_mul_lap_le {l κ : ℝ} {ψ : ℝ → ℂ} (hψ : IntegrableOn ψ (Ioo 0 κ)) (s : ℂ)
    (h : ∀ t ∈ Ioo 0 κ, ψ t ≠ 0 → s.re * (l - t) ≤ 0) :
    ‖cexp (l * s) * lap κ ψ s‖ ≤ ∫ t in Ioo 0 κ, ‖ψ t‖ := by
  rw [exp_mul_lap_eq]
  refine norm_integral_le_of_norm_le hψ.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul]
  by_cases h0 : ψ t = 0
  · simp [h0]
  · have : ‖cexp (s * (l - t))‖ ≤ 1 := by
      rw [norm_exp_mul_sub]; exact Real.exp_le_one_iff.2 (h t ht h0)
    exact mul_le_of_le_one_left (norm_nonneg _) this

theorem norm_lap_le {κ : ℝ} {φ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioo 0 κ)) (s : ℂ) :
    ‖lap κ φ s‖ ≤ Real.exp (κ * ‖s‖) * ∫ t in Ioo 0 κ, ‖φ t‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hφ.norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_cexp_neg_mul_le ht s) (norm_nonneg _)

theorem lap_add {κ : ℝ} {ψ₁ ψ₂ : ℝ → ℂ} (h₁ : IntegrableOn ψ₁ (Ioo 0 κ))
    (h₂ : IntegrableOn ψ₂ (Ioo 0 κ)) (s : ℂ) :
    lap κ (fun t => ψ₁ t + ψ₂ t) s = lap κ ψ₁ s + lap κ ψ₂ s := by
  unfold lap
  rw [← integral_add]
  · simp only [mul_add]
  · refine Integrable.mono' (h₁.norm.const_mul (Real.exp (κ * ‖s‖))) ?_ ?_
    · exact ((by fun_prop : Continuous fun t : ℝ => cexp (-(s * t))).aestronglyMeasurable).mul h₁.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_cexp_neg_mul_le ht s) (norm_nonneg _)
  · refine Integrable.mono' (h₂.norm.const_mul (Real.exp (κ * ‖s‖))) ?_ ?_
    · exact ((by fun_prop : Continuous fun t : ℝ => cexp (-(s * t))).aestronglyMeasurable).mul h₂.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_cexp_neg_mul_le ht s) (norm_nonneg _)

theorem integral_norm_indicator_le {κ : ℝ} {φ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioo 0 κ))
    (S : Set ℝ) :
    ∫ t in Ioo 0 κ, ‖S.indicator φ t‖ ≤ ∫ t in Ioo 0 κ, ‖φ t‖ := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hφ.norm ?_
  exact Eventually.of_forall fun t => by
    by_cases ht : t ∈ S <;> simp [ht]

/-- Phragmén–Lindelöf step: `H = e^{ls} F` is bounded by `‖φ‖₁` on `Re s ≥ 0`. -/
theorem norm_H_le {κ l : ℝ} {φ : ℝ → ℂ} (hl0 : 0 ≤ l)
    (hφ : IntegrableOn φ (Ioo 0 κ)) (C : ℝ)
    (hdecay : ∀ x : ℝ, 0 ≤ x → ‖lap κ φ x‖ ≤ C * Real.exp (-(l * x))) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖cexp (l * z) * lap κ φ z‖ ≤ ∫ t in Ioo 0 κ, ‖φ t‖ := by
  set L := ∫ t in Ioo 0 κ, ‖φ t‖ with hL
  have hL0 : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hHd : Differentiable ℂ (fun s => cexp (l * s) * lap κ φ s) :=
    (by fun_prop : Differentiable ℂ fun s => cexp (l * s)).mul (differentiable_lap hφ)
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real (f := fun s => cexp (l * s) * lap κ φ s)
    hHd.diffContOnCl ?_ ?_ ?_ hz
  · refine ⟨1, one_lt_two, κ + l, Asymptotics.IsBigO.of_bound L (Eventually.of_forall fun s => ?_)⟩
    have h1 : ‖cexp (l * s)‖ ≤ Real.exp (l * ‖s‖) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have : (l * s).re = l * s.re := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (abs_re_le_norm s)) hl0
    have h2 := norm_lap_le hφ s
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_one]
    calc ‖cexp (l * s)‖ * ‖lap κ φ s‖ ≤ Real.exp (l * ‖s‖) * (Real.exp (κ * ‖s‖) * L) :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = L * Real.exp ((κ + l) * ‖s‖) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
  · refine Filter.isBoundedUnder_of_eventually_le (a := C) ?_
    filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with x hx
    rw [norm_mul]
    have h1 : ‖cexp (l * (x:ℂ))‖ = Real.exp (l * x) := by
      rw [Complex.norm_exp]; simp
    rw [h1]
    calc Real.exp (l * x) * ‖lap κ φ x‖ ≤ Real.exp (l * x) * (C * Real.exp (-(l * x))) :=
          mul_le_mul_of_nonneg_left (hdecay x hx) (Real.exp_pos _).le
      _ = C := by
          rw [mul_left_comm, ← Real.exp_add]; simp
  · intro x
    refine norm_exp_mul_lap_le hφ _ ?_
    intro t _ _
    simp

/-- **Lemma 4.** Decay `|F(x)| ≤ C e^{-λx}` along `x ≥ 0` forces `φ = 0` a.e. on `(0, λ)`. -/
theorem vanishing_of_decay {κ l : ℝ} {φ : ℝ → ℂ} (hl0 : 0 ≤ l) (hlκ : l ≤ κ)
    (hφ : IntegrableOn φ (Ioo 0 κ)) (C : ℝ)
    (hdecay : ∀ x : ℝ, 0 ≤ x → ‖lap κ φ x‖ ≤ C * Real.exp (-(l * x))) :
    ∀ᵐ t, t ∈ Ioo 0 l → φ t = 0 := by
  set L := ∫ t in Ioo 0 κ, ‖φ t‖ with hL
  have hL0 : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  set φ1 : ℝ → ℂ := (Ioo 0 l).indicator φ with hφ1def
  set φ2 : ℝ → ℂ := (Ici l).indicator φ with hφ2def
  have hφ1 : IntegrableOn φ1 (Ioo 0 κ) := hφ.indicator measurableSet_Ioo
  have hφ2 : IntegrableOn φ2 (Ioo 0 κ) := hφ.indicator measurableSet_Ici
  have hsplit : ∀ s, lap κ φ s = lap κ φ1 s + lap κ φ2 s := by
    intro s
    rw [← lap_add hφ1 hφ2]
    unfold lap
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    congr 1
    rcases lt_or_ge t l with h | h
    · simp [φ1, φ2, ht.1, h, not_le.2 h]
    · simp [φ1, φ2, h, not_lt.2 h]
  set G : ℂ → ℂ := fun s => cexp (l * s) * lap κ φ1 s with hG
  have hGd : Differentiable ℂ G :=
    (by fun_prop : Differentiable ℂ fun s => cexp (l * s)).mul (differentiable_lap hφ1)
  have hn1 : ∫ t in Ioo 0 κ, ‖φ1 t‖ ≤ L := integral_norm_indicator_le hφ _
  have hn2 : ∫ t in Ioo 0 κ, ‖φ2 t‖ ≤ L := integral_norm_indicator_le hφ _
  have hGb : ∀ s, ‖G s‖ ≤ 2 * L := by
    intro s
    rcases le_total 0 s.re with h | h
    · have hR : ‖cexp (l * s) * lap κ φ2 s‖ ≤ L := by
        refine (norm_exp_mul_lap_le hφ2 s ?_).trans hn2
        intro t _ ht
        have : l ≤ t := by
          by_contra hc
          exact ht (by simp [φ2, not_le.2 (not_le.1 hc)])
        exact mul_nonpos_of_nonneg_of_nonpos h (by linarith)
      have hH := norm_H_le hl0 hφ C hdecay s h
      have : G s = cexp (l * s) * lap κ φ s - cexp (l * s) * lap κ φ2 s := by
        simp only [hG, hsplit]; ring
      rw [this]
      calc _ ≤ ‖cexp (l * s) * lap κ φ s‖ + ‖cexp (l * s) * lap κ φ2 s‖ := norm_sub_le _ _
        _ ≤ 2 * L := by linarith
    · refine (norm_exp_mul_lap_le hφ1 s ?_).trans (hn1.trans (by linarith))
      intro t _ ht
      have : t < l := by
        by_contra hc
        exact ht (by simp [φ1, not_lt.2 (not_lt.1 hc)])
      exact mul_nonpos_of_nonpos_of_nonneg h (by linarith)
  have hbdd : Bornology.IsBounded (range G) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨2 * L, by rintro _ ⟨s, rfl⟩; exact hGb s⟩
  have hconst : ∀ s, G s = G 0 := fun s => hGd.apply_eq_apply_of_bounded hbdd s 0
  have hG0 : G 0 = 0 := by
    have hlim : Tendsto (fun n : ℕ => G (-(n:ℂ))) atTop (𝓝 0) := by
      have e : ∀ n : ℕ, G (-(n:ℂ)) = ∫ t in Ioo 0 κ, cexp (-(n:ℂ) * (l - t)) * φ1 t :=
        fun n => exp_mul_lap_eq l κ φ1 _
      simp_rw [e]
      rw [show (0:ℂ) = ∫ t in Ioo 0 κ, (0:ℂ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun t => ‖φ1 t‖) ?_ hφ1.norm ?_ ?_
      · intro n
        exact ((by fun_prop : Continuous fun t : ℝ => cexp (-(n:ℂ) * ((l:ℂ) - t))).aestronglyMeasurable).mul hφ1.1
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_mul]
        by_cases h0 : φ1 t = 0
        · simp [h0]
        · have htl : t < l := by
            by_contra hc
            exact h0 (by simp [φ1, not_lt.2 (not_lt.1 hc)])
          have : ‖cexp (-(n:ℂ) * (l - t))‖ ≤ 1 := by
            rw [Complex.norm_exp, Real.exp_le_one_iff]
            have : (-(n:ℂ) * (l - t)).re = -(n * (l - t)) := by simp
            rw [this]
            have : (0:ℝ) ≤ n * (l - t) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
            linarith
          exact mul_le_of_le_one_left (norm_nonneg _) this
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases h0 : φ1 t = 0
        · simp [h0]
        · have htl : t < l := by
            by_contra hc
            exact h0 (by simp [φ1, not_lt.2 (not_lt.1 hc)])
          have h1 : Tendsto (fun n : ℕ => cexp (-(n:ℂ) * ((l:ℂ) - t))) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have e : ∀ n : ℕ, ‖cexp (-(n:ℂ) * ((l:ℂ) - t))‖ = Real.exp (-(n * (l - t))) := by
              intro n; rw [Complex.norm_exp]; simp
            simp_rw [e]
            exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
              (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 htl)))
          simpa using h1.mul_const (φ1 t)
    have : (fun n : ℕ => G (-(n:ℂ))) = fun _ => G 0 := funext fun n => hconst _
    rw [this] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  -- Fourier transform of `φ1` vanishes
  have hφ1int : Integrable φ1 := by
    rw [hφ1def, integrable_indicator_iff measurableSet_Ioo]
    exact hφ.mono_set (Ioo_subset_Ioo_right hlκ)
  have hFt : ∀ w : ℝ, 𝓕 φ1 w = 0 := by
    intro w
    have h1 : lap κ φ1 ((2 * Real.pi * w : ℝ) * I) = 0 := by
      have := hconst ((2 * Real.pi * w : ℝ) * I)
      rw [hG0] at this
      simpa [hG, Complex.exp_ne_zero] using this
    rw [Real.fourier_real_eq_integral_exp_smul, ← h1]
    unfold lap
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [smul_eq_mul]
      congr 2
      push_cast; ring
    · intro t ht
      have : t ∉ Ioo 0 l := fun h => ht (Ioo_subset_Ioo_right hlκ h)
      simp [φ1, this]
  have hz := ae_eq_zero_of_fourier_eq_zero hφ1int hFt
  filter_upwards [hz] with t ht htl
  simpa [φ1, htl] using ht

end TuriMath.TitchmarshConvolution.Lemmas
