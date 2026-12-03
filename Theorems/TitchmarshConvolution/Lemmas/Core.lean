import Theorems.TitchmarshConvolution.Lemmas.Product
import Theorems.TitchmarshConvolution.Lemmas.FourierUniq
import Theorems.TitchmarshConvolution.Lemmas.ExpType

/-!
# Lemma 3c-5 (Euler): the Titchmarsh core `λ + μ ≥ κ` from the half-plane proposition

Ransford's route, in the unshifted form. For `a > 0` put `F_a(z) = e^{a z} · lap κ φ z`
(this is the Laplace transform of `φ` shifted by `a`).

* `vanishing_of_bounded` (Ransford, Lemma 2.1): if `F_a` is bounded on `Re z > 0` and `a < κ`, then
  `φ = 0` a.e. on `(0, a)`. Proof: `E_a = e^{az} · lap a φ` is entire, bounded on `Re z ≤ 0`
  directly, and on `Re z > 0` as `F_a` minus a bounded tail; Liouville makes it constant, it tends
  to `0` along `-n`, so `E_a ≡ 0`, and Fourier uniqueness gives `φ = 0` on `(0,a)`.
* `core`: if `φ = 0` on `(0,l)`, `ψ = 0` on `(0,m)` and `l + m < κ`, then for small `δ > 0` one of
  `φ`, `ψ` vanishes further, by `not_bounded_mul` (Lemma 3c-4) and the product estimate.
* `exists_core`: the conclusion of statement A, with `l`, `m` the suprema.
-/

open MeasureTheory Complex Set Filter Topology
open scoped FourierTransform

namespace TuriMath.TitchmarshConvolution.Lemmas

theorem norm_exp_mul_exp_le {a t : ℝ} {z : ℂ} (h : z.re * (a - t) ≤ 0) :
    ‖cexp (a * z) * cexp (-(z * t))‖ ≤ 1 := by
  rw [← Complex.exp_add, Complex.norm_exp, Real.exp_le_one_iff]
  have : ((a : ℂ) * z + -(z * t)).re = z.re * (a - t) := by simp; ring
  rw [this]; exact h

theorem norm_setIntegral_exp_le {κ a : ℝ} {φ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioo 0 κ))
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Ioo 0 κ) {z : ℂ}
    (hz : ∀ t ∈ s, z.re * (a - t) ≤ 0) :
    ‖∫ t in s, cexp (a * z) * (cexp (-(z * t)) * φ t)‖ ≤ ∫ t in Ioo 0 κ, ‖φ t‖ := by
  have hφs : IntegrableOn φ s := hφ.mono_set hsub
  refine (norm_integral_le_of_norm_le hφs.norm ?_).trans ?_
  · filter_upwards [ae_restrict_mem hs] with t ht
    rw [← mul_assoc, norm_mul]
    calc _ ≤ 1 * ‖φ t‖ := mul_le_mul_of_nonneg_right (norm_exp_mul_exp_le (hz t ht)) (norm_nonneg _)
      _ = _ := one_mul _
  · exact setIntegral_mono_set hφ.norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall hsub)

/-- **Ransford, Lemma 2.1** (unshifted). -/
theorem vanishing_of_bounded {κ a : ℝ} {φ : ℝ → ℂ} (ha : 0 < a) (haκ : a < κ)
    (hφ : IntegrableOn φ (Ioo 0 κ)) {M : ℝ}
    (hM : ∀ z : ℂ, 0 < z.re → ‖cexp (a * z) * lap κ φ z‖ ≤ M) :
    ∀ᵐ t, t ∈ Ioo 0 a → φ t = 0 := by
  have hsub : Ioo 0 a ⊆ Ioo 0 κ := Ioo_subset_Ioo_right haκ.le
  have hsub2 : Ico a κ ⊆ Ioo 0 κ := fun t ht => ⟨ha.trans_le ht.1, ht.2⟩
  have hφa : IntegrableOn φ (Ioo 0 a) := hφ.mono_set hsub
  set N := ∫ t in Ioo 0 κ, ‖φ t‖ with hN
  set E : ℂ → ℂ := fun z => cexp (a * z) * lap a φ z with hE
  have hEd : Differentiable ℂ E :=
    (by fun_prop : Differentiable ℂ fun z : ℂ => cexp (a * z)).mul (differentiable_lap hφa)
  have hEint : ∀ z, E z = ∫ t in Ioo 0 a, cexp (a * z) * (cexp (-(z * t)) * φ t) := fun z => by
    simp only [hE, lap]; rw [integral_const_mul]
  have split : ∀ z, cexp (a * z) * lap κ φ z
      = E z + ∫ t in Ico a κ, cexp (a * z) * (cexp (-(z * t)) * φ t) := fun z => by
    have hu := setIntegral_union (μ := volume) (s := Ioo 0 a) (t := Ico a κ)
      (f := fun t : ℝ => cexp (a * z) * (cexp (-(z * t)) * φ t))
      (Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_lt.2 h2.1)) measurableSet_Ico
      (((integrableOn_exp_mul hφ z).mono_set hsub).const_mul _)
      (((integrableOn_exp_mul hφ z).mono_set hsub2).const_mul _)
    rw [Ioo_union_Ico_eq_Ioo ha haκ.le, integral_const_mul] at hu
    rw [hEint, ← hu]
    rfl
  have hbd : ∀ z, ‖E z‖ ≤ N + |M| := fun z => by
    by_cases hz : z.re ≤ 0
    · rw [hEint]
      refine (norm_setIntegral_exp_le hφ measurableSet_Ioo hsub fun t ht => ?_).trans
        (by linarith [abs_nonneg M])
      nlinarith [ht.1, ht.2]
    · push Not at hz
      have h1 := hM z hz
      have h2 := norm_setIntegral_exp_le (a := a) hφ measurableSet_Ico hsub2 (z := z)
        fun t ht => by nlinarith [ht.1]
      have : E z = cexp (a * z) * lap κ φ z - ∫ t in Ico a κ, cexp (a * z) * (cexp (-(z * t)) * φ t) := by
        rw [split]; ring
      rw [this]
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ M + N := add_le_add h1 h2
        _ ≤ _ := by linarith [le_abs_self M]
  have hconst : ∀ z w, E z = E w := fun z w =>
    hEd.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2
      ⟨N + |M|, by rintro _ ⟨x, rfl⟩; exact hbd x⟩) z w
  -- limit along `-n`
  have hlim : Tendsto (fun n : ℕ => E (-(n : ℂ))) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 a))
      (F := fun (n : ℕ) (t : ℝ) => cexp (a * (-(n : ℂ))) * (cexp (-(-(n : ℂ) * t)) * φ t))
      (f := fun _ => 0) (fun t => ‖φ t‖) ?_ hφa.norm ?_ ?_
    · simp only [integral_zero] at this
      refine this.congr fun n => ?_
      rw [hEint]
    · intro n
      exact (((by fun_prop : Continuous fun t : ℝ => cexp (a * (-(n : ℂ))) * cexp (-(-(n : ℂ) * t))
        ).aestronglyMeasurable).mul hφa.1).congr (Eventually.of_forall fun t => by simp [mul_assoc])
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [← mul_assoc, norm_mul]
      calc _ ≤ 1 * ‖φ t‖ := mul_le_mul_of_nonneg_right
            (norm_exp_mul_exp_le (by simp; nlinarith [ht.1, ht.2, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]))
            (norm_nonneg _)
        _ = _ := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hc : ‖cexp (-((a - t : ℝ) : ℂ))‖ < 1 := by
        rw [Complex.norm_exp]; simp only [neg_re, ofReal_re]
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith [ht.2])
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).mul_const (φ t)
      simp only [zero_mul] at this
      refine this.congr fun n => ?_
      rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
  have hzero : ∀ z, E z = 0 := fun z => by
    have : (fun n : ℕ => E (-(n : ℂ))) = fun _ => E z := funext fun n => hconst _ _
    rw [this] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  -- Fourier uniqueness
  have hρ : Integrable ((Ioo 0 a).indicator φ) := (integrable_indicator_iff measurableSet_Ioo).2 hφa
  have hz2 : ∀ w : ℝ, ∫ t in Ioo 0 a, cexp (-(((2 * Real.pi * w : ℝ) * I : ℂ) * t)) * φ t = 0 := fun w => by
    have h0 := hzero ((2 * Real.pi * w : ℝ) * I)
    rw [hEint, integral_const_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Complex.exp_ne_zero _)
  have := ae_eq_zero_of_fourier_eq_zero hρ (fun w => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have e : ∀ v : ℝ, cexp (↑(-2 * Real.pi * v * w) * I) • (Ioo 0 a).indicator φ v
        = (Ioo 0 a).indicator (fun v => cexp (-(((2 * Real.pi * w : ℝ) * I : ℂ) * v)) * φ v) v := by
      intro v
      by_cases hv : v ∈ Ioo 0 a
      · simp only [indicator_of_mem hv, smul_eq_mul]
        congr 2; push_cast; ring
      · simp [indicator_of_notMem hv]
    simp_rw [e]
    rw [integral_indicator measurableSet_Ioo]
    exact hz2 w)
  filter_upwards [this] with t ht htm
  simpa [indicator_of_mem htm] using ht

theorem norm_exp_mul_exp_eq (a t : ℝ) (z : ℂ) :
    ‖cexp (a * z) * cexp (-(z * t))‖ = Real.exp (z.re * (a - t)) := by
  rw [← Complex.exp_add, Complex.norm_exp]
  congr 1; simp; ring

/-- Growth bound for the shifted transform when `φ = 0` on `(0,l)`. -/
theorem norm_shift_lap_le {κ l δ : ℝ} {φ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioo 0 κ))
    (_hδ : 0 ≤ δ) (hφl : ∀ᵐ t, t ∈ Ioo 0 l → φ t = 0) {z : ℂ} (hz : 0 < z.re) :
    ‖cexp (((l + δ : ℝ) : ℂ) * z) * lap κ φ z‖
      ≤ (∫ t in Ioo 0 κ, ‖φ t‖) * Real.exp (δ * z.re) := by
  have e : cexp (((l + δ : ℝ) : ℂ) * z) * lap κ φ z
      = ∫ t in Ioo 0 κ, cexp (((l + δ : ℝ) : ℂ) * z) * (cexp (-(z * t)) * φ t) := by
    simp only [lap]; rw [integral_const_mul]
  rw [e]
  have hb : ∀ᵐ t : ℝ ∂(volume.restrict (Ioo 0 κ)),
      ‖cexp (((l + δ : ℝ) : ℂ) * z) * (cexp (-(z * t)) * φ t)‖ ≤ Real.exp (δ * z.re) * ‖φ t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hφl] with t htm h0
    by_cases ht : t < l
    · simp [h0 ⟨htm.1, ht⟩]
    · push Not at ht
      rw [← mul_assoc, norm_mul, norm_exp_mul_exp_eq]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.exp_le_exp]; nlinarith
  refine (norm_integral_le_of_norm_le (hφ.norm.const_mul _) hb).trans (le_of_eq ?_)
  rw [integral_const_mul]; ring

/-- The core step: if `φ = 0` on `(0,l)`, `ψ = 0` on `(0,m)` and `l + m + 2δ ≤ κ`, one of them
vanishes on a longer interval. -/
theorem vanishing_ext {κ l m δ : ℝ} {φ ψ : ℝ → ℂ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hδ : 0 < δ)
    (hlm : l + m + 2 * δ ≤ κ) (hφ : IntegrableOn φ (Ioo 0 κ)) (hψ : IntegrableOn ψ (Ioo 0 κ))
    (h : ∀ᵐ x, x ∈ Ioo 0 κ → ∫ t in (0)..x, φ t * ψ (x - t) = 0)
    (hφl : ∀ᵐ t, t ∈ Ioo 0 l → φ t = 0) (hψm : ∀ᵐ t, t ∈ Ioo 0 m → ψ t = 0) :
    (∀ᵐ t, t ∈ Ioo 0 (l + δ) → φ t = 0) ∨ (∀ᵐ t, t ∈ Ioo 0 (m + δ) → ψ t = 0) := by
  by_contra hcon
  obtain ⟨hA, hB⟩ := not_or.1 hcon
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => cexp (((l + δ : ℝ) : ℂ) * z) * lap κ φ z := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun z => cexp (((m + δ : ℝ) : ℂ) * z) * lap κ ψ z := ⟨_, rfl⟩
  have hFu : ¬∃ M : ℝ, ∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M := by
    rintro ⟨M, hM⟩
    apply hA
    have h1 : 0 < l + δ := by linarith
    have h2 : l + δ < κ := by linarith
    have h3 : ∀ z : ℂ, 0 < z.re → ‖cexp (((l + δ : ℝ) : ℂ) * z) * lap κ φ z‖ ≤ M := by
      intro z hz; have := hM z hz; rw [hF] at this; exact this
    have h4 := @vanishing_of_bounded κ (l + δ) φ h1 h2 hφ M h3
    exact h4
  have hGu : ¬∃ M : ℝ, ∀ z : ℂ, 0 < z.re → ‖G z‖ ≤ M := by
    rintro ⟨M, hM⟩
    apply hB
    have h1 : 0 < m + δ := by linarith
    have h2 : m + δ < κ := by linarith
    have h3 : ∀ z : ℂ, 0 < z.re → ‖cexp (((m + δ : ℝ) : ℂ) * z) * lap κ ψ z‖ ≤ M := by
      intro z hz; have := hM z hz; rw [hG] at this; exact this
    exact vanishing_of_bounded h1 h2 hψ h3
  have hFd : DifferentiableOn ℂ F {z | 0 < z.re} := by
    rw [hF]; exact ((by fun_prop : Differentiable ℂ fun z : ℂ => cexp (((l + δ : ℝ) : ℂ) * z)).mul
      (differentiable_lap hφ)).differentiableOn
  have hGd : DifferentiableOn ℂ G {z | 0 < z.re} := by
    rw [hG]; exact ((by fun_prop : Differentiable ℂ fun z : ℂ => cexp (((m + δ : ℝ) : ℂ) * z)).mul
      (differentiable_lap hψ)).differentiableOn
  refine not_bounded_mul hFd hGd (A := ∫ t in Ioo 0 κ, ‖φ t‖) (B := ∫ t in Ioo 0 κ, ‖ψ t‖)
    (a := δ) (b := δ) (fun z hz => by rw [hF]; exact norm_shift_lap_le hφ hδ.le hφl hz)
    (fun z hz => by rw [hG]; exact norm_shift_lap_le hψ hδ.le hψm hz) hδ.le hδ.le hFu hGu ?_
  refine ⟨(∫ t in Ioo 0 κ, ‖φ t‖) * ∫ t in Ioo 0 κ, ‖ψ t‖, fun z hz => ?_⟩
  have e : F z * G z = cexp (((l + δ : ℝ) : ℂ) * z + ((m + δ : ℝ) : ℂ) * z) * (lap κ φ z * lap κ ψ z) := by
    rw [hF, hG]; simp only [Complex.exp_add]; ring
  rw [e, norm_mul, Complex.norm_exp]
  have h1 := norm_lap_mul_lap_le hφ hψ h hz.le
  have h2 : Real.exp (((l + δ : ℝ) : ℂ) * z + ((m + δ : ℝ) : ℂ) * z).re ≤ Real.exp (κ * z.re) := by
    rw [Real.exp_le_exp]; simp; nlinarith
  calc _ ≤ Real.exp (κ * z.re) * (Real.exp (-(κ * z.re)) *
        ((∫ t in Ioo 0 κ, ‖φ t‖) * ∫ t in Ioo 0 κ, ‖ψ t‖)) :=
        mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; simp

/-- The set of `l ≤ κ` such that `φ = 0` a.e. on `(0,l)`. -/
def vanSet (κ : ℝ) (φ : ℝ → ℂ) : Set ℝ := {l | l ≤ κ ∧ ∀ᵐ t, t ∈ Ioo 0 l → φ t = 0}

theorem zero_mem_vanSet (κ : ℝ) (hκ : 0 ≤ κ) (φ : ℝ → ℂ) : (0 : ℝ) ∈ vanSet κ φ :=
  ⟨hκ, Eventually.of_forall fun _ ht => absurd ht.2 (not_lt.2 ht.1.le)⟩

theorem vanSet_bddAbove (κ : ℝ) (φ : ℝ → ℂ) : BddAbove (vanSet κ φ) := ⟨κ, fun _ h => h.1⟩

/-- The supremum of `vanSet` is again in `vanSet`, as a statement about a.e. vanishing. -/
theorem ae_zero_sSup {κ : ℝ} (hκ : 0 ≤ κ) (φ : ℝ → ℂ) :
    ∀ᵐ t, t ∈ Ioo 0 (sSup (vanSet κ φ)) → φ t = 0 := by
  have hne : (vanSet κ φ).Nonempty := ⟨0, zero_mem_vanSet κ hκ φ⟩
  have hch : ∀ n : ℕ, ∃ l ∈ vanSet κ φ, sSup (vanSet κ φ) - 1 / ((n : ℝ) + 1) < l := fun n =>
    exists_lt_of_lt_csSup hne (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                                  linarith)
  choose l hl hlt using hch
  have : ∀ᵐ t, ∀ n : ℕ, t ∈ Ioo 0 (l n) → φ t = 0 := ae_all_iff.2 fun n => (hl n).2
  filter_upwards [this] with t ht htm
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 htm.2)
  exact ht n ⟨htm.1, by linarith [hlt n]⟩

/-- **Titchmarsh core**: the conclusion of statement A. -/
theorem exists_core {κ : ℝ} {φ ψ : ℝ → ℂ} (hκ : 0 < κ)
    (hφ : IntegrableOn φ (Ioo 0 κ)) (hψ : IntegrableOn ψ (Ioo 0 κ))
    (h : ∀ᵐ x, x ∈ Ioo 0 κ → ∫ t in (0)..x, φ t * ψ (x - t) = 0) :
    ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ κ ≤ l + m ∧
      (∀ᵐ t, t ∈ Ioo 0 l → φ t = 0) ∧ (∀ᵐ t, t ∈ Ioo 0 m → ψ t = 0) := by
  have hne1 : (vanSet κ φ).Nonempty := ⟨0, zero_mem_vanSet κ hκ.le φ⟩
  have hne2 : (vanSet κ ψ).Nonempty := ⟨0, zero_mem_vanSet κ hκ.le ψ⟩
  set l := sSup (vanSet κ φ) with hl
  set m := sSup (vanSet κ ψ) with hm
  have hl0 : 0 ≤ l := le_csSup (vanSet_bddAbove κ φ) (zero_mem_vanSet κ hκ.le φ)
  have hm0 : 0 ≤ m := le_csSup (vanSet_bddAbove κ ψ) (zero_mem_vanSet κ hκ.le ψ)
  have hlκ : l ≤ κ := csSup_le hne1 fun _ h => h.1
  have hmκ : m ≤ κ := csSup_le hne2 fun _ h => h.1
  refine ⟨l, m, hl0, hm0, ?_, ae_zero_sSup hκ.le φ, ae_zero_sSup hκ.le ψ⟩
  by_contra hlt
  push Not at hlt
  have hδ : 0 < (κ - (l + m)) / 4 := by linarith
  rcases vanishing_ext (δ := (κ - (l + m)) / 4) hl0 hm0 hδ (by linarith) hφ hψ h
      (ae_zero_sSup hκ.le φ) (ae_zero_sSup hκ.le ψ) with hA | hB
  · have := le_csSup (vanSet_bddAbove κ φ) (show l + (κ - (l + m)) / 4 ∈ vanSet κ φ from
      ⟨by linarith, hA⟩)
    linarith
  · have := le_csSup (vanSet_bddAbove κ ψ) (show m + (κ - (l + m)) / 4 ∈ vanSet κ ψ from
      ⟨by linarith, hB⟩)
    linarith

end TuriMath.TitchmarshConvolution.Lemmas
