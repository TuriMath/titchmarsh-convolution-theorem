import Mathlib
import Theorems.TitchmarshConvolution.Lemmas.PoissonJensen

/-!
# Lemma 3c-1 (Euler): least harmonic majorant of `log ‖H‖`

For `H` holomorphic on the open unit disc, not identically zero, put `u = log ‖H‖` and
`pAvg H ρ z = P_ρ[u](z)`.  Main results (for `ρ < 1`):

* `log_norm_le_pAvg`        `u z ≤ P_ρ[u](z)` when `H z ≠ 0`, `‖z‖ < ρ`  (Poisson–Jensen);
* `pAvg_mono`               `ρ ↦ P_ρ[u](z)` is monotone;
* `pAvg_le_of_harmonic`     `P_ρ[u] ≤ w` for every harmonic `w` with `‖H‖ ≤ exp w`;
* `lhm`                     the limit `u*(z) = lim_{ρ→1} P_ρ[u](z)`, with `tendsto_lhm`,
  `harmonicOnNhd_lhm`, `log_norm_le_lhm`, `lhm_le_of_harmonic`, `lhm_mul`.
-/

open MeasureTheory Complex Set Filter Topology Metric InnerProductSpace Real
open scoped Interval

namespace TuriMath.TitchmarshConvolution.Lemmas

/-- `P_ρ[log ‖H‖](z)`: the Poisson average of `log ‖H‖` over the circle of radius `ρ`. -/
noncomputable def pAvg (H : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℝ :=
  circleAverage (fun ζ => (herglotzRieszKernel 0 z ζ).re * Real.log ‖H ζ‖) 0 ρ

lemma kernel_nonneg {ρ : ℝ} {z ζ : ℂ} (hζ : ‖ζ‖ = ρ) (hz : ‖z‖ < ρ) :
    0 ≤ (herglotzRieszKernel 0 z ζ).re := by
  have h1 : ζ ∈ sphere (0:ℂ) ρ := by simpa using hζ
  have h2 : z ∈ ball (0:ℂ) ρ := by simpa using hz
  have := le_re_herglotzRieszKernel (c := 0) h1 h2
  rw [herglotzRieszKernel_def]
  refine le_trans ?_ this
  simp only [sub_zero]
  have := norm_nonneg z
  apply div_nonneg <;> linarith

/-- The Poisson integral of a circle-integrable function is harmonic in the open disc. -/
lemma harmonicOnNhd_poisson {R : ℝ} {g : ℂ → ℝ} (hg : CircleIntegrable g 0 R) :
    HarmonicOnNhd (fun z => circleAverage (fun ζ => (herglotzRieszKernel 0 z ζ).re * g ζ) 0 R)
      (ball 0 R) := by
  intro z hz
  have hz' : ‖z‖ < R := by simpa using hz
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hz'
  have hana := analyticOnNhd_circleAverage_herglotzRieszKernel_smul
    (f := fun ζ => (g ζ : ℂ)) (R := R) (E := ℂ) ?_
  · have hnot : z ∈ (sphere (0:ℂ) |R|)ᶜ := by
      simp only [mem_compl_iff, mem_sphere_iff_norm, sub_zero, abs_of_pos hR]
      exact hz'.ne
    have hz2 := (hana z hnot).harmonicAt_re
    refine (harmonicAt_congr_nhds ?_).1 hz2
    have hopen : (sphere (0:ℂ) |R|)ᶜ ∈ 𝓝 z := isClosed_sphere.isOpen_compl.mem_nhds hnot
    filter_upwards [hopen] with w hw
    have := re_circleAverage_herglotzRieszKernel_smul (R := R) hg (w := w) (by simpa using hw)
    rw [this]
    rfl
  · simp only [CircleIntegrable, intervalIntegrable_iff] at hg ⊢
    exact Complex.ofRealCLM.integrable_comp hg

section H

variable {H : ℂ → ℂ}

/-- A non-trivial analytic function on the disc has a non-zero in every smaller disc. -/
lemma exists_nonzero_small (hH : AnalyticOnNhd ℂ H (ball 0 1))
    (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ z₀ ∈ ball (0:ℂ) ρ, H z₀ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw, hHw⟩ := hne
  have hev : H =ᶠ[𝓝 (0:ℂ)] 0 := by
    filter_upwards [ball_mem_nhds (0:ℂ) hρ] with x hx
    exact hcon x hx
  have := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
    (by simp) hev
  exact hHw (this hw)

lemma zeros_finite {ρ : ℝ} (hρ : 0 < ρ) (hcl : AnalyticOnNhd ℂ H (closedBall 0 ρ)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ closedBall (0:ℂ) ρ) (hHz₀ : H z₀ ≠ 0) :
    {ζ : ℂ | ζ ∈ closedBall (0:ℂ) ρ ∧ H ζ = 0}.Finite := by
  obtain ⟨S, m, g, hS, hg1, hg2, hHg⟩ := exists_zero_decomp hρ hcl z₀ hz₀ hHz₀
  refine S.finite_toSet.subset ?_
  rintro ζ ⟨hζ, h0⟩
  rw [hHg ζ hζ] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · obtain ⟨a, ha, h'⟩ := Finset.prod_eq_zero_iff.1 h
    have : ζ - a = 0 := pow_eq_zero_iff'.1 h' |>.1
    rw [sub_eq_zero] at this
    rw [this]; exact ha
  · exact absurd h (hg2 ζ hζ)

lemma circleIntegrable_kernel_log {ρ : ℝ} (hρ : 0 < ρ) (hcl : AnalyticOnNhd ℂ H (closedBall 0 ρ))
    {z : ℂ} (hz : ‖z‖ < ρ) :
    CircleIntegrable (fun ζ => (herglotzRieszKernel 0 z ζ).re * Real.log ‖H ζ‖) 0 ρ := by
  have hH' : AnalyticOnNhd ℂ H (sphere (0:ℂ) |ρ|) :=
    hcl.mono (by rw [abs_of_pos hρ]; exact sphere_subset_closedBall)
  exact hH'.meromorphicOn.circleIntegrable_log_norm.fun_continuousOn_mul (kernel_continuousOn hz)

/-- Poisson–Jensen inequality. -/
theorem log_norm_le_pAvg {ρ : ℝ} (hρ1 : ρ < 1) (hH : AnalyticOnNhd ℂ H (ball 0 1))
    {z : ℂ} (hz : ‖z‖ < ρ) (hHz : H z ≠ 0) : Real.log ‖H z‖ ≤ pAvg H ρ z := by
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hz
  have hcl : AnalyticOnNhd ℂ H (closedBall 0 ρ) := hH.mono (closedBall_subset_ball hρ1)
  obtain ⟨F, hFh, hFeq, hFle⟩ := poissonJensen_exists hρ hcl z (by simp; linarith) hHz
  have hzb : z ∈ ball (0:ℂ) ρ := by simpa using hz
  unfold pAvg
  rw [hFeq z hzb]
  exact hFle z hzb hHz

/-- Monotonicity of `ρ ↦ P_ρ[log ‖H‖](z)`. -/
theorem pAvg_mono (hH : AnalyticOnNhd ℂ H (ball 0 1)) (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0)
    {z : ℂ} {ρ ρ' : ℝ} (hz : ‖z‖ < ρ) (hρρ' : ρ ≤ ρ') (hρ' : ρ' < 1) :
    pAvg H ρ z ≤ pAvg H ρ' z := by
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hz
  have hρ'0 : 0 < ρ' := lt_of_lt_of_le hρ hρρ'
  rcases hρρ'.eq_or_lt with rfl | hlt
  · exact le_refl _
  have hcl' : AnalyticOnNhd ℂ H (closedBall 0 ρ') := hH.mono (closedBall_subset_ball hρ')
  have hcl : AnalyticOnNhd ℂ H (closedBall 0 ρ) :=
    hcl'.mono (closedBall_subset_closedBall hρρ')
  obtain ⟨z₀, hz₀, hHz₀⟩ := exists_nonzero_small hH hne hρ'0 hρ'.le
  obtain ⟨F, hFh, hFeq, hFle⟩ := poissonJensen_exists hρ'0 hcl' z₀ (ball_subset_closedBall hz₀) hHz₀
  have hzb' : z ∈ ball (0:ℂ) ρ' := by simp; linarith
  have hzb : z ∈ ball (0:ℂ) ρ := by simpa using hz
  have hP : pAvg H ρ' z = F z := hFeq z hzb'
  have hFcl : HarmonicOnNhd F (closedBall 0 ρ) := hFh.mono (closedBall_subset_ball hlt)
  have hPoi := hFcl.circleAverage_re_herglotzRieszKernel_smul (c := 0) (w := z) (R := ρ) hzb
  rw [hP, ← hPoi]
  have hz₀' : z₀ ∈ closedBall (0:ℂ) ρ' := ball_subset_closedBall hz₀
  have hfin := zeros_finite hρ'0 hcl' hz₀' hHz₀
  have hfin' : {ζ : ℂ | ζ ∈ closedBall (0:ℂ) ρ ∧ H ζ = 0}.Finite :=
    hfin.subset (fun ζ hζ => ⟨closedBall_subset_closedBall hρρ' hζ.1, hζ.2⟩)
  have hKF : ContinuousOn (fun ζ => (herglotzRieszKernel 0 z ζ).re * F ζ) (sphere (0:ℂ) |ρ|) := by
    apply (kernel_continuousOn hz).mul
    apply hFh.continuousOn.mono
    rw [abs_of_pos hρ]
    exact sphere_subset_closedBall.trans (closedBall_subset_ball hlt)
  apply circleAverage_mono_off_finite hρ.ne' _ hfin'
    (circleIntegrable_kernel_log hρ hcl hz) (hKF.circleIntegrable' )
  intro ζ hζ hζS
  have hζn : ‖ζ‖ = ρ := by simpa [abs_of_pos hρ] using hζ
  have hζb : ζ ∈ ball (0:ℂ) ρ' := by simp; linarith
  have hHζ : H ζ ≠ 0 := fun h => hζS ⟨by simp [hζn], h⟩
  exact mul_le_mul_of_nonneg_left (hFle ζ hζb hHζ) (kernel_nonneg hζn hz)

/-- `P_ρ[log ‖H‖] ≤ w` whenever `w` is harmonic on the disc with `‖H‖ ≤ exp w`. -/
theorem pAvg_le_of_harmonic (hH : AnalyticOnNhd ℂ H (ball 0 1))
    (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0) {w : ℂ → ℝ} (hw : HarmonicOnNhd w (ball 0 1))
    (hbd : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ Real.exp (w ζ))
    {z : ℂ} {ρ : ℝ} (hz : ‖z‖ < ρ) (hρ1 : ρ < 1) : pAvg H ρ z ≤ w z := by
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hz
  have hcl : AnalyticOnNhd ℂ H (closedBall 0 ρ) := hH.mono (closedBall_subset_ball hρ1)
  obtain ⟨z₀, hz₀, hHz₀⟩ := exists_nonzero_small hH hne hρ hρ1.le
  have hfin := zeros_finite hρ hcl (ball_subset_closedBall hz₀) hHz₀
  have hzb : z ∈ ball (0:ℂ) ρ := by simpa using hz
  have hwcl : HarmonicOnNhd w (closedBall 0 ρ) := hw.mono (closedBall_subset_ball hρ1)
  have hPoi := hwcl.circleAverage_re_herglotzRieszKernel_smul (c := 0) (w := z) (R := ρ) hzb
  have hKw : ContinuousOn (fun ζ => (herglotzRieszKernel 0 z ζ).re * w ζ) (sphere (0:ℂ) |ρ|) := by
    apply (kernel_continuousOn hz).mul
    apply hw.continuousOn.mono
    rw [abs_of_pos hρ]
    exact sphere_subset_closedBall.trans (closedBall_subset_ball hρ1)
  unfold pAvg
  rw [← hPoi]
  apply circleAverage_mono_off_finite hρ.ne' _ hfin
    (circleIntegrable_kernel_log hρ hcl hz) (hKw.circleIntegrable')
  intro ζ hζ hζS
  have hζn : ‖ζ‖ = ρ := by simpa [abs_of_pos hρ] using hζ
  have hζb : ζ ∈ ball (0:ℂ) 1 := by simp; linarith
  have hHζ : H ζ ≠ 0 := fun h => hζS ⟨by simp [hζn], h⟩
  apply mul_le_mul_of_nonneg_left _ (kernel_nonneg hζn hz)
  exact (Real.log_le_iff_le_exp (norm_pos_iff.2 hHζ)).2 (hbd ζ hζb)

/-- The least harmonic majorant `u*(z) = lim_{ρ→1} P_ρ[log ‖H‖](z)` (as a supremum). -/
noncomputable def lhm (H : ℂ → ℂ) (z : ℂ) : ℝ :=
  sSup ((fun ρ => pAvg H ρ z) '' Ioo ‖z‖ 1)

lemma tendsto_of_monotoneOn_bdd {f : ℝ → ℝ} {c : ℝ} (hc : c < 1) (hmono : MonotoneOn f (Ioo c 1))
    (hbdd : BddAbove (f '' Ioo c 1)) : Tendsto f (𝓝[<] 1) (𝓝 (sSup (f '' Ioo c 1))) := by
  have hne : (f '' Ioo c 1).Nonempty := ⟨f ((c + 1) / 2), ((c+1)/2), ⟨by linarith, by linarith⟩, rfl⟩
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨y, ⟨ρ₀, hρ₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne ha
    filter_upwards [Ioo_mem_nhdsLT hρ₀.2] with ρ hρ
    exact lt_of_lt_of_le hy (hmono hρ₀ ⟨hρ₀.1.trans hρ.1, hρ.2⟩ hρ.1.le)
  · filter_upwards [Ioo_mem_nhdsLT hc] with ρ hρ
    exact lt_of_le_of_lt (le_csSup hbdd ⟨ρ, hρ, rfl⟩) hb

variable {M : ℝ}

lemma M_pos (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0) (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) : 0 < M := by
  obtain ⟨w, hw, hHw⟩ := hne
  exact lt_of_lt_of_le (norm_pos_iff.2 hHw) (hM w hw)

lemma pAvg_le_log (hH : AnalyticOnNhd ℂ H (ball 0 1)) (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0)
    (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) {z : ℂ} {ρ : ℝ} (hz : ‖z‖ < ρ) (hρ1 : ρ < 1) :
    pAvg H ρ z ≤ Real.log M := by
  have hMp := M_pos hne hM
  exact pAvg_le_of_harmonic hH hne (w := fun _ => Real.log M) (harmonicOnNhd_const _)
    (fun ζ hζ => by rw [Real.exp_log hMp]; exact hM ζ hζ) hz hρ1

theorem tendsto_lhm (hH : AnalyticOnNhd ℂ H (ball 0 1)) (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0)
    (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun ρ => pAvg H ρ z) (𝓝[<] 1) (𝓝 (lhm H z)) := by
  apply tendsto_of_monotoneOn_bdd hz
  · intro a ha b hb hab
    exact pAvg_mono hH hne ha.1 hab hb.2
  · refine ⟨Real.log M, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    exact pAvg_le_log hH hne hM hρ.1 hρ.2

lemma pAvg_le_lhm (hH : AnalyticOnNhd ℂ H (ball 0 1)) (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0)
    (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) {z : ℂ} {ρ : ℝ} (hz : ‖z‖ < ρ) (hρ1 : ρ < 1) :
    pAvg H ρ z ≤ lhm H z := by
  have hb : BddAbove ((fun ρ => pAvg H ρ z) '' Ioo ‖z‖ 1) := by
    refine ⟨Real.log M, ?_⟩
    rintro _ ⟨ρ', hρ', rfl⟩
    exact pAvg_le_log hH hne hM hρ'.1 hρ'.2
  exact le_csSup hb ⟨ρ, ⟨hz, hρ1⟩, rfl⟩

theorem lhm_le_of_harmonic (hH : AnalyticOnNhd ℂ H (ball 0 1))
    (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0) {w : ℂ → ℝ} (hw : HarmonicOnNhd w (ball 0 1))
    (hbd : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ Real.exp (w ζ)) {z : ℂ} (hz : ‖z‖ < 1) :
    lhm H z ≤ w z := by
  refine csSup_le ⟨pAvg H ((‖z‖ + 1) / 2) z, (‖z‖ + 1) / 2, ⟨by linarith, by linarith⟩, rfl⟩ ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact pAvg_le_of_harmonic hH hne hw hbd hρ.1 hρ.2

theorem log_norm_le_lhm (hH : AnalyticOnNhd ℂ H (ball 0 1)) (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0)
    (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) {z : ℂ} (hz : ‖z‖ < 1) (hHz : H z ≠ 0) :
    Real.log ‖H z‖ ≤ lhm H z := by
  have h1 : ‖z‖ < (‖z‖ + 1) / 2 := by linarith
  exact (log_norm_le_pAvg (by linarith) hH h1 hHz).trans
    (pAvg_le_lhm hH hne hM h1 (by linarith))

theorem lhm_le_log (hH : AnalyticOnNhd ℂ H (ball 0 1)) (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0)
    (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) {z : ℂ} (hz : ‖z‖ < 1) : lhm H z ≤ Real.log M :=
  lhm_le_of_harmonic hH hne (w := fun _ => Real.log M) (harmonicOnNhd_const _)
    (fun ζ hζ => by rw [Real.exp_log (M_pos hne hM)]; exact hM ζ hζ) hz

lemma circleIntegrable_log {ρ : ℝ} (hρ : 0 < ρ) (hcl : AnalyticOnNhd ℂ H (closedBall 0 ρ)) :
    CircleIntegrable (fun ζ => Real.log ‖H ζ‖) 0 ρ := by
  have hH' : AnalyticOnNhd ℂ H (sphere (0:ℂ) |ρ|) :=
    hcl.mono (by rw [abs_of_pos hρ]; exact sphere_subset_closedBall)
  exact hH'.meromorphicOn.circleIntegrable_log_norm

lemma harmonicOnNhd_pAvg (hH : AnalyticOnNhd ℂ H (ball 0 1)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    HarmonicOnNhd (pAvg H ρ) (ball 0 ρ) :=
  harmonicOnNhd_poisson (circleIntegrable_log hρ (hH.mono (closedBall_subset_ball hρ1)))

/-- `P_ρ[u]` is reproduced by the Poisson integral on a smaller circle. -/
lemma pAvg_poisson (hH : AnalyticOnNhd ℂ H (ball 0 1)) {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hρ1 : ρ < 1) {y : ℂ} (hy : ‖y‖ < r) :
    pAvg H ρ y = circleAverage (fun ζ => (herglotzRieszKernel 0 y ζ).re * pAvg H ρ ζ) 0 r := by
  have hharm := harmonicOnNhd_pAvg hH (hr.trans hrρ) hρ1
  have hcl : HarmonicOnNhd (pAvg H ρ) (closedBall 0 r) := hharm.mono (closedBall_subset_ball hrρ)
  exact (hcl.circleAverage_re_herglotzRieszKernel_smul (c := 0) (w := y) (R := r)
    (by simpa using hy)).symm

lemma exists_bound (hH : AnalyticOnNhd ℂ H (ball 0 1)) (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0)
    (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) {r ρ₀ : ℝ} (hr : 0 < r) (hrρ : r < ρ₀) (hρ₀ : ρ₀ < 1) :
    ∃ C : ℝ, (∀ ζ : ℂ, ‖ζ‖ = r → ∀ ρ, ρ₀ ≤ ρ → ρ < 1 → |pAvg H ρ ζ| ≤ C) ∧
      (∀ ζ : ℂ, ‖ζ‖ = r → |lhm H ζ| ≤ C) := by
  have hcont : ContinuousOn (pAvg H ρ₀) (sphere (0:ℂ) r) :=
    (harmonicOnNhd_pAvg hH (hr.trans hrρ) hρ₀).continuousOn.mono (fun ζ hζ => by
      simp only [mem_sphere_iff_norm, sub_zero] at hζ
      simp [hζ, hrρ])
  obtain ⟨C₀, hC₀⟩ := (isCompact_sphere (0:ℂ) r).exists_bound_of_continuousOn hcont
  refine ⟨C₀ + |Real.log M|, fun ζ hζ ρ hρ hρ1 => ?_, fun ζ hζ => ?_⟩
  · have hz : ‖ζ‖ < ρ₀ := by linarith
    have h1 := pAvg_mono hH hne hz hρ hρ1
    have h2 := pAvg_le_log hH hne hM (lt_of_lt_of_le hz hρ) hρ1
    have h3 := hC₀ ζ (by simpa using hζ)
    rw [Real.norm_eq_abs] at h3
    rw [abs_le] at h3 ⊢
    have := le_abs_self (Real.log M)
    have := abs_nonneg (Real.log M)
    constructor <;> linarith [h3.1, h3.2]
  · have hz : ‖ζ‖ < ρ₀ := by linarith
    have h1 := pAvg_le_lhm hH hne hM hz hρ₀
    have h2 := lhm_le_log hH hne hM (show ‖ζ‖ < 1 by linarith)
    have h3 := hC₀ ζ (by simpa using hζ)
    rw [Real.norm_eq_abs] at h3
    rw [abs_le] at h3 ⊢
    have := le_abs_self (Real.log M)
    have := abs_nonneg (Real.log M)
    constructor <;> linarith [h3.1, h3.2]

lemma continuous_pAvg_circleMap (hH : AnalyticOnNhd ℂ H (ball 0 1)) {r ρ : ℝ} (hr : 0 < r)
    (hrρ : r < ρ) (hρ1 : ρ < 1) : Continuous (fun θ : ℝ => pAvg H ρ (circleMap 0 r θ)) := by
  have hc := (harmonicOnNhd_pAvg hH (hr.trans hrρ) hρ1).continuousOn
  refine hc.comp_continuous (continuous_circleMap 0 r) (fun θ => ?_)
  simp [abs_of_pos hr, hrρ]

lemma tendsto_rhos {ρ₀ : ℝ} (hρ₀ : ρ₀ < 1) :
    Tendsto (fun n : ℕ => 1 - (1 - ρ₀) / ((n : ℝ) + 1)) atTop (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have : Tendsto (fun n : ℕ => (1 - ρ₀) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub this
  · refine Eventually.of_forall fun n => ?_
    have : 0 < (1 - ρ₀) / ((n : ℝ) + 1) := by
      apply div_pos <;> [linarith; positivity]
    simp only [mem_Iio]
    linarith

lemma circleIntegrable_lhm (hH : AnalyticOnNhd ℂ H (ball 0 1)) (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0)
    (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    CircleIntegrable (lhm H) 0 r := by
  set ρ₀ := (r + 1) / 2 with hρ₀def
  have hrρ : r < ρ₀ := by rw [hρ₀def]; linarith
  have hρ₀1 : ρ₀ < 1 := by rw [hρ₀def]; linarith
  obtain ⟨C, hC1, hC2⟩ := exists_bound hH hne hM hr hrρ hρ₀1
  set ρs : ℕ → ℝ := fun n => 1 - (1 - ρ₀) / ((n : ℝ) + 1) with hρs
  have hlim := tendsto_rhos hρ₀1
  have hρs_ge : ∀ n, r < ρs n := by
    intro n
    have : (1 - ρ₀) / ((n : ℝ) + 1) ≤ 1 - ρ₀ := by
      apply div_le_self (by linarith) (by simp)
    simp only [hρs]; linarith
  have hmeas : AEStronglyMeasurable (fun θ : ℝ => lhm H (circleMap 0 r θ))
      (volume.restrict (Ι 0 (2 * π))) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun n θ => pAvg H (ρs n) (circleMap 0 r θ))
    · intro n
      have hn1 : ρs n < 1 := by
        have : 0 < (1 - ρ₀) / ((n : ℝ) + 1) := by
          apply div_pos <;> [linarith; positivity]
        simp only [hρs]; linarith
      exact (continuous_pAvg_circleMap hH hr (hρs_ge n) hn1).aestronglyMeasurable
    · refine Eventually.of_forall fun θ => ?_
      have hn : ‖circleMap 0 r θ‖ < 1 := by simp [abs_of_pos hr, hr1]
      exact (tendsto_lhm hH hne hM hn).comp hlim
  refine IntervalIntegrable.mono_fun' (g := fun _ => C) intervalIntegrable_const hmeas ?_
  refine Eventually.of_forall fun θ => ?_
  have := hC2 (circleMap 0 r θ) (by simp [abs_of_pos hr])
  simpa [Real.norm_eq_abs] using this

/-- `u*` is the Poisson integral of itself on every circle of radius `r < 1`. -/
theorem lhm_eq_poisson (hH : AnalyticOnNhd ℂ H (ball 0 1)) (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0)
    (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {y : ℂ}
    (hy : ‖y‖ < r) :
    lhm H y = circleAverage (fun ζ => (herglotzRieszKernel 0 y ζ).re * lhm H ζ) 0 r := by
  set ρ₀ := (r + 1) / 2 with hρ₀def
  have hrρ : r < ρ₀ := by rw [hρ₀def]; linarith
  have hρ₀1 : ρ₀ < 1 := by rw [hρ₀def]; linarith
  obtain ⟨C, hC1, hC2⟩ := exists_bound hH hne hM hr hrρ hρ₀1
  have hK := kernel_continuousOn hy (ρ := r)
  obtain ⟨B, hB⟩ := (isCompact_sphere (0:ℂ) |r|).exists_bound_of_continuousOn hK
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ sphere (0:ℂ) |r| := fun θ => circleMap_mem_sphere' 0 r θ
  have hnorm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ => by simp [abs_of_pos hr]
  have hKc : Continuous (fun θ : ℝ => (herglotzRieszKernel 0 y (circleMap 0 r θ)).re) :=
    hK.comp_continuous (continuous_circleMap 0 r) hmem
  have hDCT := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := 2 * π) (l := 𝓝[<] (1:ℝ))
    (F := fun ρ θ => (herglotzRieszKernel 0 y (circleMap 0 r θ)).re * pAvg H ρ (circleMap 0 r θ))
    (f := fun θ => (herglotzRieszKernel 0 y (circleMap 0 r θ)).re * lhm H (circleMap 0 r θ))
    (fun _ => B * C) ?meas ?bd intervalIntegrable_const ?lim
  case meas =>
    filter_upwards [Ioo_mem_nhdsLT hr1] with ρ hρ
    exact (hKc.mul (continuous_pAvg_circleMap hH hr hρ.1 hρ.2)).aestronglyMeasurable
  case bd =>
    filter_upwards [Ioo_mem_nhdsLT hρ₀1] with ρ hρ
    refine Eventually.of_forall fun θ _ => ?_
    have h1 := hB _ (hmem θ)
    have h2 := hC1 _ (hnorm θ) ρ hρ.1.le hρ.2
    rw [norm_mul]
    exact mul_le_mul h1 (by simpa [Real.norm_eq_abs] using h2) (norm_nonneg _)
      (le_trans (norm_nonneg _) h1)
  case lim =>
    refine Eventually.of_forall fun θ _ => ?_
    have hn : ‖circleMap 0 r θ‖ < 1 := by rw [hnorm]; exact hr1
    exact (tendsto_lhm hH hne hM hn).const_mul _
  have h2 : Tendsto (fun ρ => circleAverage
      (fun ζ => (herglotzRieszKernel 0 y ζ).re * pAvg H ρ ζ) 0 r) (𝓝[<] 1)
      (𝓝 (circleAverage (fun ζ => (herglotzRieszKernel 0 y ζ).re * lhm H ζ) 0 r)) := by
    simp only [circleAverage_def]
    exact hDCT.const_smul _
  have h1 := tendsto_lhm hH hne hM (show ‖y‖ < 1 by linarith)
  have h3 : ∀ᶠ ρ in 𝓝[<] (1:ℝ), pAvg H ρ y = circleAverage
      (fun ζ => (herglotzRieszKernel 0 y ζ).re * pAvg H ρ ζ) 0 r := by
    filter_upwards [Ioo_mem_nhdsLT hr1] with ρ hρ
    exact pAvg_poisson hH hr hρ.1 hρ.2 hy
  exact tendsto_nhds_unique (h1.congr' h3) h2

theorem harmonicOnNhd_lhm (hH : AnalyticOnNhd ℂ H (ball 0 1))
    (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0) (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) :
    HarmonicOnNhd (lhm H) (ball 0 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa using hz
  set r := (‖z‖ + 1) / 2 with hrdef
  have hzr : ‖z‖ < r := by rw [hrdef]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hzr
  have hr1 : r < 1 := by rw [hrdef]; linarith
  have hP := harmonicOnNhd_poisson (circleIntegrable_lhm hH hne hM hr0 hr1) z (by simpa using hzr)
  refine (harmonicAt_congr_nhds ?_).1 hP
  have hnh : ball (0:ℂ) r ∈ 𝓝 z := isOpen_ball.mem_nhds (by simpa using hzr)
  filter_upwards [hnh] with y hy
  exact (lhm_eq_poisson hH hne hM hr0 hr1 (by simpa using hy)).symm

lemma exists_mul_ne_zero {H₁ H₂ : ℂ → ℂ} (h₁ : AnalyticOnNhd ℂ H₁ (ball 0 1))
    (h₂ : AnalyticOnNhd ℂ H₂ (ball 0 1)) (hne₁ : ∃ w ∈ ball (0:ℂ) 1, H₁ w ≠ 0)
    (hne₂ : ∃ w ∈ ball (0:ℂ) 1, H₂ w ≠ 0) :
    ∃ w ∈ ball (0:ℂ) 1, H₁ w * H₂ w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z₁, hz₁, hH₁⟩ := hne₁
  obtain ⟨z₂, hz₂, hH₂⟩ := hne₂
  have hnb : ∀ᶠ x in 𝓝 z₁, H₁ x ≠ 0 := (h₁ z₁ hz₁).continuousAt.eventually_ne hH₁
  have hev : H₂ =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [hnb, isOpen_ball.mem_nhds hz₁] with x hx hxb
    have := hcon x hxb
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx
    · exact h
  have := h₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hz₁ hev
  exact hH₂ (this hz₂)

lemma pAvg_mul {H₁ H₂ : ℂ → ℂ} (h₁ : AnalyticOnNhd ℂ H₁ (ball 0 1))
    (h₂ : AnalyticOnNhd ℂ H₂ (ball 0 1)) (hne₁ : ∃ w ∈ ball (0:ℂ) 1, H₁ w ≠ 0)
    (hne₂ : ∃ w ∈ ball (0:ℂ) 1, H₂ w ≠ 0) {z : ℂ} {ρ : ℝ} (hz : ‖z‖ < ρ) (hρ1 : ρ < 1) :
    pAvg (fun ζ => H₁ ζ * H₂ ζ) ρ z = pAvg H₁ ρ z + pAvg H₂ ρ z := by
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hz
  have hcl₁ : AnalyticOnNhd ℂ H₁ (closedBall 0 ρ) := h₁.mono (closedBall_subset_ball hρ1)
  have hcl₂ : AnalyticOnNhd ℂ H₂ (closedBall 0 ρ) := h₂.mono (closedBall_subset_ball hρ1)
  obtain ⟨a₁, ha₁, hHa₁⟩ := exists_nonzero_small h₁ hne₁ hρ hρ1.le
  obtain ⟨a₂, ha₂, hHa₂⟩ := exists_nonzero_small h₂ hne₂ hρ hρ1.le
  have hf₁ := zeros_finite hρ hcl₁ (ball_subset_closedBall ha₁) hHa₁
  have hf₂ := zeros_finite hρ hcl₂ (ball_subset_closedBall ha₂) hHa₂
  unfold pAvg
  rw [← circleAverage_add (circleIntegrable_kernel_log hρ hcl₁ hz)
    (circleIntegrable_kernel_log hρ hcl₂ hz)]
  apply circleAverage_congr_off_finite hρ.ne' _ (hf₁.union hf₂)
  intro ζ hζ hζS
  have hζn : ‖ζ‖ = ρ := by simpa [abs_of_pos hρ] using hζ
  have hζc : ζ ∈ closedBall (0:ℂ) ρ := by simp [hζn]
  have n₁ : H₁ ζ ≠ 0 := fun h => hζS (Or.inl ⟨hζc, h⟩)
  have n₂ : H₂ ζ ≠ 0 := fun h => hζS (Or.inr ⟨hζc, h⟩)
  simp only
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 n₁) (norm_ne_zero_iff.2 n₂), mul_add]
  rfl

/-- Additivity of the least harmonic majorant. -/
theorem lhm_mul {H₁ H₂ : ℂ → ℂ} {M₁ M₂ : ℝ} (h₁ : AnalyticOnNhd ℂ H₁ (ball 0 1))
    (h₂ : AnalyticOnNhd ℂ H₂ (ball 0 1)) (hne₁ : ∃ w ∈ ball (0:ℂ) 1, H₁ w ≠ 0)
    (hne₂ : ∃ w ∈ ball (0:ℂ) 1, H₂ w ≠ 0) (hM₁ : ∀ ζ ∈ ball (0:ℂ) 1, ‖H₁ ζ‖ ≤ M₁)
    (hM₂ : ∀ ζ ∈ ball (0:ℂ) 1, ‖H₂ ζ‖ ≤ M₂) {z : ℂ} (hz : ‖z‖ < 1) :
    lhm (fun ζ => H₁ ζ * H₂ ζ) z = lhm H₁ z + lhm H₂ z := by
  have hp : AnalyticOnNhd ℂ (fun ζ => H₁ ζ * H₂ ζ) (ball 0 1) := h₁.mul h₂
  have hnep := exists_mul_ne_zero h₁ h₂ hne₁ hne₂
  have hMp : ∀ ζ ∈ ball (0:ℂ) 1, ‖H₁ ζ * H₂ ζ‖ ≤ M₁ * M₂ := by
    intro ζ hζ
    rw [norm_mul]
    exact mul_le_mul (hM₁ ζ hζ) (hM₂ ζ hζ) (norm_nonneg _) (M_pos hne₁ hM₁).le
  have t₁ := tendsto_lhm hp hnep hMp hz
  have t₂ := (tendsto_lhm h₁ hne₁ hM₁ hz).add (tendsto_lhm h₂ hne₂ hM₂ hz)
  have heq : ∀ᶠ ρ in 𝓝[<] (1:ℝ), pAvg (fun ζ => H₁ ζ * H₂ ζ) ρ z = pAvg H₁ ρ z + pAvg H₂ ρ z := by
    filter_upwards [Ioo_mem_nhdsLT hz] with ρ hρ
    exact pAvg_mul h₁ h₂ hne₁ hne₂ hρ.1 hρ.2
  exact tendsto_nhds_unique (t₁.congr' heq) t₂

/-- Re `φ₀` for `φ₀(z) = (1+z)/(1-z)` is harmonic on the disc. -/
lemma harmonicOnNhd_re_phi0 :
    HarmonicOnNhd (fun z : ℂ => ((1 + z) / (1 - z)).re) (ball 0 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hne : (1 : ℂ) - z ≠ 0 := by
    intro h
    have : z = 1 := by linear_combination -h
    rw [this] at hz1; simp at hz1
  have : AnalyticAt ℂ (fun z : ℂ => (1 + z) / (1 - z)) z := by
    apply AnalyticAt.div (by fun_prop) (by fun_prop) hne
  exact this.harmonicAt_re

/-- Bound passes to the least harmonic majorant:
`‖H‖ ≤ M' exp(-a Re φ₀)` implies `u* + a Re φ₀ ≤ log M'`. -/
theorem lhm_add_le_log {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (ball 0 1))
    (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0) {a M' : ℝ}
    (hbd : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M' * Real.exp (-(a * ((1 + ζ) / (1 - ζ)).re)))
    {z : ℂ} (hz : ‖z‖ < 1) :
    lhm H z + a * ((1 + z) / (1 - z)).re ≤ Real.log M' := by
  have hM'p : 0 < M' := by
    obtain ⟨w, hw, hHw⟩ := hne
    have := lt_of_lt_of_le (norm_pos_iff.2 hHw) (hbd w hw)
    by_contra hcon
    push Not at hcon
    have h2 : M' * Real.exp (-(a * ((1 + w) / (1 - w)).re)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcon (Real.exp_pos _).le
    linarith
  have hw : HarmonicOnNhd (fun ζ : ℂ => Real.log M' - a * ((1 + ζ) / (1 - ζ)).re) (ball 0 1) := by
    have h1 : HarmonicOnNhd (fun _ : ℂ => Real.log M') (ball 0 1) := harmonicOnNhd_const _
    have h2 := (harmonicOnNhd_re_phi0).const_smul (c := a)
    exact h1.sub h2
  have := lhm_le_of_harmonic hH hne hw (fun ζ hζ => by
    have e : Real.exp (Real.log M' - a * ((1 + ζ) / (1 - ζ)).re)
        = M' * Real.exp (-(a * ((1 + ζ) / (1 - ζ)).re)) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hM'p]
    rw [e]
    exact hbd ζ hζ) hz
  linarith

end H

/-- **Least harmonic majorant of `log ‖H‖`** (summary).  For `H` holomorphic on the unit disc,
bounded by `M` and not identically zero, `u* = lhm H` is the limit of the Poisson averages
`P_ρ[log ‖H‖]` as `ρ → 1`; it is real valued and harmonic, with `log ‖H‖ ≤ u* ≤ log M`. -/
theorem least_harmonic_majorant {H : ℂ → ℂ} {M : ℝ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hne : ∃ w ∈ ball (0:ℂ) 1, H w ≠ 0) (hM : ∀ ζ ∈ ball (0:ℂ) 1, ‖H ζ‖ ≤ M) :
    HarmonicOnNhd (lhm H) (ball 0 1) ∧
    (∀ z ∈ ball (0:ℂ) 1, H z ≠ 0 → Real.log ‖H z‖ ≤ lhm H z) ∧
    (∀ z ∈ ball (0:ℂ) 1, lhm H z ≤ Real.log M) ∧
    (∀ z ∈ ball (0:ℂ) 1,
      Tendsto (fun ρ => pAvg H ρ z) (𝓝[<] 1) (𝓝 (lhm H z))) := by
  have hA : AnalyticOnNhd ℂ H (ball 0 1) := hH.analyticOnNhd isOpen_ball
  refine ⟨harmonicOnNhd_lhm hA hne hM, fun z hz => log_norm_le_lhm hA hne hM (by simpa using hz),
    fun z hz => lhm_le_log hA hne hM (by simpa using hz), fun z hz => tendsto_lhm hA hne hM
      (by simpa using hz)⟩

end TuriMath.TitchmarshConvolution.Lemmas
