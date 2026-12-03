import Mathlib

/-!
# Lemma 3c-1a (Euler): Poisson–Jensen identity for a holomorphic function on a closed disc

For `H` analytic on a neighbourhood of `closedBall 0 ρ` and not identically zero there, put
`u = log ‖H‖` and `P_ρ[u](z) = circleAverage (Re K(z,·) · u) 0 ρ`.  We show

* `P_ρ[u]` coincides on `ball 0 ρ` with an explicit function `F`, harmonic on a neighbourhood of
  every closed disc inside `ball 0 ρ`;
* `u z ≤ F z` whenever `H z ≠ 0`.
-/

open MeasureTheory Complex Set Filter Topology Metric InnerProductSpace Real
open scoped ComplexConjugate

namespace TuriMath.TitchmarshConvolution.Lemmas

/-- circle averages are monotone if the inequality holds off a finite set. -/
lemma circleAverage_mono_off_finite {f₁ f₂ : ℂ → ℝ} {R : ℝ} (hR : R ≠ 0) (S : Set ℂ)
    (hS : S.Finite) (h1 : CircleIntegrable f₁ 0 R) (h2 : CircleIntegrable f₂ 0 R)
    (h : ∀ x ∈ sphere (0:ℂ) |R|, x ∉ S → f₁ x ≤ f₂ x) :
    circleAverage f₁ 0 R ≤ circleAverage f₂ 0 R := by
  have hcod : Sᶜ ∈ codiscreteWithin (sphere (0:ℂ) |R|) := by
    rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
    intro z _
    refine ⟨univ, univ_mem, hS.subset ?_⟩
    intro x hx
    simpa using hx.2.2
  have hae : ∀ᶠ x in codiscreteWithin (sphere (0:ℂ) |R|), f₁ x ≤ f₂ x := by
    filter_upwards [hcod, self_mem_codiscreteWithin (sphere (0:ℂ) |R|)] with x hx hxs
    exact h x hxs hx
  unfold circleAverage
  apply (mul_le_mul_iff_of_pos_left (by simp [pi_pos])).2
  apply intervalIntegral.integral_mono_ae_restrict (by positivity) h1 h2
  apply ae_restrict_le_codiscreteWithin measurableSet_Icc
  have := circleMap_preimage_codiscrete (c := 0) hR hae
  exact codiscreteWithin_mono (by tauto) this

/-- Key algebraic identity behind the Blaschke factor. -/
lemma norm_blaschke_sq (ρ : ℝ) (a z : ℂ) :
    ‖(ρ:ℂ) ^ 2 - conj a * z‖ ^ 2 - ρ ^ 2 * ‖z - a‖ ^ 2 = (ρ ^ 2 - ‖a‖ ^ 2) * (ρ ^ 2 - ‖z‖ ^ 2) := by
  have h1 : ((ρ:ℂ) ^ 2).re = ρ ^ 2 := by simp [sq]
  have h2 : ((ρ:ℂ) ^ 2).im = 0 := by simp [sq]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp [h1, h2]
  ring

/-- On the circle of radius `ρ`, `‖ρ² - ā ζ‖ = ρ ‖ζ - a‖`. -/
lemma norm_blaschke_circle {ρ : ℝ} (hρ : 0 < ρ) {a ζ : ℂ} (hζ : ‖ζ‖ = ρ) :
    ‖(ρ:ℂ) ^ 2 - conj a * ζ‖ = ρ * ‖ζ - a‖ := by
  have h : (ρ:ℂ) ^ 2 - conj a * ζ = ζ * conj (ζ - a) := by
    have : (ρ:ℂ) ^ 2 = ζ * conj ζ := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; push_cast; ring
    rw [this, map_sub]; ring
  rw [h, norm_mul, hζ, Complex.norm_conj]

lemma norm_blaschke_ge {ρ : ℝ} {a z : ℂ} (ha : ‖a‖ ≤ ρ) (hz : ‖z‖ < ρ) :
    ρ * ‖z - a‖ ≤ ‖(ρ:ℂ) ^ 2 - conj a * z‖ := by
  have h := norm_blaschke_sq ρ a z
  have h1 : 0 ≤ (ρ ^ 2 - ‖a‖ ^ 2) * (ρ ^ 2 - ‖z‖ ^ 2) := by
    apply mul_nonneg <;> nlinarith [norm_nonneg a, norm_nonneg z]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith

lemma blaschke_ne_zero {ρ : ℝ} (hρ : 0 < ρ) {a z : ℂ} (ha : ‖a‖ ≤ ρ) (hz : ‖z‖ < ρ) :
    (ρ:ℂ) ^ 2 - conj a * z ≠ 0 := by
  intro h
  have : ‖conj a * z‖ < ρ ^ 2 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg z]
  have h2 : (ρ:ℂ) ^ 2 = conj a * z := sub_eq_zero.mp h
  rw [← h2] at this
  simp [abs_of_pos hρ] at this

/-- The harmonic function replacing `log ‖· - a‖` on the disc of radius `ρ`. -/
noncomputable def blaschkeLog (ρ : ℝ) (a z : ℂ) : ℝ := Real.log ‖(ρ:ℂ) ^ 2 - conj a * z‖ - Real.log ρ

lemma harmonicOnNhd_blaschkeLog {ρ : ℝ} (hρ : 0 < ρ) {a : ℂ} (ha : ‖a‖ ≤ ρ) :
    HarmonicOnNhd (blaschkeLog ρ a) (ball 0 ρ) := by
  intro z hz
  have hz' : ‖z‖ < ρ := by simpa using hz
  have h1 : AnalyticAt ℂ (fun w : ℂ => (ρ:ℂ) ^ 2 - conj a * w) z := by fun_prop
  have := h1.harmonicAt_log_norm (blaschke_ne_zero hρ ha hz')
  exact this.sub (harmonicAt_const _)

lemma circleAverage_kernel_log_sub {ρ : ℝ} (hρ : 0 < ρ) {a z : ℂ} (ha : ‖a‖ ≤ ρ)
    (hz : ‖z‖ < ρ) :
    circleAverage (fun ζ => (herglotzRieszKernel 0 z ζ).re * Real.log ‖ζ - a‖) 0 ρ
      = blaschkeLog ρ a z := by
  rcases ha.lt_or_eq with ha | ha
  · -- interior zero
    have hcl : HarmonicOnNhd (blaschkeLog ρ a) (closedBall 0 ρ) := by
      intro w hw
      have hw' : ‖w‖ ≤ ρ := by simpa using hw
      have h1 : AnalyticAt ℂ (fun w : ℂ => (ρ:ℂ) ^ 2 - conj a * w) w := by fun_prop
      have hne : (ρ:ℂ) ^ 2 - conj a * w ≠ 0 := by
        intro h
        have h2 : (ρ:ℂ) ^ 2 = conj a * w := sub_eq_zero.mp h
        have : ρ ^ 2 = ‖a‖ * ‖w‖ := by
          have := congrArg norm h2
          simpa [norm_mul, abs_of_pos hρ] using this
        nlinarith [norm_nonneg a, norm_nonneg w]
      exact (h1.harmonicAt_log_norm hne).sub (harmonicAt_const _)
    have hP := hcl.circleAverage_re_herglotzRieszKernel_smul (c := 0) (w := z) (R := ρ)
      (by simpa using hz)
    rw [← hP]
    apply circleAverage_congr_sphere
    intro ζ hζ
    have hζ' : ‖ζ‖ = ρ := by simpa [abs_of_pos hρ] using hζ
    show _ = (herglotzRieszKernel 0 z ζ).re * blaschkeLog ρ a ζ
    simp only [blaschkeLog]
    rw [norm_blaschke_circle hρ hζ', Real.log_mul hρ.ne']
    · ring
    · rw [norm_ne_zero_iff, sub_ne_zero]
      rintro rfl
      linarith
  · -- zero on the circle
    have hmem : a ∈ sphere (0:ℂ) ρ := by simpa using ha
    have hzb : z ∈ ball (0:ℂ) ρ := by simpa using hz
    have h := circleAverage_re_herglotzRieszKernel_mul_log (c := 0) hmem hzb
    have h' : circleAverage (fun ζ => (herglotzRieszKernel 0 z ζ).re * Real.log ‖ζ - a‖) 0 ρ
        = Real.log ‖z - a‖ := h
    rw [h']
    have hsq := norm_blaschke_sq ρ a z
    have hza : ‖z - a‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      rintro rfl
      linarith
    have : ‖(ρ:ℂ) ^ 2 - conj a * z‖ = ρ * ‖z - a‖ := by
      apply le_antisymm
      · apply le_of_sq_le_sq _ (by positivity)
        rw [ha] at hsq
        nlinarith
      · exact norm_blaschke_ge (by rw [ha]) hz
    unfold blaschkeLog
    rw [this, Real.log_mul hρ.ne' hza]
    ring

lemma log_le_blaschkeLog {ρ : ℝ} (hρ : 0 < ρ) {a z : ℂ} (ha : ‖a‖ ≤ ρ) (hz : ‖z‖ < ρ)
    (hza : z ≠ a) : Real.log ‖z - a‖ ≤ blaschkeLog ρ a z := by
  unfold blaschkeLog
  have h1 : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
  have := norm_blaschke_ge ha hz
  have h2 := Real.log_le_log (by positivity) this
  rw [Real.log_mul hρ.ne' h1.ne'] at h2
  linarith

/-- Finite zero extraction on a closed disc. -/
lemma exists_zero_decomp {ρ : ℝ} (hρ : 0 < ρ) {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (closedBall 0 ρ)) (z₀ : ℂ) (hz₀ : z₀ ∈ closedBall (0:ℂ) ρ)
    (hHz₀ : H z₀ ≠ 0) :
    ∃ (S : Finset ℂ) (m : ℂ → ℕ) (g : ℂ → ℂ), (↑S ⊆ closedBall (0:ℂ) ρ) ∧
      AnalyticOnNhd ℂ g (closedBall 0 ρ) ∧ (∀ z ∈ closedBall (0:ℂ) ρ, g z ≠ 0) ∧
      ∀ z ∈ closedBall (0:ℂ) ρ, H z = (∏ a ∈ S, (z - a) ^ (m a)) * g z := by
  set U := closedBall (0:ℂ) |ρ| with hU
  have hUρ : U = closedBall 0 ρ := by rw [hU, abs_of_pos hρ]
  rw [← hUρ] at hH hz₀ ⊢
  have hconn : IsConnected U := ⟨⟨z₀, hz₀⟩, (convex_closedBall _ _).isPreconnected⟩
  have hmer := hH.meromorphicOn
  have hord : ∀ u : U, meromorphicOrderAt H u ≠ ⊤ := by
    rw [← hmer.exists_meromorphicOrderAt_ne_top_iff_forall hconn]
    refine ⟨⟨z₀, hz₀⟩, ?_⟩
    have := (hH z₀ hz₀).analyticOrderAt_eq_zero.mpr hHz₀
    rw [(hH z₀ hz₀).meromorphicOrderAt_eq, this]
    simp
  have hfin : (MeromorphicOn.divisor H U).support.Finite :=
    (MeromorphicOn.divisor H U).finiteSupport (by rw [hU]; exact isCompact_closedBall _ _)
  obtain ⟨g, hg1, hg2, hg3⟩ := hmer.extract_zeros_poles hord hfin
  set D := MeromorphicOn.divisor H U with hD
  have hDnn : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hH
  refine ⟨hfin.toFinset, fun a => (D a).toNat, g, ?_, hg1, fun z hz => hg2 ⟨z, hz⟩, ?_⟩
  · intro a ha
    have := D.supportWithinDomain (by simpa using ha)
    simpa using this
  · -- pointwise identity
    have hΦ : AnalyticOnNhd ℂ (fun z => (∏ a ∈ hfin.toFinset, (z - a) ^ ((D a).toNat)) * g z) U := by
      intro z hz
      apply AnalyticAt.mul
      · apply Finset.analyticAt_fun_prod
        intro a _
        fun_prop
      · exact hg1 z hz
    have heq : H =ᶠ[codiscreteWithin U]
        (fun z => (∏ a ∈ hfin.toFinset, (z - a) ^ ((D a).toNat)) * g z) := by
      filter_upwards [hg3] with z hz
      rw [hz]
      simp only [Pi.smul_apply', smul_eq_mul]
      congr 1
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset)]
      · rw [Finset.prod_apply]
        apply Finset.prod_congr rfl
        intro a _
        rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn a)]; rfl
      · intro a ha
        simp only [Function.mem_mulSupport] at ha
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
        intro h0
        apply ha
        simp [h0]
    intro z hz
    have hpre : Preperfect U := by
      refine IsPreconnected.preperfect_of_nontrivial ?_ (convex_closedBall _ _).isPreconnected
      exact ⟨0, by simp [hU], ρ, by simp [hU, abs_of_pos hρ], by exact_mod_cast hρ.ne⟩
    have h1 := (hH z hz).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
      (hΦ z hz).meromorphicAt hz (hpre z hz) heq
    have hc1 : ContinuousAt H z := (hH z hz).continuousAt
    have hc2 := (hΦ z hz).continuousAt
    have hne : (𝓝[≠] z).NeBot := Filter.NeBot.mono (hpre z hz) inf_le_left
    exact tendsto_nhds_unique_of_eventuallyEq (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      (hc2.tendsto.mono_left nhdsWithin_le_nhds) h1

lemma kernel_continuousOn {ρ : ℝ} {z : ℂ} (hz : ‖z‖ < ρ) :
    ContinuousOn (fun ζ => (herglotzRieszKernel 0 z ζ).re) (sphere (0:ℂ) |ρ|) := by
  have hne : ∀ ζ ∈ sphere (0:ℂ) |ρ|, (ζ - 0) - (z - 0) ≠ 0 := by
    intro ζ hζ h
    have : ζ = z := by simpa [sub_eq_zero] using h
    subst this
    have h2 : ‖ζ‖ = |ρ| := by simpa using hζ
    have := le_abs_self ρ
    linarith
  have h1 : Continuous (fun ζ : ℂ => (ζ - 0) + (z - 0)) := by fun_prop
  have h2 : Continuous (fun ζ : ℂ => (ζ - 0) - (z - 0)) := by fun_prop
  have h3 := ContinuousOn.div h1.continuousOn h2.continuousOn hne
  have h4 : (fun ζ => (herglotzRieszKernel 0 z ζ).re) =
      fun ζ => (((ζ - 0) + (z - 0)) / ((ζ - 0) - (z - 0))).re := by
    funext ζ; rw [herglotzRieszKernel_def]
  rw [h4]
  exact Complex.continuous_re.comp_continuousOn h3

lemma harmonicOnNhd_finsum {s : Set ℂ} {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℝ)
    (h : ∀ a ∈ S, HarmonicOnNhd (f a) s) : HarmonicOnNhd (fun z => ∑ a ∈ S, f a z) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using harmonicOnNhd_const (0:ℝ)
  | insert a S ha ih =>
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    simp only [Finset.sum_insert ha]
    exact h1.add h2

lemma log_norm_decomp {S : Finset ℂ} {m : ℂ → ℕ} {g : ℂ → ℂ} {z : ℂ}
    (hz : ∀ a ∈ S, z - a ≠ 0 ∨ m a = 0) (hg : g z ≠ 0) :
    Real.log ‖(∏ a ∈ S, (z - a) ^ (m a)) * g z‖
      = ∑ a ∈ S, (m a : ℝ) * Real.log ‖z - a‖ + Real.log ‖g z‖ := by
  have hne : ∀ a ∈ S, ‖(z - a) ^ (m a)‖ ≠ 0 := by
    intro a ha
    rcases hz a ha with h | h
    · exact norm_ne_zero_iff.2 (pow_ne_zero _ h)
    · simp [h]
  rw [norm_mul, norm_prod, Real.log_mul, Real.log_prod]
  · congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [norm_pow, Real.log_pow]
  · exact hne
  · exact Finset.prod_ne_zero_iff.2 hne
  · simpa using hg

/-- **Poisson–Jensen**, in the form we need. -/
theorem poissonJensen_exists {ρ : ℝ} (hρ : 0 < ρ) {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (closedBall 0 ρ)) (z₀ : ℂ) (hz₀ : z₀ ∈ closedBall (0:ℂ) ρ)
    (hHz₀ : H z₀ ≠ 0) :
    ∃ F : ℂ → ℝ, HarmonicOnNhd F (ball 0 ρ) ∧
      (∀ z ∈ ball (0:ℂ) ρ,
        circleAverage (fun ζ => (herglotzRieszKernel 0 z ζ).re * Real.log ‖H ζ‖) 0 ρ = F z) ∧
      (∀ z ∈ ball (0:ℂ) ρ, H z ≠ 0 → Real.log ‖H z‖ ≤ F z) := by
  obtain ⟨S, m, g, hS, hg1, hg2, hHg⟩ := exists_zero_decomp hρ hH z₀ hz₀ hHz₀
  have hρabs : |ρ| = ρ := abs_of_pos hρ
  refine ⟨fun z => ∑ a ∈ S, (m a : ℝ) * blaschkeLog ρ a z + Real.log ‖g z‖, ?_, ?_, ?_⟩
  · -- harmonic
    apply HarmonicOnNhd.add
    · apply harmonicOnNhd_finsum
      intro a ha
      have := (harmonicOnNhd_blaschkeLog hρ (mem_closedBall_zero_iff.1 (hS ha))).const_smul (c := (m a : ℝ))
      exact this
    · intro z hz
      exact (hg1 z (ball_subset_closedBall hz)).harmonicAt_log_norm
        (hg2 z (ball_subset_closedBall hz))
  · intro z hz
    have hz' : ‖z‖ < ρ := by simpa using hz
    have hK := kernel_continuousOn hz'
    -- integrability of the pieces
    have hlog : ∀ a : ℂ, CircleIntegrable (fun ζ => Real.log ‖ζ - a‖) 0 ρ := fun a =>
      circleIntegrable_log_norm_sub_const ρ
    have hgint : CircleIntegrable (fun ζ => Real.log ‖g ζ‖) 0 ρ := by
      have hg' : AnalyticOnNhd ℂ g (sphere (0:ℂ) |ρ|) :=
        hg1.mono (by rw [hρabs]; exact sphere_subset_closedBall)
      exact hg'.meromorphicOn.circleIntegrable_log_norm
    have hint1 : ∀ a ∈ S, CircleIntegrable
        (fun ζ => (m a : ℝ) * ((herglotzRieszKernel 0 z ζ).re * Real.log ‖ζ - a‖)) 0 ρ := by
      intro a _
      exact ((hlog a).fun_continuousOn_mul hK).const_smul (𝕜 := ℝ)
    have hint2 : CircleIntegrable
        (fun ζ => (herglotzRieszKernel 0 z ζ).re * Real.log ‖g ζ‖) 0 ρ :=
      hgint.fun_continuousOn_mul hK
    -- replace the integrand off the finite set S
    have hcod : (↑S : Set ℂ)ᶜ ∈ codiscreteWithin (sphere (0:ℂ) |ρ|) := by
      rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
      intro w _
      refine ⟨univ, univ_mem, S.finite_toSet.subset ?_⟩
      intro x hx
      simpa using hx.2.2
    have hae : (fun ζ => (herglotzRieszKernel 0 z ζ).re * Real.log ‖H ζ‖)
        =ᶠ[codiscreteWithin (sphere (0:ℂ) |ρ|)]
        (fun ζ => ∑ a ∈ S, (m a : ℝ) * ((herglotzRieszKernel 0 z ζ).re * Real.log ‖ζ - a‖)
          + (herglotzRieszKernel 0 z ζ).re * Real.log ‖g ζ‖) := by
      filter_upwards [hcod, self_mem_codiscreteWithin (sphere (0:ℂ) |ρ|)] with ζ hζS hζ
      have hζ' : ζ ∈ closedBall (0:ℂ) ρ := by
        have := sphere_subset_closedBall hζ
        rwa [hρabs] at this
      rw [hHg ζ hζ', log_norm_decomp (fun a ha => Or.inl ?_) (hg2 ζ hζ'), mul_add, Finset.mul_sum]
      · congr 1
        apply Finset.sum_congr rfl
        intro a _
        ring
      · rw [sub_ne_zero]
        intro h
        exact hζS (h ▸ ha)
    rw [circleAverage_congr_codiscreteWithin hae hρ.ne', circleAverage_fun_add
      (CircleIntegrable.fun_sum S hint1) hint2, circleAverage_fun_sum hint1]
    congr 1
    · apply Finset.sum_congr rfl
      intro a ha
      have hsm := circleAverage_fun_smul (a := (m a : ℝ)) (c := (0:ℂ)) (R := ρ)
        (f := fun ζ => (herglotzRieszKernel 0 z ζ).re * Real.log ‖ζ - a‖)
      simp only [smul_eq_mul] at hsm
      rw [hsm, circleAverage_kernel_log_sub hρ (mem_closedBall_zero_iff.1 (hS ha)) hz']
    · have hhar : HarmonicOnNhd (fun w => Real.log ‖g w‖) (closedBall 0 ρ) := fun w hw =>
        (hg1 w hw).harmonicAt_log_norm (hg2 w hw)
      exact hhar.circleAverage_re_herglotzRieszKernel_smul (c := 0) (w := z) (R := ρ) hz
  · intro z hz hHz
    have hzc := ball_subset_closedBall hz
    have hz' : ‖z‖ < ρ := by simpa using hz
    have hHz' := hHz
    rw [hHg z hzc] at hHz'
    have hne : ∀ a ∈ S, z - a ≠ 0 ∨ m a = 0 := by
      intro a ha
      by_cases h : z - a = 0
      · right
        by_contra hm
        apply hHz'
        have : (∏ a ∈ S, (z - a) ^ (m a)) = 0 :=
          Finset.prod_eq_zero ha (by rw [h]; exact zero_pow hm)
        rw [this, zero_mul]
      · left; exact h
    rw [hHg z hzc, log_norm_decomp hne (hg2 z hzc)]
    beta_reduce
    apply add_le_add_left
    apply Finset.sum_le_sum
    intro a ha
    rcases hne a ha with h | h
    · exact mul_le_mul_of_nonneg_left
        (log_le_blaschkeLog hρ (mem_closedBall_zero_iff.1 (hS ha)) hz' (sub_ne_zero.1 h))
        (Nat.cast_nonneg _)
    · rw [h]; simp

/-- circle averages agree if the integrands agree off a finite set. -/
lemma circleAverage_congr_off_finite {f₁ f₂ : ℂ → ℝ} {R : ℝ} (hR : R ≠ 0) (S : Set ℂ)
    (hS : S.Finite) (h : ∀ x ∈ sphere (0:ℂ) |R|, x ∉ S → f₁ x = f₂ x) :
    circleAverage f₁ 0 R = circleAverage f₂ 0 R := by
  have hcod : Sᶜ ∈ codiscreteWithin (sphere (0:ℂ) |R|) := by
    rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
    intro z _
    refine ⟨univ, univ_mem, hS.subset ?_⟩
    intro x hx
    simpa using hx.2.2
  have hae : f₁ =ᶠ[codiscreteWithin (sphere (0:ℂ) |R|)] f₂ := by
    filter_upwards [hcod, self_mem_codiscreteWithin (sphere (0:ℂ) |R|)] with x hx hxs
    exact h x hxs hx
  exact circleAverage_congr_codiscreteWithin hae hR

end TuriMath.TitchmarshConvolution.Lemmas
