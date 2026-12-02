import Mathlib

/-!
# Titchmarsh convolution theorem: statement A (Noether)

Source: TuriMath/titchmarsh-convolution-theorem#1 (Wikipedia, "Titchmarsh convolution theorem";
E. C. Titchmarsh, Proc. London Math. Soc. (2) 25 (1926) 283–302).
-/

open MeasureTheory Set

namespace TuriMath.TitchmarshConvolution.A

/-- **Titchmarsh convolution theorem.**

Source → Lean, one line each:
* "κ" (positive real, issue notes) → `κ : ℝ` with `0 < κ`.
* "φ(t) and ψ(t) are … functions" → `φ ψ : ℝ → ℂ` (ℂ, not ℝ: complex-valued covers real-valued;
  values outside `(0, κ)` never enter the hypothesis, so total functions on ℝ lose nothing).
* "integrable" → `IntegrableOn φ (Ioo 0 κ)` and `IntegrableOn ψ (Ioo 0 κ)` (Lebesgue measure);
  integrable on `(0, κ)` is all the issue notes ask for.
* "∫₀ˣ φ(t) ψ(x−t) dt = 0 almost everywhere in 0 < x < κ" →
  `∀ᵐ x, x ∈ Ioo 0 κ → ∫ t in (0)..x, φ t * ψ (x - t) = 0` (a.e. for Lebesgue measure on ℝ).
* "there exist λ ≥ 0 and μ ≥ 0" → `∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m` (`l` = λ, `m` = μ; `λ` is a keyword).
* "λ + μ ≥ κ" → `κ ≤ l + m`.
* "φ(t) = 0 almost everywhere in 0 < t < λ" → `∀ᵐ t, t ∈ Ioo 0 l → φ t = 0`.
* "ψ(t) = 0 almost everywhere in 0 < t < μ" → `∀ᵐ t, t ∈ Ioo 0 m → ψ t = 0`.
-/
def Statement : Prop :=
  ∀ (κ : ℝ) (φ ψ : ℝ → ℂ), 0 < κ →
    IntegrableOn φ (Ioo 0 κ) → IntegrableOn ψ (Ioo 0 κ) →
    (∀ᵐ x, x ∈ Ioo 0 κ → ∫ t in (0)..x, φ t * ψ (x - t) = 0) →
    ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ κ ≤ l + m ∧
      (∀ᵐ t, t ∈ Ioo 0 l → φ t = 0) ∧
      (∀ᵐ t, t ∈ Ioo 0 m → ψ t = 0)

/-! ## Sanity: the hypotheses can all hold at once -/

/-- `κ = 1`, `φ = 1`, `ψ = 0`: positive κ, both integrable on `(0, 1)`, convolution identically 0.
`φ` is not a.e. zero, so the hypotheses do not force both functions to vanish. -/
example : ∃ (κ : ℝ) (φ ψ : ℝ → ℂ), 0 < κ ∧
    IntegrableOn φ (Ioo 0 κ) ∧ IntegrableOn ψ (Ioo 0 κ) ∧
    (∀ᵐ x, x ∈ Ioo 0 κ → ∫ t in (0)..x, φ t * ψ (x - t) = 0) ∧
    ¬ (∀ᵐ t, t ∈ Ioo 0 κ → φ t = 0) := by
  refine ⟨1, fun _ => 1, fun _ => 0, one_pos, ?_, ?_, ?_, ?_⟩
  · exact integrableOn_const (by simp)
  · exact integrableOn_const (by simp)
  · exact Filter.Eventually.of_forall fun x _ => by simp
  · intro h
    have h' : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)), (1 : ℂ) = 0 :=
      (ae_restrict_iff' measurableSet_Ioo).2 h
    rw [ae_iff] at h'
    simp at h'

end TuriMath.TitchmarshConvolution.A
