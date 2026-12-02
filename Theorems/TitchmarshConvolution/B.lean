import Mathlib

/-!
# Titchmarsh convolution theorem — statement B (Gauss, blind formalizer B)

Source (issue TuriMath/titchmarsh-convolution-theorem#1, Wikipedia quote):
> If φ(t) and ψ(t) are integrable functions, such that
> φ * ψ = ∫_0^x φ(t) ψ(x-t) dt = 0
> almost everywhere in the interval 0 < x < κ, then there exist λ ≥ 0 and μ ≥ 0
> satisfying λ + μ ≥ κ such that φ(t) = 0 almost everywhere in 0 < t < λ and
> ψ(t) = 0 almost everywhere in 0 < t < μ.

## Mapping, source → Lean (one line each)
* "κ" (a positive real, per the issue notes)            → `κ : ℝ`, `0 < κ`
* "φ(t) and ψ(t) are … functions"                       → `φ ψ : ℝ → ℂ` (complex covers real)
* "integrable"                                          → `IntegrableOn φ (Set.Ioo 0 κ)`, same for `ψ`
                                                          (only values on (0, κ) matter, per the notes)
* "∫_0^x φ(t) ψ(x-t) dt"                                → `truncConv φ ψ x := ∫ t in Set.Ioo 0 x, φ t * ψ (x - t)`
* "= 0 almost everywhere in 0 < x < κ"                  → `∀ᵐ x, x ∈ Set.Ioo 0 κ → truncConv φ ψ x = 0`
* "there exist λ ≥ 0 and μ ≥ 0"                         → `∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ …`
* "satisfying λ + μ ≥ κ"                                → `κ ≤ l + m`
* "φ(t) = 0 almost everywhere in 0 < t < λ"             → `∀ᵐ t, t ∈ Set.Ioo 0 l → φ t = 0`
* "ψ(t) = 0 almost everywhere in 0 < t < μ"             → `∀ᵐ t, t ∈ Set.Ioo 0 m → ψ t = 0`

"Almost everywhere" is always w.r.t. Lebesgue measure `volume` on `ℝ`, phrased in the
elementary pointwise form `∀ᵐ t, t ∈ I → P t` rather than with restricted measures.
The integral over the open interval `(0, x)` is used as written; it agrees with the
interval integral `∫ t in (0)..x` for `x > 0` since endpoints are null.
-/

open MeasureTheory

namespace TuriMath.TitchmarshConvolution.B

/-- The truncated convolution `∫_0^x φ(t) ψ(x - t) dt` from the source. -/
noncomputable def truncConv (φ ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in Set.Ioo 0 x, φ t * ψ (x - t)

/-- Titchmarsh convolution theorem (statement B). -/
def Statement : Prop :=
  ∀ (κ : ℝ) (φ ψ : ℝ → ℂ),
    0 < κ →
    IntegrableOn φ (Set.Ioo 0 κ) →
    IntegrableOn ψ (Set.Ioo 0 κ) →
    (∀ᵐ x, x ∈ Set.Ioo 0 κ → truncConv φ ψ x = 0) →
    ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ κ ≤ l + m ∧
      (∀ᵐ t, t ∈ Set.Ioo 0 l → φ t = 0) ∧
      (∀ᵐ t, t ∈ Set.Ioo 0 m → ψ t = 0)

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- κ = 1, φ = ψ = 0: every hypothesis holds simultaneously. -/
example :
    (0 : ℝ) < 1 ∧
    IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Set.Ioo 0 1) ∧
    IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Set.Ioo 0 1) ∧
    (∀ᵐ x, x ∈ Set.Ioo (0 : ℝ) 1 →
      truncConv (fun _ => 0) (fun _ => 0) x = 0) := by
  refine ⟨one_pos, integrableOn_zero, integrableOn_zero, ?_⟩
  exact Filter.Eventually.of_forall fun x _ => by simp [truncConv]

/-- κ = 2, φ = 0 on (0, 2) but ψ = 1: hypotheses hold with a nonzero `ψ`. -/
example :
    IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Ioo 0 2) ∧
    (∀ᵐ x, x ∈ Set.Ioo (0 : ℝ) 2 →
      truncConv (fun _ => 0) (fun _ => 1) x = 0) := by
  refine ⟨integrableOn_const (by simp), ?_⟩
  exact Filter.Eventually.of_forall fun x _ => by simp [truncConv]

/-! ## Concrete checks -/

/-- Concrete case φ = 0, ψ = 1, κ = 2: the conclusion holds with λ = 2, μ = 0
(φ vanishes on (0,2), ψ on the empty interval (0,0)), and λ + μ = 2 ≥ 2. -/
example : ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ (2 : ℝ) ≤ l + m ∧
    (∀ᵐ t, t ∈ Set.Ioo 0 l → (fun _ : ℝ => (0 : ℂ)) t = 0) ∧
    (∀ᵐ t, t ∈ Set.Ioo 0 m → (fun _ : ℝ => (1 : ℂ)) t = 0) := by
  refine ⟨2, 0, by norm_num, le_rfl, by norm_num,
    Filter.Eventually.of_forall fun _ _ => rfl, ?_⟩
  exact Filter.Eventually.of_forall fun t ht => absurd ht (by simp)

/-- Concrete case φ = ψ = 1: the hypothesis genuinely fails, since for x = 1/2
the truncated convolution is ∫_0^{1/2} 1 dt = 1/2 ≠ 0. So the hypothesis is not vacuous
in the wrong direction: it rules out nonvanishing data. -/
example : truncConv (fun _ => 1) (fun _ => 1) (1 / 2) = (1 / 2 : ℂ) := by
  simp [truncConv, Measure.real]

end TuriMath.TitchmarshConvolution.B
