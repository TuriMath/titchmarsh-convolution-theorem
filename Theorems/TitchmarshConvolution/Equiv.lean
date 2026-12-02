import Theorems.TitchmarshConvolution.A
import Theorems.TitchmarshConvolution.B

/-!
# Titchmarsh convolution theorem: A ↔ B (Euler)

The only difference between the statements is the integral: A uses the interval integral
`∫ t in (0)..x`, B the set integral over `Ioo 0 x`. For `x > 0` they agree.
Each direction takes the other statement as hypothesis, rewrites the convolution hypothesis
via this agreement, and applies it.
-/

open MeasureTheory Set

namespace TuriMath.TitchmarshConvolution

lemma conv_eq {φ ψ : ℝ → ℂ} {x : ℝ} (hx : 0 < x) :
    (∫ t in (0)..x, φ t * ψ (x - t)) = B.truncConv φ ψ x := by
  rw [intervalIntegral.integral_of_le hx.le, B.truncConv, integral_Ioc_eq_integral_Ioo]

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h κ φ ψ hκ hφ hψ hc
    refine h κ φ ψ hκ hφ hψ ?_
    filter_upwards [hc] with x hx hxm
    rw [conv_eq hxm.1]; exact hx hxm
  · intro h κ φ ψ hκ hφ hψ hc
    refine h κ φ ψ hκ hφ hψ ?_
    filter_upwards [hc] with x hx hxm
    rw [← conv_eq hxm.1]; exact hx hxm

end TuriMath.TitchmarshConvolution
