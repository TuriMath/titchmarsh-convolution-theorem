import Theorems.TitchmarshConvolution.A
import Theorems.TitchmarshConvolution.Lemmas.Core

/-!
# Titchmarsh convolution theorem: proof of statement A (Euler)

Assembly: `Lemmas.exists_core` has exactly the shape of `A.Statement`.
-/

namespace TuriMath.TitchmarshConvolution

theorem main : A.Statement := fun _ _ _ hκ hφ hψ h => Lemmas.exists_core hκ hφ hψ h

end TuriMath.TitchmarshConvolution
