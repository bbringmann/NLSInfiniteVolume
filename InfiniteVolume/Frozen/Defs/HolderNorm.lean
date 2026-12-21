module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic

/-!
# Frozen definition: the Hölder norm `C^α(I)` of the source

Source `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`, lines 180–191.
-/

@[expose] public section

open scoped ENNReal

namespace InfiniteVolume

/-- The norm `‖f‖_{C^α(I)}` of source lines 188–191, with values in `[0, ∞]`: for `α ∈ (0, 1]`,
`sup_{x ∈ I} |f x| + sup_{x, y ∈ I, 0 < |x - y| ≤ 1} |f x - f y| / |x - y|^α`; for `α = 0`
it is the `C⁰(I)` norm `sup_{x ∈ I} |f x|` (which the source identifies with `L^∞(I)` for
continuous `f`, line 188). -/
noncomputable def holderNorm (α : ℝ) (I : Set ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  (⨆ x ∈ I, ‖f x‖ₑ) +
    if α = 0 then 0 else
      ⨆ (x ∈ I) (y ∈ I) (_ : 0 < |x - y| ∧ |x - y| ≤ 1),
        ‖f x - f y‖ₑ / ENNReal.ofReal (|x - y| ^ α)

end InfiniteVolume

end
