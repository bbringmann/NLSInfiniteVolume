module

public import InfiniteVolume.Frozen.Defs.HolderNorm

/-!
# Frozen definition: the space-time norm `C⁰_t C^α_x([-T, T] × I)`

Used in Theorem 1.1 (`intro:thm-dynamics`, lines 92–97) of
`sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`. The source does not define this mixed
norm; it is read as the supremum over `t ∈ [-T, T]` of the `C^α(I)` norm of `u(t, ·)`.
-/

@[expose] public section

open scoped ENNReal

namespace InfiniteVolume

/-- The norm `‖u‖_{C⁰_t C^α_x([-T, T] × I)} = sup_{t ∈ [-T, T]} ‖u(t, ·)‖_{C^α(I)}`, with values
in `[0, ∞]`, for `u : ℝ × ℝ → ℂ` written as a function of `(t, x)`. -/
noncomputable def spaceTimeHolderNorm (α T : ℝ) (I : Set ℝ) (u : ℝ × ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Icc (-T) T, holderNorm α I fun x ↦ u (t, x)

end InfiniteVolume

end
