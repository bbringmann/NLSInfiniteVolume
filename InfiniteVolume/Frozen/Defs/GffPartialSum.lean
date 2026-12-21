module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Frozen definition: partial sums of the series defining the periodic Gaussian free field

Source `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`, (1.3), lines 72–76:
`g_L = Law((2πL)^{-1/2} ∑_{n ∈ ℤ_L} g_n ⟨n⟩⁻¹ e^{inx})` with `ℤ_L = L⁻¹ℤ`.
-/

@[expose] public section

namespace InfiniteVolume

/-- The symmetric partial sum `x ↦ (2πL)^{-1/2} ∑_{|k| ≤ M} g_k ⟨k/L⟩⁻¹ e^{i(k/L)x}` of the
series (1.3) defining the `2πL`-periodic Gaussian free field (source lines 72–76). The
frequencies `n ∈ ℤ_L = L⁻¹ℤ` are written `n = k/L` with `k ∈ ℤ`, the coefficient `g_n` is
`g k`, and `⟨n⟩ = (1 + n²)^{1/2}` (forced by source line 865). -/
noncomputable def gffPartialSum (L : ℝ) (g : ℤ → ℂ) (M : ℕ) : C(ℝ, ℂ) where
  toFun x := (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      g k / (Real.sqrt (1 + ((k : ℝ) / L) ^ 2) : ℂ) *
        Complex.exp (Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * x)
  continuous_toFun := by fun_prop

end InfiniteVolume

end
