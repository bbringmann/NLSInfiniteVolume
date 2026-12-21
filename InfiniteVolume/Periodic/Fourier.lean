module

public import InfiniteVolume.LittlewoodPaley.Norms
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Fourier

Fourier modes and coefficients on `𝕋_L`: I2, SF1, Lemma 2.1 and §1.1 of
`docs/notes/periodic-flow-strichartz.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `e_{k/L}(x) = (2πL)^{-1/2} e^{i(k/L)x}` (§1.1; frequencies `n = k/L`, `k ∈ ℤ`). -/
noncomputable def mode (L : ℝ) (k : ℤ) : C(ℝ, ℂ) where
  toFun x := (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp ((((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop

/-- `e_{k/L}` as a bounded continuous function (the carrier `C(𝕋_L)` of `C`-representatives). -/
noncomputable def modeB (L : ℝ) (k : ℤ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (mode L k) (mode L k).continuous
    |(2 * Real.pi * L) ^ (-(1 / 2 : ℝ))| fun x ↦ by
      change ‖(((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I)‖ ≤ _
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The Fourier coefficient `𝓕_{k/L}(f) = ∫_0^{2πL} f(x) conj(e_{k/L}(x)) dx` (§1.1), for any
function (junk value `0` for non-integrable `f`). The only normalization used for the periodic flow
(I2). -/
noncomputable def coeff (L : ℝ) (k : ℤ) (f : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..2 * Real.pi * L, f x * starRingEnd ℂ (mode L k x)

/-- `𝒩_s(f) = (∑_n ⟨n⟩^{2s} |𝓕_n(f)|²)^{1/2} ∈ [0, ∞]` (§1.1), `⟨n⟩ = jp n`. -/
noncomputable def sobolevNorm (L s : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  (∑' k : ℤ, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) * ‖coeff L k f‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-- `‖f‖_{L²(0, 2πL)}`. -/
noncomputable def l2Norm (L : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  eLpNorm f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi * L)))

/-- `‖f‖_{L^∞}` as the pointwise supremum (equal to the essential supremum for continuous `f`). -/
noncomputable def supNorm (f : ℝ → ℂ) : ℝ≥0∞ := ⨆ x, ‖f x‖ₑ

/-- `S_N = {k : |k/L| < N}` (§1.1). -/
noncomputable def modes (L N : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌈N * L⌉) ⌈N * L⌉).filter fun k : ℤ ↦ |(k : ℝ) / L| < N

/-- Dyadic blocks `B_0 = S_1`, `B_j = S_{2^j} \ S_{2^{j-1}}` (§1.1). -/
noncomputable def blockModes (L : ℝ) : ℕ → Finset ℤ
  | 0 => modes L 1
  | j + 1 => modes L (2 ^ (j + 1)) \ modes L (2 ^ j)

/-- The trigonometric polynomial `∑_{k ∈ S} c_k e_{k/L}`. -/
noncomputable def synthB (L : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) : ℝ →ᵇ ℂ :=
  ∑ k ∈ S, c k • modeB L k

/-- `P_N φ = ∑_{k ∈ S_N} 𝓕_k(φ) e_k` on `C(ℝ, ℂ)` (§1.1). -/
noncomputable def proj (L N : ℝ) (φ : C(ℝ, ℂ)) : C(ℝ, ℂ) :=
  (synthB L (modes L N) fun k ↦ coeff L k φ).toContinuousMap

/-- `Δ_j φ = ∑_{k ∈ B_j} 𝓕_k(φ) e_k` on `C(ℝ, ℂ)` (§1.1, Lemma 7.2). -/
noncomputable def blockProj (L : ℝ) (j : ℕ) (φ : C(ℝ, ℂ)) : C(ℝ, ℂ) :=
  (synthB L (blockModes L j) fun k ↦ coeff L k φ).toContinuousMap

/-- The coefficient vector `𝓕(φ) = (𝓕_k(φ))_{k ∈ ℤ}` (§1.1). -/
noncomputable def coeffVec (L : ℝ) (φ : C(ℝ, ℂ)) : ℤ → ℂ := fun k ↦ coeff L k φ

theorem mem_modes (L N : ℝ) (hL : 0 < L) (k : ℤ) :
    k ∈ modes L N ↔ |(k : ℝ) / L| < N := by
  simp only [modes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, _⟩, h⟩
    exact h
  · intro h
    have habs := abs_lt.mp h
    have hlo : -(N * L) < (k : ℝ) := by
      calc
        -(N * L) = -N * L := by ring
        _ < (k : ℝ) := (lt_div_iff₀ hL).mp habs.1
    have hhi : (k : ℝ) < N * L := (div_lt_iff₀ hL).mp habs.2
    have hceil : N * L ≤ (⌈N * L⌉ : ℝ) := Int.le_ceil _
    have hleft : -((⌈N * L⌉ : ℝ)) < (k : ℝ) := by
      calc
        -((⌈N * L⌉ : ℝ)) ≤ -(N * L) := neg_le_neg hceil
        _ < (k : ℝ) := hlo
    have hright : (k : ℝ) ≤ (⌈N * L⌉ : ℝ) := (le_of_lt hhi).trans hceil
    exact ⟨⟨by exact_mod_cast le_of_lt hleft, by exact_mod_cast hright⟩, h⟩

/-- `d_N = #S_N ≤ 2NL + 1` (§1.1). -/
theorem card_modes_le (L N : ℝ) (hL : 0 < L) (hN : 0 < N) :
    ((modes L N).card : ℝ) ≤ 2 * N * L + 1 := by
  let q : ℤ := ⌈N * L⌉
  have hq : N * L ≤ (q : ℝ) := Int.le_ceil _
  have hsubset : modes L N ⊆ Finset.Icc (-q + 1) (q - 1) := by
    intro k hk
    rw [Finset.mem_Icc]
    have habs := abs_lt.mp ((mem_modes L N hL k).mp hk)
    have hlo : -(q : ℝ) < (k : ℝ) := by
      calc
        -(q : ℝ) ≤ -(N * L) := neg_le_neg hq
        _ = -N * L := by ring
        _ < (k : ℝ) := (lt_div_iff₀ hL).mp habs.1
    have hhi : (k : ℝ) < (q : ℝ) := by
      exact (div_lt_iff₀ hL).mp habs.2 |>.trans_le (by nlinarith [hq])
    have hloZ : -q < k := by exact_mod_cast hlo
    have hhiZ : k < q := by exact_mod_cast hhi
    constructor <;> omega
  have hqpos : 0 < q := by
    exact_mod_cast (lt_of_lt_of_le (mul_pos hN hL) hq)
  have hinterval : -q + 1 ≤ (q - 1) + 1 := by omega
  have hcard : ((Finset.Icc (-q + 1) (q - 1)).card : ℝ) = 2 * (q : ℝ) - 1 := by
    have hc := Int.card_Icc_of_le (-q + 1) (q - 1) hinterval
    norm_cast at hc ⊢
    omega
  have hq_lt : (q : ℝ) < N * L + 1 := by
    dsimp [q]
    exact Int.ceil_lt_add_one _
  have hbound : 2 * (q : ℝ) - 1 ≤ 2 * N * L + 1 := by nlinarith
  calc
    ((modes L N).card : ℝ) ≤ ((Finset.Icc (-q + 1) (q - 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    _ = 2 * (q : ℝ) - 1 := hcard
    _ ≤ 2 * N * L + 1 := hbound

/-- `#B_j ≤ 2^{j+1}(L + 1)` (§1.1). -/
theorem card_blockModes_le (L : ℝ) (hL : 0 < L) (j : ℕ) :
    ((blockModes L j).card : ℝ) ≤ 2 ^ (j + 1) * (L + 1) := by
  cases j with
  | zero =>
      have h := card_modes_le L 1 hL one_pos
      dsimp [blockModes]
      nlinarith
  | succ n =>
      have hsubset : blockModes L (n + 1) ⊆ modes L (2 ^ (n + 1)) := by
        intro k hk
        exact (Finset.mem_sdiff.mp hk).1
      have hN : 0 < (2 : ℝ) ^ (n + 1) := by positivity
      have h := card_modes_le L (2 ^ (n + 1)) hL hN
      have hc : ((blockModes L (n + 1)).card : ℝ) ≤
          ((modes L (2 ^ (n + 1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      let x : ℝ := 2 ^ (n + 1)
      have hx : 1 ≤ x := by
        dsimp [x]
        exact one_le_pow₀ (by norm_num)
      have h' : ((modes L (2 ^ (n + 1))).card : ℝ) ≤ 2 * x * L + 1 := by
        simpa [x] using h
      calc
        ((blockModes L (n + 1)).card : ℝ) ≤ ((modes L (2 ^ (n + 1))).card : ℝ) := hc
        _ ≤ 2 * x * L + 1 := h'
        _ ≤ 2 * x * (L + 1) := by nlinarith [hx]
        _ = 2 ^ (n + 1 + 1) * (L + 1) := by
          dsimp [x]
          rw [pow_succ]
          ring

/-- `S_{2^K} = ⋃_{j ≤ K} B_j`, a disjoint union. -/
theorem modes_pow_eq_biUnion (L : ℝ) (hL : 0 < L) (K : ℕ) :
    modes L (2 ^ K) = (Finset.range (K + 1)).biUnion (blockModes L) ∧
      Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) (blockModes L) := by
  have hmono (i j : ℕ) (hij : i ≤ j) :
      modes L ((2 : ℝ) ^ i) ⊆ modes L ((2 : ℝ) ^ j) := by
    intro k hk
    apply (mem_modes L _ hL k).2
    exact lt_of_lt_of_le ((mem_modes L _ hL k).1 hk) (by gcongr; norm_num)
  have hUnion (K : ℕ) :
      modes L ((2 : ℝ) ^ K) = (Finset.range (K + 1)).biUnion (blockModes L) := by
    induction K with
    | zero => simp [blockModes]
    | succ K ih =>
        have hrange : Finset.range (K + 1 + 1) =
            insert (K + 1) (Finset.range (K + 1)) := by
          ext n
          simp only [Finset.mem_range, Finset.mem_insert]
          omega
        have hsub : modes L ((2 : ℝ) ^ K) ⊆ modes L ((2 : ℝ) ^ (K + 1)) :=
          hmono K (K + 1) (by omega)
        have hsplit : modes L ((2 : ℝ) ^ (K + 1)) =
            modes L ((2 : ℝ) ^ K) ∪
              (modes L ((2 : ℝ) ^ (K + 1)) \ modes L ((2 : ℝ) ^ K)) :=
          (Finset.union_sdiff_of_subset hsub).symm
        calc
          modes L ((2 : ℝ) ^ (K + 1)) =
              modes L ((2 : ℝ) ^ K) ∪
                (modes L ((2 : ℝ) ^ (K + 1)) \ modes L ((2 : ℝ) ^ K)) := hsplit
          _ = blockModes L (K + 1) ∪ (Finset.range (K + 1)).biUnion (blockModes L) := by
            rw [← ih]
            simp [blockModes, Finset.union_comm]
          _ = (Finset.range (K + 1 + 1)).biUnion (blockModes L) := by
            rw [hrange, Finset.biUnion_insert]
  have hblock_subset (j : ℕ) : blockModes L j ⊆ modes L ((2 : ℝ) ^ j) := by
    cases j with
    | zero => simp [blockModes]
    | succ j => exact Finset.sdiff_subset
  have hdisjoint {i j : ℕ} (hij : i < j) :
      Disjoint (blockModes L i) (blockModes L j) := by
    cases j with
    | zero => omega
    | succ j =>
        apply Finset.disjoint_left.mpr
        intro k hki hkj
        have hki' : k ∈ modes L ((2 : ℝ) ^ i) := hblock_subset i hki
        have hsub : modes L ((2 : ℝ) ^ i) ⊆ modes L ((2 : ℝ) ^ j) :=
          hmono i j (by omega)
        have hkj' : k ∈ modes L ((2 : ℝ) ^ (j + 1)) \
            modes L ((2 : ℝ) ^ j) := by
          simpa only [blockModes] using hkj
        exact (Finset.mem_sdiff.mp hkj').2 (hsub hki')
  have hpair : Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) (blockModes L) := by
    rw [← Finset.pairwiseDisjoint_coe]
    rw [Set.pairwiseDisjoint_iff]
    intro i _ j _ hint
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hint with ⟨k, hk⟩
      have hki : k ∈ blockModes L i := by
        simpa only [Finset.mem_coe, Set.mem_inter_iff] using hk.1
      have hkj : k ∈ blockModes L j := by
        simpa only [Finset.mem_coe, Set.mem_inter_iff] using hk.2
      exact (Finset.disjoint_left.mp (hdisjoint hlt)) hki hkj
    · rcases hint with ⟨k, hk⟩
      have hki : k ∈ blockModes L i := by
        simpa only [Finset.mem_coe, Set.mem_inter_iff] using hk.1
      have hkj : k ∈ blockModes L j := by
        simpa only [Finset.mem_coe, Set.mem_inter_iff] using hk.2
      exact (Finset.disjoint_left.mp (disjoint_comm.mp (hdisjoint hgt))) hki hkj
  exact ⟨hUnion K, hpair⟩

theorem mem_blockModes (L : ℝ) (hL : 0 < L) (j : ℕ) (k : ℤ) (hj : 1 ≤ j) :
    k ∈ blockModes L j ↔
      (2 : ℝ) ^ (j - 1) ≤ |(k : ℝ) / L| ∧ |(k : ℝ) / L| < 2 ^ j := by
  cases j with
  | zero => omega
  | succ n =>
      rw [show n + 1 - 1 = n by omega]
      rw [blockModes, Finset.mem_sdiff, mem_modes L _ hL, mem_modes L _ hL]
      simp only [not_lt]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₂, h₁⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₂, h₁⟩

theorem periodic_mode (L : ℝ) (hL : 0 < L) (k : ℤ) :
    Function.Periodic (mode L k) (2 * Real.pi * L) := by
  intro x
  change (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((((k : ℝ) / L * (x + 2 * Real.pi * L) : ℝ) : ℂ) * Complex.I) =
    (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I)
  have hexp :
      ((((k : ℝ) / L * (x + 2 * Real.pi * L) : ℝ) : ℂ) * Complex.I) =
        ((((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [ne_of_gt hL]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
  simp

private theorem hasDerivAt_mode (L : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (mode L k) (Complex.I * ((k : ℝ) / L : ℂ) * mode L k x) x := by
  let a : ℝ := (k : ℝ) / L
  let g : ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (a • ContinuousLinearMap.id ℝ ℝ)
  have hlin : HasDerivAt (fun y : ℝ => ((a * y : ℝ) : ℂ)) (a : ℂ) x := by
    convert (ContinuousLinearMap.hasDerivAt g : HasDerivAt (⇑g) (g 1) x) using 1
    · ext y
      simp [g, Complex.ofRealCLM_apply]
    · simp [g, Complex.ofRealCLM_apply]
  have harg : HasDerivAt (fun y : ℝ => ((a * y : ℝ) : ℂ) * Complex.I)
      ((a : ℂ) * Complex.I) x := by
    convert hlin.mul_const Complex.I using 1
  have hexp := harg.cexp
  have hmode := hexp.const_mul (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  convert hmode using 1
  · ext y
    simp only [mode, ContinuousMap.coe_mk]
    congr 1
  · simp only [mode, ContinuousMap.coe_mk]
    rw [Complex.ofReal_div, Complex.ofReal_intCast]
    ring

theorem hasDerivAt_synthB (L : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (synthB L S c)
      (synthB L S (fun k ↦ Complex.I * ((k : ℝ) / L : ℝ) * c k) x) x := by
  simp only [synthB, FunLike.coe_sum, FunLike.coe_smul,
    modeB, BoundedContinuousFunction.coe_ofNormedAddCommGroup, sum_apply, smul_apply, smul_eq_mul]
  apply HasDerivAt.sum
  intro k hk
  have hm := hasDerivAt_mode L k x
  convert hm.const_mul (c k) using 1
  simp only [Complex.ofReal_div, Complex.ofReal_intCast]
  ring_nf

theorem periodic_synthB (L : ℝ) (hL : 0 < L) (S : Finset ℤ) (c : ℤ → ℂ) :
    Function.Periodic (synthB L S c) (2 * Real.pi * L) := by
  intro x
  simp only [synthB, sum_apply, smul_apply, modeB,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [periodic_mode L hL k x]

private theorem star_mode_fourier (L : ℝ) (k : ℤ) (x : ℝ) :
    starRingEnd ℂ (mode L k x) =
      (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        @fourier (2 * Real.pi * L) (-k) (x : AddCircle (2 * Real.pi * L)) := by
  rw [mode, ContinuousMap.coe_mk, fourier_coe_apply]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj]
  congr 1
  push_cast
  field_simp

private theorem mode_eq_fourier (L : ℝ) (k : ℤ) (x : ℝ) :
    mode L k x =
      (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        @fourier (2 * Real.pi * L) k (x : AddCircle (2 * Real.pi * L)) := by
  rw [mode, ContinuousMap.coe_mk, fourier_coe_apply]
  congr 1
  push_cast
  field_simp

private noncomputable def circleRep (L : ℝ) [Fact (0 < 2 * Real.pi * L)] (f : C(ℝ, ℂ))
    (hper : Function.Periodic f (2 * Real.pi * L)) : C(AddCircle (2 * Real.pi * L), ℂ) := by
  refine ⟨AddCircle.liftIoc (2 * Real.pi * L) 0 f, ?_⟩
  apply AddCircle.liftIoc_zero_continuous
  · simpa only [zero_add] using (hper 0).symm
  · exact f.continuous.continuousOn

private theorem circleRep_mode (L : ℝ) (hL : 0 < L)
    [Fact (0 < 2 * Real.pi * L)] (k : ℤ) :
    circleRep L (mode L k) (periodic_mode L hL k) =
      (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        (@fourier (2 * Real.pi * L) k) := by
  ext z
  obtain ⟨x, hx, hxz⟩ := AddCircle.eq_coe_Ioc z
  change AddCircle.liftIoc (2 * Real.pi * L) 0 (mode L k) z = _
  rw [← hxz, AddCircle.liftIoc_zero_coe_apply hx]
  simpa only [ContinuousMap.smul_apply, smul_eq_mul] using mode_eq_fourier L k x

private theorem fourierCoeff_fourier (L : ℝ) [Fact (0 < 2 * Real.pi * L)] (j k : ℤ) :
    fourierCoeff (@fourier (2 * Real.pi * L) k) j = if j = k then 1 else 0 := by
  rw [← fourierCoeff_toLp (T := 2 * Real.pi * L) (@fourier (2 * Real.pi * L) k) j]
  rw [← fourierBasis_repr (T := 2 * Real.pi * L) (fourierLp 2 k) j]
  have h := (orthonormal_iff_ite.mp (orthonormal_fourier (T := 2 * Real.pi * L))) j k
  simpa only [HilbertBasis.repr_apply_apply, coe_fourierBasis] using h

private theorem coeff_eq_sqrt_fourierCoeff (L : ℝ)
    [hTperiod : Fact (0 < 2 * Real.pi * L)] (k : ℤ)
    (f : C(ℝ, ℂ)) (hper : Function.Periodic f (2 * Real.pi * L)) :
    coeff L k f = Real.sqrt (2 * Real.pi * L) *
      fourierCoeff (circleRep L f hper) k := by
  let T : ℝ := 2 * Real.pi * L
  let J : ℂ := ∫ x in (0 : ℝ)..T, @fourier T (-k) (x : AddCircle T) * f x
  have hfc : fourierCoeff (circleRep L f hper) k = (1 / T) * J := by
    change fourierCoeff (AddCircle.liftIoc T 0 f) k = _
    rw [fourierCoeff_liftIoc_eq (f := f) k, fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one, J]
    rw [show 0 + T - 0 = T by ring]
  have hcoeff : coeff L k (f : ℝ → ℂ) =
      (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * J := by
    rw [coeff]
    calc
      (∫ x in (0 : ℝ)..2 * Real.pi * L, f x * starRingEnd ℂ (mode L k x)) =
          ∫ x in (0 : ℝ)..T,
            (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (@fourier T (-k) (x : AddCircle T) * f x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        change f x * starRingEnd ℂ (mode L k x) = _
        rw [star_mode_fourier]
        ring
      _ = (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * J := by
        rw [intervalIntegral.integral_const_mul]
  have hfac : Real.sqrt T * (1 / T) = T ^ (-(1 / 2 : ℝ)) := by
    simp only [Real.sqrt_eq_rpow, one_div]
    rw [← Real.rpow_neg_one T, ← Real.rpow_add hTperiod.out]
    congr 1
    ring
  calc
    coeff L k f = ((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * J := by
      simpa only [T] using hcoeff
    _ = ((Real.sqrt T * (1 / T) : ℝ) : ℂ) * J := by rw [hfac]
    _ = (Real.sqrt T : ℂ) * ((1 / T : ℝ) : ℂ) * J := by norm_cast
    _ = Real.sqrt T * ((1 / T) * J) := by
      push_cast
      ring
    _ = Real.sqrt T * fourierCoeff (circleRep L f hper) k := by rw [hfc]
    _ = _ := by rfl

theorem coeff_mode (L : ℝ) (hL : 0 < L) (j k : ℤ) :
    coeff L j (mode L k) = if j = k then 1 else 0 := by
  have hT : 0 < 2 * Real.pi * L :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) hL
  let hTfact : Fact (0 < 2 * Real.pi * L) := ⟨hT⟩
  have hfac : Real.sqrt (2 * Real.pi * L) *
      ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT]
    norm_num
  rw [@coeff_eq_sqrt_fourierCoeff L hTfact j (mode L k) (periodic_mode L hL k)]
  rw [@circleRep_mode L hL hTfact k]
  change Real.sqrt (2 * Real.pi * L) *
    fourierCoeff (fun x => (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (@fourier (2 * Real.pi * L) k x)) j = _
  rw [@fourierCoeff.const_mul (2 * Real.pi * L) hTfact
    (@fourier (2 * Real.pi * L) k)
    (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) j]
  rw [@fourierCoeff_fourier L hTfact j k]
  by_cases hjk : j = k
  · rw [ite_eq_left hjk]
    simp only [mul_one]
    exact_mod_cast hfac
  · rw [ite_eq_right hjk]
    simp only [mul_zero]

theorem coeff_add (L : ℝ) (k : ℤ) (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    coeff L k (f + g) = coeff L k f + coeff L k g := by
  rw [coeff, coeff, coeff]
  simp only [Pi.add_apply, add_mul]
  apply intervalIntegral.integral_add
  · have hm : Continuous fun x => starRingEnd ℂ (mode L k x) := by fun_prop
    exact (hf.mul hm).intervalIntegrable _ _
  · have hm : Continuous fun x => starRingEnd ℂ (mode L k x) := by fun_prop
    exact (hg.mul hm).intervalIntegrable _ _

theorem coeff_const_smul (L : ℝ) (k : ℤ) (c : ℂ) (f : ℝ → ℂ) :
    coeff L k (c • f) = c * coeff L k f := by
  rw [coeff, coeff]
  calc
    (∫ x in (0 : ℝ)..2 * Real.pi * L, (c • f) x * starRingEnd ℂ (mode L k x)) =
        ∫ x in (0 : ℝ)..2 * Real.pi * L, c * (f x * starRingEnd ℂ (mode L k x)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    _ = c * ∫ x in (0 : ℝ)..2 * Real.pi * L,
        f x * starRingEnd ℂ (mode L k x) := intervalIntegral.integral_const_mul _ _

private theorem coeff_finset_sum (L : ℝ) (k : ℤ) (S : Finset ℤ) (f : ℤ → ℝ → ℂ)
    (hf : ∀ i, Continuous (f i)) :
    coeff L k (∑ i ∈ S, f i) = ∑ i ∈ S, coeff L k (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [coeff]
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [coeff_add]
    · rw [ih]
    · exact hf a
    · convert continuous_finsetSum S (fun i _ => hf i) using 1
      ext x
      exact Finset.sum_apply x S f

theorem coeff_synthB (L : ℝ) (hL : 0 < L) (S : Finset ℤ) (c : ℤ → ℂ) (j : ℤ) :
    coeff L j (synthB L S c) = if j ∈ S then c j else 0 := by
  simp only [synthB, FunLike.coe_sum, FunLike.coe_smul, modeB,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  rw [coeff_finset_sum L j S (fun k => c k • mode L k) (fun k => by fun_prop)]
  simp_rw [coeff_const_smul]
  simp_rw [coeff_mode L hL]
  classical
  simp

theorem continuous_coeff (L : ℝ) (k : ℤ) :
    Continuous fun φ : C(ℝ, ℂ) ↦ coeff L k φ := by
  unfold coeff
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun φ : C(ℝ, ℂ) => fun x : ℝ => φ x * starRingEnd ℂ (mode L k x))
    (by fun_prop) 0 (2 * Real.pi * L)

theorem continuous_coeffVec (L : ℝ) : Continuous (coeffVec L) := by
  change Continuous (fun φ : C(ℝ, ℂ) => fun k : ℤ => coeff L k φ)
  exact continuous_pi fun k => continuous_coeff L k

theorem continuous_proj (L N : ℝ) : Continuous (proj L N) := by
  have hEq : proj L N = fun φ : C(ℝ, ℂ) =>
      ∑ k ∈ modes L N, coeff L k φ • mode L k := by
    funext φ
    ext x
    simp [proj, synthB, modeB, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      sum_apply, smul_apply]
  exact hEq ▸ continuous_finsetSum (modes L N) fun k _ =>
    (continuous_coeff L k).smul continuous_const

theorem continuous_blockProj (L : ℝ) (j : ℕ) : Continuous (blockProj L j) := by
  have hEq : blockProj L j = fun φ : C(ℝ, ℂ) =>
      ∑ k ∈ blockModes L j, coeff L k φ • mode L k := by
    funext φ
    ext x
    simp [blockProj, synthB, modeB, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      sum_apply, smul_apply]
  exact hEq ▸ continuous_finsetSum (blockModes L j) fun k _ =>
    (continuous_coeff L k).smul continuous_const

/-- Lemma 2.1(c): translation multiplies the coefficients by the corresponding phase. -/
theorem coeff_comp_add (L : ℝ) (hL : 0 < L) (f : ℝ → ℂ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi * L)) (h : ℝ) (k : ℤ) :
    coeff L k (fun x ↦ f (x + h)) =
      Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) * coeff L k f := by
  have _hcont : Continuous f := hf
  let T : ℝ := 2 * Real.pi * L
  let ζ : ℂ := Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I)
  have harg (x : ℝ) :
      ((((k : ℝ) / L * (x + h) : ℝ) : ℂ) * Complex.I) =
        ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) +
          ((((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  have hmode (x : ℝ) : mode L k (x + h) = ζ * mode L k x := by
    rw [mode, ContinuousMap.coe_mk, harg, Complex.exp_add]
    dsimp [ζ]
    ring
  have hζnorm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ : ζ * starRingEnd ℂ ζ = 1 := by
    calc
      ζ * starRingEnd ℂ ζ = ‖ζ‖ ^ 2 := by
        exact Complex.mul_conj' ζ
      _ = 1 := by rw [hζnorm]; norm_num
  have hstar (x : ℝ) :
      starRingEnd ℂ (mode L k (x - h)) = ζ * starRingEnd ℂ (mode L k x) := by
    have hm := congrArg (starRingEnd ℂ) (hmode (x - h))
    have hm' : starRingEnd ℂ (mode L k x) =
        starRingEnd ℂ ζ * starRingEnd ℂ (mode L k (x - h)) := by
      simpa only [sub_add_cancel, map_mul] using hm
    calc
      starRingEnd ℂ (mode L k (x - h)) =
          (ζ * starRingEnd ℂ ζ) * starRingEnd ℂ (mode L k (x - h)) := by rw [hζ]; simp
      _ = ζ * (starRingEnd ℂ ζ * starRingEnd ℂ (mode L k (x - h))) := by ring
      _ = ζ * starRingEnd ℂ (mode L k x) := by rw [← hm']
  have hp : Function.Periodic (fun x : ℝ => f x * starRingEnd ℂ (mode L k x)) T := by
    intro x
    dsimp [T]
    rw [hper x, periodic_mode L hL k x]
  rw [coeff, coeff]
  change (∫ x in (0 : ℝ)..T, f (x + h) * starRingEnd ℂ (mode L k x)) =
    ζ * ∫ x in (0 : ℝ)..T, f x * starRingEnd ℂ (mode L k x)
  calc
    (∫ x in (0 : ℝ)..T, f (x + h) * starRingEnd ℂ (mode L k x)) =
        ∫ x in (0 : ℝ)..T,
          (fun y : ℝ => f y * starRingEnd ℂ (mode L k (y - h))) (x + h) := by
      congr 1
      funext x
      simp only [add_sub_cancel_right]
    _ = ∫ x in h..h + T, f x * starRingEnd ℂ (mode L k (x - h)) := by
      convert (intervalIntegral.integral_comp_add_right
        (f := fun y : ℝ => f y * starRingEnd ℂ (mode L k (y - h))) h) using 1
      simp only [add_zero, add_comm]
    _ =
        ∫ x in h..h + T, ζ * (f x * starRingEnd ℂ (mode L k x)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      change f x * starRingEnd ℂ (mode L k (x - h)) =
        ζ * (f x * starRingEnd ℂ (mode L k x))
      rw [hstar x]
      ring
    _ = ζ * ∫ x in h..h + T, f x * starRingEnd ℂ (mode L k x) :=
      intervalIntegral.integral_const_mul _ _
    _ = ζ * ∫ x in (0 : ℝ)..T, f x * starRingEnd ℂ (mode L k x) := by
      rw [hp.intervalIntegral_add_eq h 0]
      simp only [zero_add]

theorem lowerSemicontinuous_sobolevNorm (L s : ℝ) :
    LowerSemicontinuous fun φ : C(ℝ, ℂ) ↦ sobolevNorm L s φ := by
  change LowerSemicontinuous fun φ : C(ℝ, ℂ) =>
    (∑' k : ℤ, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) *
      ‖coeff L k φ‖ₑ ^ 2) ^ (1 / 2 : ℝ)
  apply ENNReal.continuous_rpow_const.comp_lowerSemicontinuous
  · apply lowerSemicontinuous_tsum
    intro k
    let w : ℝ := jp ((k : ℝ) / L) ^ (2 * s)
    have hw : 0 ≤ w := by
      dsimp [w]
      exact Real.rpow_nonneg (by unfold jp; positivity) _
    have heq : (fun φ : C(ℝ, ℂ) => ENNReal.ofReal w * ‖coeff L k φ‖ₑ ^ 2) =
        fun φ : C(ℝ, ℂ) => ENNReal.ofReal (w * ‖coeff L k φ‖ ^ 2) := by
      funext φ
      calc
        ENNReal.ofReal w * ‖coeff L k φ‖ₑ ^ 2 =
            ENNReal.ofReal w * (ENNReal.ofReal ‖coeff L k φ‖) ^ 2 := by
              rw [← ofReal_norm (coeff L k φ)]
        _ = ENNReal.ofReal w * ENNReal.ofReal (‖coeff L k φ‖ ^ 2) := by
              rw [ENNReal.ofReal_pow (norm_nonneg _) 2]
        _ = ENNReal.ofReal (w * ‖coeff L k φ‖ ^ 2) := by
              rw [ENNReal.ofReal_mul hw]
    have hc : Continuous fun φ : C(ℝ, ℂ) =>
        ENNReal.ofReal (w * ‖coeff L k φ‖ ^ 2) :=
      ENNReal.continuous_ofReal.comp
        (continuous_const.mul ((continuous_norm.comp (continuous_coeff L k)).pow 2))
    exact heq ▸ hc.lowerSemicontinuous
  · intro a b hab
    exact ENNReal.rpow_le_rpow hab (by norm_num)

theorem measurable_sobolevNorm (L s : ℝ) :
    Measurable fun φ : C(ℝ, ℂ) ↦ sobolevNorm L s φ := by
  exact (lowerSemicontinuous_sobolevNorm L s).measurable

theorem hasSum_norm_coeff_sq (L : ℝ) (hL : 0 < L) (f : ℝ → ℂ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi * L)) :
    HasSum (fun k ↦ ‖coeff L k f‖ ^ 2)
      (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖f x‖ ^ 2) := by
  let T : ℝ := 2 * Real.pi * L
  have hT : 0 < T := by dsimp [T]; positivity
  have hTf : Fact (0 < T) := ⟨hT⟩
  let fC : C(ℝ, ℂ) := ⟨f, hf⟩
  have hperC : Function.Periodic (fC : ℝ → ℂ) T := hper
  let g : C(AddCircle T, ℂ) := @circleRep L hTf fC hperC
  let μ : Measure (AddCircle T) := @AddCircle.haarAddCircle T hTf
  let glp : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ g
  have hcoeff (k : ℤ) : coeff L k f = Real.sqrt T * fourierCoeff g k := by
    simpa only [T, fC, g, ContinuousMap.coe_mk] using
      (coeff_eq_sqrt_fourierCoeff L k fC hperC)
  have hterm (k : ℤ) : ‖coeff L k f‖ ^ 2 = T * ‖fourierCoeff g k‖ ^ 2 := by
    rw [hcoeff k]
    have hsqrt : ‖(Real.sqrt T : ℂ)‖ ^ 2 = T := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hT.le]
    rw [norm_mul, mul_pow, hsqrt]
  have hnorm : ∫ z : AddCircle T, ‖(glp : AddCircle T → ℂ) z‖ ^ 2 ∂AddCircle.haarAddCircle =
      T⁻¹ * ∫ x in (0 : ℝ)..T, ‖f x‖ ^ 2 := by
    calc
      (∫ z : AddCircle T, ‖(glp : AddCircle T → ℂ) z‖ ^ 2 ∂μ) =
          ∫ z : AddCircle T, ‖g z‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) g] with z hz
        rw [hz]
      _ = T⁻¹ • ∫ z : AddCircle T, ‖g z‖ ^ 2 := by
        dsimp [μ]
        simpa only [smul_eq_mul] using
          (@AddCircle.integral_haarAddCircle T hTf ℝ _ _
            (fun z : AddCircle T => ‖g z‖ ^ 2))
      _ = T⁻¹ * ∫ x in (0 : ℝ)..T, ‖f x‖ ^ 2 := by
        rw [smul_eq_mul]
        congr 1
        rw [show (fun z : AddCircle T => ‖g z‖ ^ 2) =
            AddCircle.liftIoc T 0 (fun x : ℝ => ‖f x‖ ^ 2) by
          funext z
          dsimp [g, circleRep, fC]
          exact (AddCircle.liftIoc_comp_apply
            (f := fun x : ℝ => f x) (g := fun z : ℂ => ‖z‖ ^ 2) (a := 0) (x := z)).symm]
        rw [AddCircle.integral_liftIoc_eq_intervalIntegral]
        simp only [zero_add]
  have hpar := @hasSum_sq_fourierCoeff T hTf glp
  change HasSum (fun k : ℤ =>
    ‖fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g) k‖ ^ 2) _ at hpar
  simp_rw [fourierCoeff_toLp] at hpar
  have hscaled := hpar.mul_left T
  have hscaled' : HasSum (fun k : ℤ => ‖coeff L k f‖ ^ 2)
      (T * ∫ z : AddCircle T, ‖(glp : AddCircle T → ℂ) z‖ ^ 2
        ∂AddCircle.haarAddCircle) := by
    convert hscaled using 1
    · ext k
      exact hterm k
  rw [hnorm] at hscaled'
  have hcancel : T * (T⁻¹ * ∫ x in (0 : ℝ)..T, ‖f x‖ ^ 2) =
      ∫ x in (0 : ℝ)..T, ‖f x‖ ^ 2 := by
    field_simp [hT.ne']
  convert hscaled' using 1
  · simpa only [T] using hcancel.symm

private theorem complex_polarization (a b : ℂ) :
    a * starRingEnd ℂ b =
      (1 / 4 : ℂ) * (((‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * ((1 / 4 : ℂ) *
          (((‖a + Complex.I * b‖ ^ 2 - ‖a - Complex.I * b‖ ^ 2 : ℝ) : ℂ))) := by
  have hA : ‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 = 4 * (a * starRingEnd ℂ b).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_add, Complex.normSq_sub]
    ring
  have hB : ‖a + Complex.I * b‖ ^ 2 - ‖a - Complex.I * b‖ ^ 2 =
      4 * (a * starRingEnd ℂ b).im := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_add, Complex.normSq_sub]
    have hs : starRingEnd ℂ (Complex.I * b) = -Complex.I * starRingEnd ℂ b := by simp
    rw [hs]
    have hc (z : ℂ) : (z * (-Complex.I)).re = z.im := by
      rw [show z * (-Complex.I) = -(z * Complex.I) by ring, Complex.neg_re, Complex.mul_I_re]
      ring
    have hcross : (a * (-Complex.I * starRingEnd ℂ b)).re =
        (a * starRingEnd ℂ b).im := by
      rw [show a * (-Complex.I * starRingEnd ℂ b) =
        (a * starRingEnd ℂ b) * (-Complex.I) by ring]
      exact hc _
    rw [hcross]
    ring
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hA, hB]

theorem hasSum_coeff_mul_conj (L : ℝ) (hL : 0 < L) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) (hfper : Function.Periodic f (2 * Real.pi * L))
    (hgper : Function.Periodic g (2 * Real.pi * L)) :
    HasSum (fun k ↦ coeff L k f * starRingEnd ℂ (coeff L k g))
      (∫ x in (0 : ℝ)..2 * Real.pi * L, f x * starRingEnd ℂ (g x)) := by
  let F : ℝ → ℂ := f + g
  let G : ℝ → ℂ := f - g
  let H : ℝ → ℂ := f + Complex.I • g
  let J : ℝ → ℂ := f - Complex.I • g
  have hF : Continuous F := by dsimp [F]; exact hf.add hg
  have hG : Continuous G := by dsimp [G]; exact hf.sub hg
  have hH : Continuous H := by
    dsimp [H]
    exact hf.add (continuous_const.smul hg)
  have hJ : Continuous J := by
    dsimp [J]
    exact hf.sub (continuous_const.smul hg)
  have hpF : Function.Periodic F (2 * Real.pi * L) := by
    intro x
    dsimp [F]
    rw [hfper x, hgper x]
  have hpG : Function.Periodic G (2 * Real.pi * L) := by
    intro x
    dsimp [G]
    rw [hfper x, hgper x]
  have hpH : Function.Periodic H (2 * Real.pi * L) := by
    intro x
    dsimp [H]
    rw [hfper x, hgper x]
  have hpJ : Function.Periodic J (2 * Real.pi * L) := by
    intro x
    dsimp [J]
    rw [hfper x, hgper x]
  let A : ℤ → ℝ := fun k =>
    ‖coeff L k F‖ ^ 2 - ‖coeff L k G‖ ^ 2
  let B : ℤ → ℝ := fun k =>
    ‖coeff L k H‖ ^ 2 - ‖coeff L k J‖ ^ 2
  have hA : HasSum A
      ((∫ x in (0 : ℝ)..2 * Real.pi * L, ‖F x‖ ^ 2) -
        ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖G x‖ ^ 2) := by
    simpa only [A] using
      (hasSum_norm_coeff_sq L hL F hF hpF).sub (hasSum_norm_coeff_sq L hL G hG hpG)
  have hB : HasSum B
      ((∫ x in (0 : ℝ)..2 * Real.pi * L, ‖H x‖ ^ 2) -
        ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖J x‖ ^ 2) := by
    simpa only [B] using
      (hasSum_norm_coeff_sq L hL H hH hpH).sub (hasSum_norm_coeff_sq L hL J hJ hpJ)
  have hsum : HasSum (fun k =>
      (1 / 4 : ℂ) * ((A k : ℝ) : ℂ) +
        Complex.I * ((1 / 4 : ℂ) * ((B k : ℝ) : ℂ)))
      ((1 / 4 : ℂ) *
          (((∫ x in (0 : ℝ)..2 * Real.pi * L, ‖F x‖ ^ 2) -
            ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖G x‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((1 / 4 : ℂ) *
          (((∫ x in (0 : ℝ)..2 * Real.pi * L, ‖H x‖ ^ 2) -
            ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖J x‖ ^ 2 : ℝ) : ℂ))) := by
    have hAc := Complex.ofRealCLM.hasSum hA
    have hBc := Complex.ofRealCLM.hasSum hB
    simpa only [smul_eq_mul, Complex.ofRealCLM_apply] using
      (HasSum.const_smul (1 / 4 : ℂ) hAc).add
        (HasSum.const_smul Complex.I (HasSum.const_smul (1 / 4 : ℂ) hBc))
  have hInt : ∫ x in (0 : ℝ)..2 * Real.pi * L, f x * starRingEnd ℂ (g x) =
      (1 / 4 : ℂ) *
          (((∫ x in (0 : ℝ)..2 * Real.pi * L, ‖F x‖ ^ 2) -
            ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖G x‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((1 / 4 : ℂ) *
          (((∫ x in (0 : ℝ)..2 * Real.pi * L, ‖H x‖ ^ 2) -
            ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖J x‖ ^ 2 : ℝ) : ℂ)) := by
    let A' : ℝ → ℝ := fun x => ‖F x‖ ^ 2 - ‖G x‖ ^ 2
    let B' : ℝ → ℝ := fun x => ‖H x‖ ^ 2 - ‖J x‖ ^ 2
    let CA : ℝ → ℂ := fun x => (1 / 4 : ℂ) * ((A' x : ℝ) : ℂ)
    let CB : ℝ → ℂ := fun x => Complex.I * ((1 / 4 : ℂ) * ((B' x : ℝ) : ℂ))
    have hA' : Continuous A' := by fun_prop
    have hB' : Continuous B' := by fun_prop
    have hCA : Continuous CA := by fun_prop
    have hCB : Continuous CB := by fun_prop
    have hpoint (x : ℝ) : f x * starRingEnd ℂ (g x) =
        (1 / 4 : ℂ) * ((A' x : ℝ) : ℂ) +
          Complex.I * ((1 / 4 : ℂ) * ((B' x : ℝ) : ℂ)) := by
      dsimp [A', B', F, G, H, J]
      exact complex_polarization (f x) (g x)
    have hsubF : (∫ x in (0 : ℝ)..2 * Real.pi * L,
        ‖F x‖ ^ 2 - ‖G x‖ ^ 2) =
        (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖F x‖ ^ 2) -
          ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖G x‖ ^ 2 := by
      exact intervalIntegral.integral_sub
        ((hF.norm.pow 2).intervalIntegrable _ _)
        ((hG.norm.pow 2).intervalIntegrable _ _)
    have hsubH : (∫ x in (0 : ℝ)..2 * Real.pi * L,
        ‖H x‖ ^ 2 - ‖J x‖ ^ 2) =
        (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖H x‖ ^ 2) -
          ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖J x‖ ^ 2 := by
      exact intervalIntegral.integral_sub
        ((hH.norm.pow 2).intervalIntegrable _ _)
        ((hJ.norm.pow 2).intervalIntegrable _ _)
    calc
      (∫ x in (0 : ℝ)..2 * Real.pi * L, f x * starRingEnd ℂ (g x)) =
          ∫ x in (0 : ℝ)..2 * Real.pi * L, CA x + CB x := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hpoint x
      _ = (1 / 4 : ℂ) *
            (((∫ x in (0 : ℝ)..2 * Real.pi * L, A' x) : ℝ) : ℂ) +
          Complex.I * ((1 / 4 : ℂ) *
            (((∫ x in (0 : ℝ)..2 * Real.pi * L, B' x) : ℝ) : ℂ)) := by
        rw [intervalIntegral.integral_add (hCA.intervalIntegrable _ _) (hCB.intervalIntegrable _ _)]
        simp only [CA, CB, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      _ = _ := by
        rw [hsubF, hsubH]
  have hpoint (k : ℤ) : coeff L k f * starRingEnd ℂ (coeff L k g) =
      (1 / 4 : ℂ) * ((A k : ℝ) : ℂ) +
        Complex.I * ((1 / 4 : ℂ) * ((B k : ℝ) : ℂ)) := by
    have hfg : coeff L k F = coeff L k f + coeff L k g := by
      dsimp [F]
      exact coeff_add L k f g hf hg
    have hsub : coeff L k G = coeff L k f - coeff L k g := by
      dsimp [G]
      have hneg : coeff L k (-g) = -coeff L k g := by
        rw [show -g = (-1 : ℂ) • g by
          ext x
          change -(g x) = (-1 : ℂ) * g x
          ring]
        rw [coeff_const_smul]
        ring
      rw [sub_eq_add_neg, coeff_add L k f (-g) hf hg.neg, hneg]
      simp only [sub_eq_add_neg]
    have hfi : coeff L k H = coeff L k f + Complex.I * coeff L k g := by
      dsimp [H]
      rw [coeff_add L k f (Complex.I • g) hf (continuous_const.smul hg),
        coeff_const_smul L k Complex.I g]
    have hmi : coeff L k J = coeff L k f - Complex.I * coeff L k g := by
      dsimp [J]
      rw [show f - Complex.I • g = f + (-Complex.I) • g by
        ext x
        change f x - Complex.I * g x = f x + (-Complex.I) * g x
        ring]
      rw [coeff_add L k f ((-Complex.I) • g) hf (continuous_const.smul hg),
        coeff_const_smul L k (-Complex.I) g]
      ring
    simp only [A, B]
    rw [hfg, hsub, hfi, hmi]
    exact complex_polarization (coeff L k f) (coeff L k g)
  have hseq : (fun k : ℤ => coeff L k f * starRingEnd ℂ (coeff L k g)) =
      (fun k => (1 / 4 : ℂ) * ((A k : ℝ) : ℂ) +
        Complex.I * ((1 / 4 : ℂ) * ((B k : ℝ) : ℂ))) := by
    funext k
    exact hpoint k
  rw [hseq, hInt]
  exact hsum

/-- SF1, uniqueness: continuous periodic functions with the same coefficients are equal. -/
theorem eq_of_coeff_eq (L : ℝ) (hL : 0 < L) (f g : ℝ → ℂ) (hf : Continuous f)
    (hg : Continuous g) (hfper : Function.Periodic f (2 * Real.pi * L))
    (hgper : Function.Periodic g (2 * Real.pi * L)) (h : ∀ k, coeff L k f = coeff L k g) :
    f = g := by
  let T : ℝ := 2 * Real.pi * L
  have hT : 0 < T := by dsimp [T]; positivity
  let hTf : Fact (0 < T) := ⟨hT⟩
  let fC : C(ℝ, ℂ) := ⟨f, hf⟩
  let gC : C(ℝ, ℂ) := ⟨g, hg⟩
  have hfperC : Function.Periodic (fC : ℝ → ℂ) T := by
    simpa [T, fC, ContinuousMap.coe_mk] using hfper
  have hgperC : Function.Periodic (gC : ℝ → ℂ) T := by
    simpa [T, gC, ContinuousMap.coe_mk] using hgper
  let fRep : C(AddCircle T, ℂ) := @circleRep L hTf fC hfperC
  let gRep : C(AddCircle T, ℂ) := @circleRep L hTf gC hgperC
  let μ : Measure (AddCircle T) := @AddCircle.haarAddCircle T hTf
  let fLp : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ fRep
  let gLp : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ gRep
  have hfc (k : ℤ) : fourierCoeff fRep k = fourierCoeff gRep k := by
    have hcoeff : coeff L k fC = coeff L k gC := by
      simpa [fC, gC] using h k
    have hleft := @coeff_eq_sqrt_fourierCoeff L hTf k fC hfperC
    have hright := @coeff_eq_sqrt_fourierCoeff L hTf k gC hgperC
    rw [hleft, hright] at hcoeff
    have hsqrt : Real.sqrt T ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hT)
    exact mul_left_cancel₀ (show (Real.sqrt T : ℂ) ≠ 0 by exact_mod_cast hsqrt) hcoeff
  have hLp : fLp = gLp := by
    apply (@fourierBasis T hTf).repr.injective
    ext k
    rw [@fourierBasis_repr T hTf fLp k, @fourierBasis_repr T hTf gLp k,
      @fourierCoeff_toLp T hTf fRep k, @fourierCoeff_toLp T hTf gRep k]
    exact hfc k
  have hRep : fRep = gRep :=
    (ContinuousMap.toLp_inj (p := 2) (μ := μ) (𝕜 := ℂ)).mp hLp
  have hC : fC = gC := by
    ext x
    obtain ⟨y, hy, hxy⟩ := AddCircle.eq_coe_Ioc (x : AddCircle T)
    have hfgY : f y = g y := by
      have heval := congrArg (fun q : C(AddCircle T, ℂ) => q (y : AddCircle T)) hRep
      change AddCircle.liftIoc T 0 (fC : ℝ → ℂ) (y : AddCircle T) =
        AddCircle.liftIoc T 0 (gC : ℝ → ℂ) (y : AddCircle T) at heval
      rw [AddCircle.liftIoc_zero_coe_apply hy] at heval
      rw [AddCircle.liftIoc_zero_coe_apply hy] at heval
      simpa only [fC, gC, ContinuousMap.coe_mk] using heval
    have hzero : ((x - y : ℝ) : AddCircle T) = 0 := by
      change (x : AddCircle T) - (y : AddCircle T) = 0
      exact sub_eq_zero.mpr hxy.symm
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := T) (x := x - y)).mp hzero
    have hxyReal : x = y + n • T := by linarith
    have hfx : f x = f y := by
      rw [hxyReal]
      simpa [T] using (hfper.zsmul n y)
    have hgx : g x = g y := by
      rw [hxyReal]
      simpa [T] using (hgper.zsmul n y)
    exact hfx.trans (hfgY.trans hgx.symm)
  have hfun : (fC : ℝ → ℂ) = gC := congrArg DFunLike.coe hC
  simpa only [fC, gC, ContinuousMap.coe_mk] using hfun

private theorem l2Norm_eq_integral_pow (L : ℝ) (hL : 0 < L) (f : ℝ → ℂ)
    (hf : Continuous f) :
    l2Norm L f = ENNReal.ofReal
      ((∫ x in (0 : ℝ)..2 * Real.pi * L, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  let T : ℝ := 2 * Real.pi * L
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hT : 0 < T := by dsimp [T]; positivity
  have hbdd : BddAbove ((fun x : ℝ => ‖f x‖) '' Set.Icc 0 T) :=
    isCompact_Icc.bddAbove_image hf.norm.continuousOn
  obtain ⟨C, hC⟩ := hbdd
  have hμle : μ ≤ volume := by
    change volume.restrict (Set.Ioc 0 T) ≤ volume
    exact Measure.restrict_le_self
  have hmeas : AEStronglyMeasurable f μ := hf.aestronglyMeasurable.mono_measure hμle
  have hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [] with x hx
    apply hC
    exact ⟨x, ⟨le_of_lt hx.1, hx.2⟩, rfl⟩
  have hfmem : MemLp f 2 μ := MemLp.of_bound hmeas C hbound
  change eLpNorm f 2 μ = _
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hfmem]
  norm_num only [ENNReal.toReal_ofNat, one_div]
  rw [intervalIntegral.integral_of_le hT.le]
  simp only [μ]
  apply congrArg ENNReal.ofReal
  apply congrArg (fun q : ℝ => q ^ (1 / 2 : ℝ))
  apply integral_congr_ae
  filter_upwards [] with x
  norm_num [Real.rpow_natCast]

/-- At regularity zero, the Sobolev norm is the `L²` norm. -/
theorem sobolevNorm_zero_eq_l2Norm (L : ℝ) (hL : 0 < L) (f : ℝ → ℂ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi * L)) : sobolevNorm L 0 f = l2Norm L f := by
  have hparse := hasSum_norm_coeff_sq L hL f hf hper
  have hsum : (∑' k : ℤ, ‖coeff L k f‖ₑ ^ 2) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖f x‖ ^ 2) := by
    have hterm (k : ℤ) : ‖coeff L k f‖ₑ ^ 2 =
        ENNReal.ofReal (‖coeff L k f‖ ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    calc
      (∑' k : ℤ, ‖coeff L k f‖ₑ ^ 2) =
          ∑' k : ℤ, ENNReal.ofReal (‖coeff L k f‖ ^ 2) := by
        congr 1
        funext k
        exact hterm k
      _ = ENNReal.ofReal (∑' k : ℤ, ‖coeff L k f‖ ^ 2) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hparse.summable).symm
      _ = ENNReal.ofReal (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖f x‖ ^ 2) := by
        rw [hparse.tsum_eq]
  rw [sobolevNorm]
  simp only [mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [hsum, l2Norm_eq_integral_pow L hL f hf]
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖f x‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by positivity) (fun x => sq_nonneg _)
  rw [← ENNReal.ofReal_rpow_of_nonneg hnonneg (by norm_num)]

/-- Bessel for one coefficient (Cauchy–Schwarz). -/
theorem enorm_coeff_le_l2Norm (L : ℝ) (hL : 0 < L) (f : ℝ → ℂ) (hf : Continuous f) (k : ℤ) :
    ‖coeff L k f‖ₑ ≤ l2Norm L f := by
  let T : ℝ := 2 * Real.pi * L
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hT : 0 < T := by dsimp [T]; positivity
  have hbdd : BddAbove ((fun x : ℝ => ‖f x‖) '' Set.Icc 0 T) :=
    isCompact_Icc.bddAbove_image hf.norm.continuousOn
  obtain ⟨C, hC⟩ := hbdd
  have hμle : μ ≤ volume := by
    change volume.restrict (Set.Ioc 0 T) ≤ volume
    exact Measure.restrict_le_self
  have hmeas : AEStronglyMeasurable f μ := hf.aestronglyMeasurable.mono_measure hμle
  have hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [] with x hx
    apply hC
    exact ⟨x, ⟨le_of_lt hx.1, hx.2⟩, rfl⟩
  have hfmem : MemLp f 2 μ := MemLp.of_bound hmeas C hbound
  have hnormMem : MemLp (fun x : ℝ => ‖f x‖) 2 μ := hfmem.norm
  have hmodeNorm (x : ℝ) : ‖mode L k x‖ = T ^ (-(1 / 2 : ℝ)) := by
    change ‖((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I)‖ = _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hT.le _)]
  have hmodePower : T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hT]
    norm_num
  have hconst : (∫ x, (1 : ℝ) ∂μ) = T := by
    simp [μ, hT.le]
  have hcs : (∫ x, ‖f x‖ ∂μ) ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := by
    have hnormMem' : MemLp (fun x : ℝ => ‖f x‖) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa using hnormMem
    have honeMem' : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ)
    have h := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      (p := 2) (q := 2)
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
      hnormMem' honeMem'
    have h' : (∫ x, ‖f x‖ ∂μ) ≤
        (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫ x, (1 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      simpa [Real.rpow_natCast] using h
    simpa only [hconst] using h'
  have hcoefBound : ‖coeff L k f‖ ≤
      ∫ x, ‖f x * starRingEnd ℂ (mode L k x)‖ ∂μ := by
    rw [coeff, intervalIntegral.integral_of_le hT.le]
    simpa only [μ] using
      (norm_integral_le_integral_norm (fun x : ℝ => f x * starRingEnd ℂ (mode L k x)))
  have hmodeInt : (∫ x, ‖f x * starRingEnd ℂ (mode L k x)‖ ∂μ) =
      T ^ (-(1 / 2 : ℝ)) * ∫ x, ‖f x‖ ∂μ := by
    calc
      (∫ x, ‖f x * starRingEnd ℂ (mode L k x)‖ ∂μ) =
          ∫ x, T ^ (-(1 / 2 : ℝ)) * ‖f x‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [norm_mul]
        simp only [Complex.norm_conj, hmodeNorm x]
        ring
      _ = T ^ (-(1 / 2 : ℝ)) * ∫ x, ‖f x‖ ∂μ := integral_const_mul _ _
  have hI : (∫ x, ‖f x‖ ^ 2 ∂μ) =
      ∫ x in (0 : ℝ)..T, ‖f x‖ ^ 2 := by
    dsimp [μ]
    rw [← intervalIntegral.integral_of_le hT.le]
  have hreal : ‖coeff L k f‖ ≤
      (∫ x in (0 : ℝ)..T, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    calc
      ‖coeff L k f‖ ≤ ∫ x, ‖f x * starRingEnd ℂ (mode L k x)‖ ∂μ := hcoefBound
      _ = T ^ (-(1 / 2 : ℝ)) * ∫ x, ‖f x‖ ∂μ := hmodeInt
      _ ≤ T ^ (-(1 / 2 : ℝ)) *
          ((∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hT.le _)
      _ = (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        calc
          _ = (T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 2 : ℝ)) *
              (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by ring
          _ = _ := by rw [hmodePower]; simp only [one_mul]
      _ = _ := by rw [hI]
  rw [← ofReal_norm, l2Norm_eq_integral_pow L hL f hf]
  exact ENNReal.ofReal_le_ofReal hreal

theorem l2Norm_synthB (L : ℝ) (hL : 0 < L) (S : Finset ℤ) (c : ℤ → ℂ) :
    l2Norm L (synthB L S c) = (∑ k ∈ S, ‖c k‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hf : Continuous (synthB L S c) := by fun_prop
  have hper := periodic_synthB L hL S c
  have hsum : (∑' k : ℤ, ‖coeff L k (synthB L S c)‖ₑ ^ 2) =
      ∑ k ∈ S, ‖c k‖ₑ ^ 2 := by
    have hterm (k : ℤ) : ‖coeff L k (synthB L S c)‖ₑ ^ 2 =
        if k ∈ S then ‖c k‖ₑ ^ 2 else 0 := by
      rw [coeff_synthB L hL S c k]
      split_ifs <;> simp
    calc
      (∑' k : ℤ, ‖coeff L k (synthB L S c)‖ₑ ^ 2) =
          ∑' k : ℤ, if k ∈ S then ‖c k‖ₑ ^ 2 else 0 := by
        congr 1
        funext k
        exact hterm k
      _ = ∑ k ∈ S, ‖c k‖ₑ ^ 2 := by
        rw [tsum_eq_sum (s := S) (fun k hk => by simp [hk])]
        simp
  calc
    l2Norm L (synthB L S c) = sobolevNorm L 0 (synthB L S c) :=
      (sobolevNorm_zero_eq_l2Norm L hL _ hf hper).symm
    _ = (∑' k : ℤ, ‖coeff L k (synthB L S c)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [sobolevNorm]
      simp only [mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ = _ := by rw [hsum]

end InfiniteVolume.Periodic

end
