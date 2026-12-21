module

public import InfiniteVolume.Stochastic.Langevin.PathwiseEquation
public import InfiniteVolume.Stochastic.Langevin.Brownian

import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The refresh chain and invariance of the Langevin dynamics

Lemma S7.7 of `docs/notes/stochastic-heat-langevin.md` (the Gaussian-momentum-refresh chain driven
by Brownian increments: its law and stationary moments), Proposition S7.8 (the `L¹` error
`C h^{1/2}` against the pathwise Langevin solution) and Theorem S7.9 (the Langevin dynamics
preserves the Gibbs law).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The refresh chain driven by Brownian increments (Lemma S7.7):
`q_{j+1} = 𝒯^q_{√(2h)}(q_j, ξ_j)`, `ξ_j = h^{-1/2}(B((j+1)h) - B(jh))`. -/
def refreshChain (U : E → ℝ) (h : ℝ) (q₀ : E) (B : C(ℝ, E)) : ℕ → E
  | 0 => q₀
  | j + 1 => hamPos U (Real.sqrt (2 * h)) (refreshChain U h q₀ B j)
      (h ^ (-(1 / 2 : ℝ)) • (B (((j : ℝ) + 1) * h) - B (j * h)))

private theorem refresh_scale (h : ℝ) (hh : 0 < h) :
    Real.sqrt (2 * h) * h ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg,
    ← Real.sqrt_eq_rpow, mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 hh)), mul_one]
  positivity

/-- Lemma S7.7(c): `q_i = q₀ + √2 B(ih) - h ∑_{j<i} ∇U(q_j) + ∑_{j<i} r_j`. -/
theorem refreshChain_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (U : E → ℝ) (h : ℝ)
    (hh : 0 < h) (q₀ : E) (B : C(ℝ, E)) (hB0 : B 0 = 0)
    (i : ℕ) :
    refreshChain U h q₀ B i = q₀ + Real.sqrt 2 • B (i * h) -
      h • ∑ j ∈ Finset.range i, gradient U (refreshChain U h q₀ B j) +
        ∑ j ∈ Finset.range i, refreshRem U (Real.sqrt (2 * h)) (refreshChain U h q₀ B j)
          (h ^ (-(1 / 2 : ℝ)) • (B (((j : ℝ) + 1) * h) - B (j * h))) := by
  induction i with
  | zero => simp only [refreshChain, Nat.cast_zero, zero_mul, hB0, smul_zero,
      Finset.range_zero, Finset.sum_empty, add_zero, sub_zero]
  | succ i hi =>
    have hs : Real.sqrt (2 * h) ^ 2 / 2 = h := by
      rw [Real.sq_sqrt (by positivity)]
      ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, refreshRem, hs,
      smul_smul, refresh_scale h hh, ← refreshChain]
    rw [Nat.cast_succ]
    rw [hi]
    module

private theorem indep_pair_of_indep_joint {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXYZ : IndepFun X (fun ω => (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P) :
    IndepFun (fun ω => (X ω, Y ω)) Z P := by
  have hXY : IndepFun X Y P := hXYZ.comp measurable_id measurable_fst
  apply (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable
    hZ.aemeasurable).2
  apply MeasurableEquiv.prodAssoc.map_measurableEquiv_injective
  rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hX.prodMk hY).prodMk hZ)]
  change P.map (fun ω => (X ω, Y ω, Z ω)) = _
  rw [hXYZ.map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hZ).aemeasurable,
    hYZ.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable,
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, Measure.prodAssoc_prod]

omit [MeasurableSpace E] [BorelSpace E] in
private def chainPast (U : E → ℝ) (τ : ℝ) : (n : ℕ) → E × (Fin n → E) → E
  | 0, z => z.1
  | n + 1, z => hamPos U τ (chainPast U τ n (z.1, fun i => z.2 i.castSucc))
      (z.2 (Fin.last n))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_chainPast (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (τ : ℝ) (n : ℕ) :
    Continuous (chainPast U τ n) := by
  induction n with
  | zero => exact continuous_fst
  | succ n hn =>
    exact (InfiniteVolume.Stochastic.continuous_hamPos U cU CU A m KU hU τ).comp
      ((hn.comp (continuous_fst.prodMk
        (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd))).prodMk
          ((continuous_apply (Fin.last n)).comp continuous_snd))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem chainPast_eq (U : E → ℝ) (h : ℝ) (q₀ : E) (B : C(ℝ, E)) (n : ℕ) :
    chainPast U (Real.sqrt (2 * h)) n (q₀, fun i => h ^ (-(1 / 2 : ℝ)) •
      (B (((i : ℕ) + 1 : ℝ) * h) - B ((i : ℕ) * h))) = refreshChain U h q₀ B n := by
  induction n with
  | zero => rfl
  | succ n hn =>
    change hamPos U (Real.sqrt (2 * h))
      (chainPast U (Real.sqrt (2 * h)) n _) _ = _
    dsimp only [Prod.fst, Prod.snd, Fin.val_castSucc, Fin.val_last]
    rw [hn]
    rfl

private def gridRamp (h t : ℝ) : ℝ := max 0 (min h t)

private theorem gridRamp_zero (h t : ℝ) (ht : t ≤ 0) : gridRamp h t = 0 := by
  exact max_eq_left ((min_le_right h t).trans ht)

private theorem gridRamp_full (h t : ℝ) (hh : 0 ≤ h) (ht : h ≤ t) : gridRamp h t = h := by
  dsimp [gridRamp]
  rw [min_eq_left ht, max_eq_right hh]

private theorem gridRamp_middle (h t : ℝ) (ht0 : 0 ≤ t) (hth : t ≤ h) : gridRamp h t = t := by
  dsimp [gridRamp]
  rw [min_eq_right hth, max_eq_right ht0]

private def gridDrift (h : ℝ) (N : ℕ) (F : ℕ → E) (t : ℝ) : E :=
  ∑ j ∈ Finset.range N, gridRamp h (t - j * h) • F j

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem gridDrift_eq (h : ℝ) (hh : 0 < h) (N i : ℕ) (hi : i < N) (F : ℕ → E)
    (t : ℝ) (ht : t ∈ Set.Icc ((i : ℝ) * h) (((i : ℝ) + 1) * h)) :
    gridDrift h N F t = h • ∑ j ∈ Finset.range i, F j + (t - i * h) • F i := by
  have hsmall (j : ℕ) (hj : j < i) : gridRamp h (t - j * h) = h := by
    apply gridRamp_full _ _ hh.le
    have hji : (j : ℝ) + 1 ≤ i := by exact_mod_cast hj
    nlinarith [ht.1]
  have hlarge (j : ℕ) (hj : i < j) : gridRamp h (t - j * h) = 0 := by
    apply gridRamp_zero
    have hji : (i : ℝ) + 1 ≤ j := by exact_mod_cast hj
    nlinarith [ht.2]
  have heq : gridDrift h N F t = ∑ j ∈ Finset.range (i + 1),
      gridRamp h (t - j * h) • F j := by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hi))
    intro j _ hj
    have hji : i < j := Nat.lt_of_succ_le (by
      simpa only [Finset.mem_range, not_lt] using hj)
    rw [hlarge j hji, zero_smul]
  rw [heq, Finset.sum_range_succ,
    gridRamp_middle h (t - i * h) (by linarith [ht.1]) (by linarith [ht.2])]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hsmall j (Finset.mem_range.mp hj)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem continuous_gridDrift (h : ℝ) (N : ℕ) (F : ℕ → E) :
    Continuous (gridDrift h N F) := by
  apply continuous_finsetSum
  intro j _
  exact (continuous_const.max (continuous_const.min
    (continuous_id.sub continuous_const))).smul continuous_const

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem hasDerivAt_gridDrift (h : ℝ) (hh : 0 < h) (N i : ℕ) (hi : i < N) (F : ℕ → E)
    (t : ℝ) (ht : t ∈ Set.Ioo ((i : ℝ) * h) (((i : ℝ) + 1) * h)) :
    HasDerivAt (gridDrift h N F) (F i) t := by
  have hd := (hasDerivAt_const t (h • ∑ j ∈ Finset.range i, F j)).add
    (((hasDerivAt_id t).sub_const ((i : ℝ) * h)).smul_const (F i))
  have heq : gridDrift h N F =ᶠ[𝓝 t]
      (fun s => h • ∑ j ∈ Finset.range i, F j + (s - i * h) • F i) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact gridDrift_eq h hh N i hi F s ⟨hs.1.le, hs.2.le⟩
  simpa only [zero_add, one_smul] using hd.congr_of_eventuallyEq heq

section RefreshChain

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Lemma S7.7(a),(b): exact stationarity, `(q_j, ξ_j) ∼ ν ⊗ γ_E` for every `j`. -/
theorem refreshChain_law (μ : Measure E) [μ.IsAddHaarMeasure] (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (q₀ : Ω → E) (B : Ω → C(ℝ, E))
    (hq₀ : Measurable q₀) (hlaw : P.map q₀ = gibbsLawU μ U) (hB : IsStdBrownian P B)
    (hind : IndepFun q₀ B P) (h : ℝ) (hh0 : 0 < h) (hh : h ≤ 1 / 2) (j : ℕ) :
    P.map (fun ω ↦ (refreshChain U h (q₀ ω) (B ω) j,
        h ^ (-(1 / 2 : ℝ)) • (B ω (((j : ℝ) + 1) * h) - B ω (j * h)))) =
      (gibbsLawU μ U).prod (stdGaussian E) := by
  have _hh := hh
  let ξ : ℕ → Ω → E := fun j ω => h ^ (-(1 / 2 : ℝ)) •
    (B ω (((j : ℝ) + 1) * h) - B ω (j * h))
  have hξm (n : ℕ) : Measurable (ξ n) :=
    (((continuous_eval_const _).measurable).comp hB.measurable |>.sub
      (((continuous_eval_const _).measurable).comp hB.measurable)).const_smul _
  have hξind : iIndepFun ξ P := by
    have hi := (InfiniteVolume.Stochastic.IsStdBrownian.increments hB h hh0).2
    convert hi.comp (fun (_ : ℕ) (x : E) => h ^ (-(1 / 2 : ℝ)) • x)
      (fun _ => measurable_const.smul measurable_id) using 1
    ext n ω
    simp only [ξ, Function.comp_apply]
  have hξlaw (n : ℕ) : P.map (ξ n) = stdGaussian E := by
    simpa only [ξ, Nat.cast_add, Nat.cast_one] using
      (InfiniteVolume.Stochastic.IsStdBrownian.increments hB h hh0).1 n
  have hqind (n : ℕ) : IndepFun (fun ω => refreshChain U h (q₀ ω) (B ω) n) (ξ n) P := by
    let Y : Ω → (Fin n → E) := fun ω i => ξ i ω
    have hYm : Measurable Y := Measurable.of_eval (fun i => hξm i)
    have hYind : IndepFun Y (ξ n) P := by
      have hd : Disjoint (Finset.range n) {n} := by simp only [Finset.disjoint_singleton_right,
        Finset.mem_range, lt_self_iff_false, not_false_eq_true]
      have hi := hξind.indepFun_finset (Finset.range n) {n} hd hξm
      have hm : Measurable (fun f : (i : ↥(Finset.range n)) → E =>
          fun i : Fin n => f ⟨i, Finset.mem_range.mpr i.isLt⟩) :=
        Measurable.of_eval fun i => measurable_pi_apply _
      have hm' : Measurable (fun f : ↥({n} : Finset ℕ) → E =>
          f ⟨n, Finset.mem_singleton_self n⟩) := measurable_pi_apply _
      have hi' := hi.comp hm hm'
      change IndepFun (fun (ω : Ω) (i : Fin n) => ξ i ω) (ξ n) P
      exact hi'
    have hm : Measurable (fun b : C(ℝ, E) =>
        ((fun i : Fin n => h ^ (-(1 / 2 : ℝ)) •
          (b (((i : ℕ) + 1 : ℝ) * h) - b ((i : ℕ) * h))),
          h ^ (-(1 / 2 : ℝ)) • (b (((n : ℝ) + 1) * h) - b (n * h)))) := by
      fun_prop
    have hi := indep_pair_of_indep_joint hq₀ hYm (hξm n)
      (hind.comp measurable_id hm) hYind
    have hc := (continuous_chainPast U cU CU A m KU hU (Real.sqrt (2 * h)) n).measurable
    have heq : (fun ω => refreshChain U h (q₀ ω) (B ω) n) =
        chainPast U (Real.sqrt (2 * h)) n ∘ (fun ω => (q₀ ω, Y ω)) := by
      funext ω
      exact (chainPast_eq U h (q₀ ω) (B ω) n).symm
    rw [heq]
    exact hi.comp hc measurable_id
  have hqm (n : ℕ) : Measurable (fun ω => refreshChain U h (q₀ ω) (B ω) n) := by
    have hc := (continuous_chainPast U cU CU A m KU hU (Real.sqrt (2 * h)) n).measurable
    convert hc.comp (hq₀.prodMk (Measurable.of_eval fun i => hξm i)) using 1
    ext ω
    exact (chainPast_eq U h (q₀ ω) (B ω) n).symm
  have hqlaw (n : ℕ) : P.map (fun ω => refreshChain U h (q₀ ω) (B ω) n) = gibbsLawU μ U := by
    induction n with
    | zero => exact hlaw
    | succ n hn =>
      have hi := (hqind n).map_prod_eq_prod_map_map (hqm n).aemeasurable (hξm n).aemeasurable
      rw [hn, hξlaw] at hi
      have hhmp := (InfiniteVolume.Stochastic.refreshKernel_invariant μ U cU CU A m KU hU
        (Real.sqrt (2 * h))).2
      have hm := (InfiniteVolume.Stochastic.continuous_hamPos U cU CU A m KU hU
        (Real.sqrt (2 * h))).measurable
      calc
        _ = (P.map (fun ω => (refreshChain U h (q₀ ω) (B ω) n, ξ n ω))).map
            (fun z => hamPos U (Real.sqrt (2 * h)) z.1 z.2) := by
          rw [Measure.map_map hm ((hqm n).prodMk (hξm n))]
          rfl
        _ = ((gibbsLawU μ U).prod (stdGaussian E)).map
            (fun z => hamPos U (Real.sqrt (2 * h)) z.1 z.2) := by rw [hi]
        _ = gibbsLawU μ U := by
          rw [show (fun z : E × E => hamPos U (Real.sqrt (2 * h)) z.1 z.2) =
            Prod.fst ∘ hamFlow U (Real.sqrt (2 * h)) by rfl]
          rw [← Measure.map_map measurable_fst]
          · rw [hhmp, Measure.map_fst_prod, measure_univ, one_smul]
          · obtain ⟨hX, hM, hMX, hMc, _⟩ :=
              InfiniteVolume.Stochastic.hamField_spec U cU CU A m KU hU
            exact (contDiff_odeFlow (hamField U) hX (hamFn U) hM hMX hMc
              (Real.sqrt (2 * h))).continuous.measurable
  change P.map (fun ω => (refreshChain U h (q₀ ω) (B ω) j, ξ j ω)) = _
  rw [(hqind j).map_prod_eq_prod_map_map (hqm j).aemeasurable (hξm j).aemeasurable,
    hqlaw, hξlaw]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_gradient_potential (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) : Continuous (gradient U) := by
  have hc := (InfiniteVolume.Stochastic.hamField_spec U cU CU A m KU hU).1.continuous
  have hg : Continuous (fun q : E => -(hamField U (q, 0)).2) :=
    ((hc.comp (continuous_id.prodMk continuous_const)).snd).neg
  simpa only [hamField, neg_neg] using hg

private theorem grid_slot (T h t : ℝ) (hh : 0 < h) (ht : t ∈ Set.Icc 0 T) :
    ⌊t / h⌋₊ < ⌊T / h⌋₊ + 1 ∧
      t ∈ Set.Icc ((⌊t / h⌋₊ : ℝ) * h) (((⌊t / h⌋₊ : ℝ) + 1) * h) := by
  refine ⟨Nat.lt_succ_of_le (Nat.floor_mono ((div_le_div_iff_of_pos_right hh).2 ht.2)), ?_⟩
  exact ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht.1 hh.le)),
    ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))).le⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem gridDrift_zero (h : ℝ) (hh : 0 ≤ h) (N : ℕ) (F : ℕ → E) :
    gridDrift h N F 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [gridRamp_zero h (0 - j * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) j]), zero_smul]

private theorem intervalIntegrable_grid (T h : ℝ) (hh : 0 < h) (hT : 0 ≤ T) (F : ℕ → E) :
    IntervalIntegrable (fun t => F ⌊t / h⌋₊) volume 0 T := by
  have hm : Measurable (fun t : ℝ => F ⌊t / h⌋₊) :=
    (measurable_of_countable F).comp (Nat.measurable_floor.comp (measurable_id.div_const h))
  apply intervalIntegrable_iff.mpr
  apply IntegrableOn.of_bound (by
    rw [Set.uIoc_of_le hT]
    exact measure_Ioc_lt_top)
    hm.aestronglyMeasurable.restrict (∑ j ∈ Finset.range (⌊T / h⌋₊ + 1), ‖F j‖)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Set.uIoc_of_le hT] at ht
  exact Finset.single_le_sum (fun j _ => norm_nonneg (F j))
    (Finset.mem_range.mpr (grid_slot T h t hh ⟨ht.1.le, ht.2⟩).1)

private def chainInterp (U : E → ℝ) (h : ℝ) (N : ℕ) (q₀ : E) (B : C(ℝ, E)) (t : ℝ) : E :=
  q₀ + Real.sqrt 2 • B t - gridDrift h N (fun j => gradient U (refreshChain U h q₀ B j)) t

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_chainInterp (U : E → ℝ) (h : ℝ) (N : ℕ) (q₀ : E) (B : C(ℝ, E)) :
    Continuous (chainInterp U h N q₀ B) :=
  (continuous_const.add (B.continuous.const_smul _)).sub (continuous_gridDrift h N _)

private theorem chainInterp_error (U : E → ℝ) (h : ℝ) (hh : 0 < h) (N i : ℕ) (hi : i < N)
    (q₀ : E) (B : C(ℝ, E)) (hB0 : B 0 = 0) (t : ℝ)
    (ht : t ∈ Set.Icc ((i : ℝ) * h) (((i : ℝ) + 1) * h)) :
    refreshChain U h q₀ B i - chainInterp U h N q₀ B t =
      (∑ j ∈ Finset.range i, refreshRem U (Real.sqrt (2 * h)) (refreshChain U h q₀ B j)
        (h ^ (-(1 / 2 : ℝ)) • (B (((j : ℝ) + 1) * h) - B (j * h)))) -
      Real.sqrt 2 • (B t - B (i * h)) +
      (t - i * h) • gradient U (refreshChain U h q₀ B i) := by
  rw [chainInterp, gridDrift_eq h hh N i hi _ t ht, refreshChain_eq U h hh q₀ B hB0 i]
  module

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasDerivAt_solution_reduced (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (q₀ : E) (B : C(ℝ, E)) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => langevinSol U q₀ (Real.sqrt 2 • B) s - Real.sqrt 2 • B s)
      (-gradient U (langevinSol U q₀ (Real.sqrt 2 • B) t)) t := by
  let q := langevinSol U q₀ (Real.sqrt 2 • B)
  have hsol := InfiniteVolume.Stochastic.isLangevinSol_langevinSol U cU CU A m KU hU
    q₀ (Real.sqrt 2 • B)
  have hc := (continuous_gradient_potential U cU CU A m KU hU).comp q.continuous
  have hd := (hasDerivAt_const t q₀).sub
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt)
  have heq : (fun s => q s - Real.sqrt 2 • B s) =ᶠ[𝓝 t]
      (fun s => q₀ - ∫ r in (0 : ℝ)..s, gradient U (q r)) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have h := hsol.2 s hs.le
    change q s = q₀ + Real.sqrt 2 • B s - ∫ r in (0 : ℝ)..s, gradient U (q r) at h
    rw [h]
    module
  simpa only [zero_sub, Function.comp_apply, q] using hd.congr_of_eventuallyEq heq

private theorem pathwise_grid_error (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (T h : ℝ) (hT : 0 < T) (hh : 0 < h)
    (q₀ : E) (B : C(ℝ, E)) (hB0 : B 0 = 0) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    ‖refreshChain U h q₀ B ⌊t / h⌋₊ - langevinSol U q₀ (Real.sqrt 2 • B) t‖ ≤
      ‖refreshChain U h q₀ B ⌊t / h⌋₊ - chainInterp U h (⌊T / h⌋₊ + 1) q₀ B t‖ +
      ∫ s in (0 : ℝ)..t, Real.exp (KU * (t - s)) *
        ‖gradient U (refreshChain U h q₀ B ⌊s / h⌋₊) -
          gradient U (chainInterp U h (⌊T / h⌋₊ + 1) q₀ B s)‖ := by
  let N := ⌊T / h⌋₊ + 1
  let F : ℕ → E := fun j => gradient U (refreshChain U h q₀ B j)
  let v := chainInterp U h N q₀ B
  let q := langevinSol U q₀ (Real.sqrt 2 • B)
  let u : ℝ → E := fun s => v s - q s
  let u' : ℝ → E := fun s => gradient U (q s) - F ⌊s / h⌋₊
  let ϖ : ℝ → ℝ := fun s => ‖F ⌊s / h⌋₊ - gradient U (v s)‖
  let S : Set ℝ := Set.range (fun j : ℕ => (j : ℝ) * h)
  have hv : Continuous v := continuous_chainInterp U h N q₀ B
  have hu : Continuous u := hv.sub q.continuous
  have hg := continuous_gradient_potential U cU CU A m KU hU
  have hF := intervalIntegrable_grid T h hh hT.le F
  have hiu : IntervalIntegrable (fun s => ‖u' s‖) volume 0 T :=
    (((hg.comp q.continuous).intervalIntegrable 0 T).sub hF).norm
  have hiϖ : IntervalIntegrable ϖ volume 0 T :=
    (hF.sub ((hg.comp hv).intervalIntegrable 0 T)).norm
  have hd (s : ℝ) (hs : s ∈ Set.Ioo 0 T \ S) : HasDerivAt u (u' s) s := by
    let i := ⌊s / h⌋₊
    have hslot := grid_slot T h s hh ⟨hs.1.1.le, hs.1.2.le⟩
    have hleft : (i : ℝ) * h < s := by
      apply lt_of_le_of_ne hslot.2.1
      intro heq
      exact hs.2 ⟨i, heq⟩
    have hright : s < ((i : ℝ) + 1) * h :=
      (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (s / h))
    have hD := hasDerivAt_gridDrift h hh N i hslot.1 F s ⟨hleft, hright⟩
    have hY := hasDerivAt_solution_reduced U cU CU A m KU hU q₀ B s hs.1.1
    have heq : u = fun r => q₀ - gridDrift h N F r -
        (q r - Real.sqrt 2 • B r) := by
      funext r
      dsimp [u, v, chainInterp, F]
      module
    rw [heq]
    convert ((hasDerivAt_const s q₀).sub hD).sub hY using 1; simp only [zero_sub, sub_neg_eq_add]
    module
  have hineq (s : ℝ) (_hs : s ∈ Set.Ioo 0 T \ S) :
      ⟪u s, u' s⟫_ℝ ≤ KU * ‖u s‖ ^ 2 + ϖ s * ‖u s‖ := by
    have hm := hU.monotone.2 (v s) (q s)
    have hn := real_inner_le_norm (-(F ⌊s / h⌋₊ - gradient U (v s))) (v s - q s)
    rw [norm_neg] at hn
    have heq : ⟪u s, u' s⟫_ℝ = -⟪gradient U (v s) - gradient U (q s), v s - q s⟫_ℝ +
        ⟪-(F ⌊s / h⌋₊ - gradient U (v s)), v s - q s⟫_ℝ := by
      dsimp [u, u']
      simp only [inner_sub_left, inner_sub_right, inner_neg_left, real_inner_comm]
      ring
    rw [heq]
    change _ ≤ KU * ‖v s - q s‖ ^ 2 + ‖F ⌊s / h⌋₊ - gradient U (v s)‖ * ‖v s - q s‖
    linarith
  have hq0 : q 0 = q₀ := by
    have hx := (InfiniteVolume.Stochastic.isLangevinSol_langevinSol U cU CU A m KU hU
      q₀ (Real.sqrt 2 • B)).2 0 le_rfl
    simpa only [intervalIntegral.integral_same, sub_zero, ContinuousMap.smul_apply, hB0,
      smul_zero, add_zero] using hx
  have hu0 : u 0 = 0 := by
    dsimp [u, v, chainInterp]
    rw [gridDrift_zero h hh.le N, hB0, smul_zero, add_zero, hq0, sub_zero, sub_self]
  have hgr := InfiniteVolume.Stochastic.gronwall_piecewise T KU hT hU.monotone.1 S
    (Set.countable_range _) u u' ϖ hu.continuousOn hd hiu hiϖ (fun s => norm_nonneg _) hineq t ht
  rw [hu0, norm_zero, mul_zero, zero_add] at hgr
  have hn : ‖refreshChain U h q₀ B ⌊t / h⌋₊ - q t‖ ≤
      ‖refreshChain U h q₀ B ⌊t / h⌋₊ - v t‖ + ‖v t - q t‖ := by
    simpa only [dist_eq_norm] using
      dist_triangle (refreshChain U h q₀ B ⌊t / h⌋₊) (v t) (q t)
  exact hn.trans (add_le_add le_rfl hgr)

private theorem measurable_refreshChain (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (h : ℝ) (q₀ : Ω → E) (B : Ω → C(ℝ, E))
    (hq₀ : Measurable q₀) (hB : Measurable B) (n : ℕ) :
    Measurable (fun ω => refreshChain U h (q₀ ω) (B ω) n) := by
  have hc := (continuous_chainPast U cU CU A m KU hU (Real.sqrt (2 * h)) n).measurable
  have hi : Measurable (fun ω => fun i : Fin n => h ^ (-(1 / 2 : ℝ)) •
      (B ω (((i : ℕ) + 1 : ℝ) * h) - B ω ((i : ℕ) * h))) := by
    apply Measurable.of_eval
    intro i
    exact (((continuous_eval_const _).measurable.comp hB).sub
      ((continuous_eval_const _).measurable.comp hB)).const_smul _
  convert hc.comp (hq₀.prodMk hi) using 1
  ext ω
  exact (chainPast_eq U h (q₀ ω) (B ω) n).symm

private theorem polynomial_memLp (μ : Measure E) [μ.IsAddHaarMeasure] (U : E → ℝ)
    (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU) (a k : ℝ)
    (ha : 0 ≤ a) (hk : 0 < k) :
    MemLp (fun z : E × E => (1 + ‖z.1‖ + ‖z.2‖) ^ a) (ENNReal.ofReal k)
      ((gibbsLawU μ U).prod (stdGaussian E)) := by
  have hc : Continuous (fun z : E × E => (1 + ‖z.1‖ + ‖z.2‖) ^ a) := by
    fun_prop (disch := positivity)
  change eLpNorm _ _ _ < ∞
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity)
    ENNReal.ofReal_ne_top hc.aestronglyMeasurable, ENNReal.toReal_ofReal hk.le]
  have hb (z : E × E) : 0 < 1 + ‖z.1‖ + ‖z.2‖ := by positivity
  have heq (z : E × E) : ‖(1 + ‖z.1‖ + ‖z.2‖) ^ a‖ₑ ^ k =
      ENNReal.ofReal ((1 + ‖z.1‖ + ‖z.2‖) ^ (a * k)) := by
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hb z).le _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hb z).le _) hk.le,
      ← Real.rpow_mul (hb z).le]
  simp_rw [heq]
  exact (InfiniteVolume.Stochastic.gibbsLawU_spec μ U cU CU A m KU hU).2.2.2 (a * k)
    (mul_nonneg ha hk.le)

omit [IsProbabilityMeasure P] in
private theorem eLpNorm_polynomial_bound (μ : Measure E) [μ.IsAddHaarMeasure] (U : E → ℝ)
    (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU) (a k : ℝ)
    (ha : 0 ≤ a) (hk : 0 < k) (Z : Ω → E × E) (hZ : Measurable Z)
    (hlaw : P.map Z = (gibbsLawU μ U).prod (stdGaussian E)) (f : Ω → E)
    (hf : AEStronglyMeasurable f P) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ ω, ‖f ω‖ ≤ C * (1 + ‖(Z ω).1‖ + ‖(Z ω).2‖) ^ a) :
    eLpNorm f (ENNReal.ofReal k) P ≤ ENNReal.ofReal (C *
      (eLpNorm (fun z : E × E => (1 + ‖z.1‖ + ‖z.2‖) ^ a) (ENNReal.ofReal k)
        ((gibbsLawU μ U).prod (stdGaussian E))).toReal) := by
  let H : E × E → ℝ := fun z => (1 + ‖z.1‖ + ‖z.2‖) ^ a
  have hH := polynomial_memLp μ U cU CU A m KU hU a k ha hk
  have hcomp : eLpNorm (H ∘ Z) (ENNReal.ofReal k) P =
      eLpNorm H (ENNReal.ofReal k) ((gibbsLawU μ U).prod (stdGaussian E)) := by
    rw [← hlaw]
    exact (eLpNorm_map_measure (hlaw.symm ▸ hH.aestronglyMeasurable) hZ.aemeasurable).symm
  calc
    _ ≤ eLpNorm (C • (H ∘ Z)) (ENNReal.ofReal k) P := by
      apply eLpNorm_mono hf
      intro ω
      change ‖f ω‖ ≤ ‖C * H (Z ω)‖
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))]
      exact hbound ω
    _ = ENNReal.ofReal C *
        eLpNorm H (ENNReal.ofReal k) ((gibbsLawU μ U).prod (stdGaussian E)) := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC, hcomp]
    _ = _ := by
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hH.eLpNorm_ne_top]

private theorem measurable_refreshRem (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (τ : ℝ) :
    Measurable (fun z : E × E => refreshRem U τ z.1 z.2) := by
  have hg := continuous_gradient_potential U cU CU A m KU hU
  exact ((InfiniteVolume.Stochastic.continuous_hamPos U cU CU A m KU hU τ).sub
    (continuous_fst.add (continuous_snd.const_smul τ) |>.sub
      ((hg.comp continuous_fst).const_smul (τ ^ 2 / 2)))).measurable

private theorem brownian_increment_lp (B : Ω → C(ℝ, E)) (hB : IsStdBrownian P B)
    (s t k : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hk : 0 < k) :
    eLpNorm (fun ω => B ω t - B ω s) (ENNReal.ofReal k) P =
      eLpNorm (id : E → E) (ENNReal.ofReal k) (stdGaussian E) *
        ENNReal.ofReal (|t - s| ^ (1 / 2 : ℝ)) := by
  have hf : AEStronglyMeasurable (fun ω => B ω t - B ω s) P :=
    (((continuous_eval_const t).measurable.comp hB.measurable).sub
      ((continuous_eval_const s).measurable.comp hB.measurable)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hk.le,
    InfiniteVolume.Stochastic.IsStdBrownian.lintegral_norm_sub_rpow hB s t k hs ht hk,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  · symm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      (measurable_id.aestronglyMeasurable), ENNReal.toReal_ofReal hk.le]
    rfl
  · rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by positivity),
      ← Real.rpow_mul (abs_nonneg _)]
    congr 2
    field_simp

private theorem measurable_chainInterp (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (h : ℝ) (N : ℕ)
    (q₀ : Ω → E) (B : Ω → C(ℝ, E)) (hq₀ : Measurable q₀) (hB : Measurable B) (t : ℝ) :
    Measurable (fun ω => chainInterp U h N (q₀ ω) (B ω) t) := by
  have hg := (continuous_gradient_potential U cU CU A m KU hU).measurable
  have hq (j : ℕ) := measurable_refreshChain U cU CU A m KU hU h q₀ B hq₀ hB j
  change Measurable (fun ω => q₀ ω + Real.sqrt 2 • B ω t -
    ∑ j ∈ Finset.range N, gridRamp h (t - j * h) • gradient U (refreshChain U h (q₀ ω) (B ω) j))
  apply (hq₀.add (((continuous_eval_const t).measurable.comp hB).const_smul _)).sub
  exact Finset.measurable_sum _ fun j _ => (hg.comp (hq j)).const_smul _

private theorem measurable_chainInterp_joint (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (h : ℝ) (N : ℕ)
    (q₀ : Ω → E) (B : Ω → C(ℝ, E)) (hq₀ : Measurable q₀) (hB : Measurable B) :
    Measurable (fun z : Ω × ℝ => chainInterp U h N (q₀ z.1) (B z.1) z.2) := by
  have hm := measurable_uncurry_of_continuous_of_measurable
    (fun ω => continuous_chainInterp U h N (q₀ ω) (B ω))
    (fun t => measurable_chainInterp U cU CU A m KU hU h N q₀ B hq₀ hB t)
  exact hm.comp measurable_swap

private theorem measurable_gridChain_joint (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (h : ℝ)
    (q₀ : Ω → E) (B : Ω → C(ℝ, E)) (hq₀ : Measurable q₀) (hB : Measurable B) :
    Measurable (fun z : Ω × ℝ => refreshChain U h (q₀ z.1) (B z.1) ⌊z.2 / h⌋₊) := by
  have hm : Measurable (fun z : Ω × ℕ => refreshChain U h (q₀ z.1) (B z.1) z.2) :=
    measurable_from_prod_countable_left
      (fun j => measurable_refreshChain U cU CU A m KU hU h q₀ B hq₀ hB j)
  exact hm.comp (measurable_fst.prodMk (Nat.measurable_floor.comp (measurable_snd.div_const h)))

end RefreshChain

/-- Lemma S7.7(d): `‖ℛ_i‖_{L^k} ≤ C h^{1/2}` and `‖∇U(q_j)‖_{L^k} ≤ C`, uniformly in
`i ≤ T/h + 1` (`C` depends on the potential, `T`, `k` only). -/
theorem refreshChain_moments (μ : Measure E) [μ.IsAddHaarMeasure] (U : E → ℝ)
    (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU) (T k : ℝ) (hT : 0 < T)
    (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q₀ : Ω → E) (B : Ω → C(ℝ, E)), Measurable q₀ →
      P.map q₀ = gibbsLawU μ U → IsStdBrownian P B → IndepFun q₀ B P →
      ∀ h : ℝ, 0 < h → h ≤ 1 / 2 → ∀ i : ℕ, (i : ℝ) ≤ T / h + 1 →
        (∫⁻ ω, ‖∑ j ∈ Finset.range i, refreshRem U (Real.sqrt (2 * h))
            (refreshChain U h (q₀ ω) (B ω) j)
            (h ^ (-(1 / 2 : ℝ)) • (B ω (((j : ℝ) + 1) * h) - B ω (j * h)))‖ₑ ^ k ∂P) ^ (1 / k) ≤
          ENNReal.ofReal (C * h ^ (1 / 2 : ℝ)) ∧
        (∫⁻ ω, ‖gradient U (refreshChain U h (q₀ ω) (B ω) i)‖ₑ ^ k ∂P) ^ (1 / k) ≤
          ENNReal.ofReal C := by
  let a := m * (m + 1) / 2
  let b := m * (m + 1)
  let N := eLpNorm (fun z : E × E => (1 + ‖z.1‖ + ‖z.2‖) ^ b) (ENNReal.ofReal k)
    ((gibbsLawU μ U).prod (stdGaussian E))
  let D := |refreshC1 A m CU| * Real.sqrt 2 ^ 3 * N.toReal
  let C := (T + 1) * D + A * N.toReal + 1
  have hm : 1 ≤ m := hU.lipschitz.2.1
  have hA : 1 ≤ A := hU.lipschitz.1
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a ≤ b := by dsimp [a, b]; nlinarith
  have hmb : m ≤ b := by dsimp [b]; nlinarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Ω _ P _ q₀ B hq₀ hlaw hB hind h hh0 hh i hi
  let τ := Real.sqrt (2 * h)
  let ξ : ℕ → Ω → E := fun j ω => h ^ (-(1 / 2 : ℝ)) •
    (B ω (((j : ℝ) + 1) * h) - B ω (j * h))
  let Q : ℕ → Ω → E := fun j ω => refreshChain U h (q₀ ω) (B ω) j
  let Z : ℕ → Ω → E × E := fun j ω => (Q j ω, ξ j ω)
  let R : ℕ → Ω → E := fun j ω => refreshRem U τ (Q j ω) (ξ j ω)
  have hqm (j : ℕ) : Measurable (Q j) :=
    measurable_refreshChain U cU CU A m KU hU h q₀ B hq₀ hB.measurable j
  have hξm (j : ℕ) : Measurable (ξ j) :=
    (((continuous_eval_const _).measurable.comp hB.measurable).sub
      ((continuous_eval_const _).measurable.comp hB.measurable)).const_smul _
  have hZm (j : ℕ) : Measurable (Z j) := (hqm j).prodMk (hξm j)
  have hZlaw (j : ℕ) : P.map (Z j) = (gibbsLawU μ U).prod (stdGaussian E) :=
    refreshChain_law μ U cU CU A m KU hU q₀ B hq₀ hlaw hB hind h hh0 hh j
  have hRm (j : ℕ) : AEStronglyMeasurable (R j) P :=
    ((measurable_refreshRem U cU CU A m KU hU τ).comp (hZm j)).aestronglyMeasurable
  have hτ0 : 0 < τ := Real.sqrt_pos.2 (by positivity)
  have hτ1 : τ ≤ 1 := by dsimp [τ]; exact (Real.sqrt_le_one).2 (by linarith)
  have hR (j : ℕ) : eLpNorm (R j) (ENNReal.ofReal k) P ≤
      ENNReal.ofReal (|refreshC1 A m CU| * τ ^ 3 * N.toReal) := by
    apply eLpNorm_polynomial_bound μ U cU CU A m KU hU b k hb hk0 (Z j) (hZm j)
      (hZlaw j) (R j) (hRm j) (|refreshC1 A m CU| * τ ^ 3) (by positivity)
    intro ω
    have hhR := (InfiniteVolume.Stochastic.refreshRem_le U cU CU A m KU hU
      τ hτ0 hτ1 (Q j ω) (ξ j ω)).1
    calc
      _ ≤ refreshC1 A m CU * τ ^ 3 * (1 + ‖Q j ω‖ + ‖ξ j ω‖) ^ a := hhR
      _ ≤ |refreshC1 A m CU| * τ ^ 3 * (1 + ‖Q j ω‖ + ‖ξ j ω‖) ^ b := by
        gcongr
        · exact le_abs_self _
        · linarith [norm_nonneg (Q j ω), norm_nonneg (ξ j ω)]
  have hG : eLpNorm (fun ω => gradient U (Q i ω)) (ENNReal.ofReal k) P ≤
      ENNReal.ofReal (A * N.toReal) := by
    apply eLpNorm_polynomial_bound μ U cU CU A m KU hU b k hb hk0 (Z i) (hZm i)
      (hZlaw i) _ (((continuous_gradient_potential U cU CU A m KU hU).measurable.comp
        (hqm i)).aestronglyMeasurable) A (by linarith)
    intro ω
    calc
      _ ≤ A * (1 + ‖Q i ω‖) ^ m := (hU.growth _).1
      _ ≤ A * (1 + ‖Q i ω‖ + ‖ξ i ω‖) ^ m :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (le_add_of_nonneg_right (norm_nonneg _)) (by linarith)) (by linarith)
      _ ≤ A * (1 + ‖Q i ω‖ + ‖ξ i ω‖) ^ b :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le
            (by linarith [norm_nonneg (Q i ω), norm_nonneg (ξ i ω)]) hmb) (by linarith)
  have hroot (f : Ω → E) (hf : AEStronglyMeasurable f P) :
      (∫⁻ ω, ‖f ω‖ₑ ^ k ∂P) ^ (1 / k) = eLpNorm f (ENNReal.ofReal k) P := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hk0.le]
  constructor
  · have hs : AEStronglyMeasurable (∑ j ∈ Finset.range i, R j) P := by
      exact Finset.aestronglyMeasurable_sum _ fun j _ => hRm j
    have hrootsum := hroot (∑ j ∈ Finset.range i, R j) hs
    simp only [Finset.sum_apply] at hrootsum
    change (∫⁻ ω, ‖∑ j ∈ Finset.range i, R j ω‖ₑ ^ k ∂P) ^ (1 / k) ≤ _
    rw [hrootsum]
    calc
      _ ≤ ∑ j ∈ Finset.range i, eLpNorm (R j) (ENNReal.ofReal k) P :=
        eLpNorm_sum_le (by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hk)
      _ ≤ ∑ _j ∈ Finset.range i,
          ENNReal.ofReal (|refreshC1 A m CU| * τ ^ 3 * N.toReal) :=
        Finset.sum_le_sum fun j _ => hR j
      _ = ENNReal.ofReal ((i : ℝ) * (|refreshC1 A m CU| * τ ^ 3 * N.toReal)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg i), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (C * h ^ (1 / 2 : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        have hτ : τ ^ 3 = Real.sqrt 2 ^ 3 * h * h ^ (1 / 2 : ℝ) := by
          dsimp [τ]
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
          have hsqrt : Real.sqrt h ^ 3 = h * h ^ (1 / 2 : ℝ) := by
            rw [pow_succ, Real.sq_sqrt hh0.le, Real.sqrt_eq_rpow]
          rw [hsqrt]
          ring
        have hih : (i : ℝ) * h ≤ T + 1 := by
          have hhi := mul_le_mul_of_nonneg_right hi hh0.le
          rw [add_mul, div_mul_cancel₀ T hh0.ne'] at hhi
          linarith
        rw [hτ]
        calc
          _ = ((i : ℝ) * h) * D * h ^ (1 / 2 : ℝ) := by dsimp [D]; ring
          _ ≤ (T + 1) * D * h ^ (1 / 2 : ℝ) := by gcongr
          _ ≤ C * h ^ (1 / 2 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hh0.le _)
            dsimp [C]
            have hpos : 0 ≤ A * N.toReal := by positivity
            linarith
  · change (∫⁻ ω, ‖gradient U (Q i ω)‖ₑ ^ k ∂P) ^ (1 / k) ≤ _
    rw [hroot (fun ω => gradient U (Q i ω))
      (((continuous_gradient_potential U cU CU A m KU hU).measurable.comp
        (hqm i)).aestronglyMeasurable)]
    apply hG.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    have hpos : 0 ≤ (T + 1) * D := by positivity
    linarith

private theorem interpolation_moment (μ : Measure E) [μ.IsAddHaarMeasure] (U : E → ℝ)
    (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU) (T k : ℝ) (hT : 0 < T)
    (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q₀ : Ω → E) (B : Ω → C(ℝ, E)), Measurable q₀ →
      P.map q₀ = gibbsLawU μ U → IsStdBrownian P B → IndepFun q₀ B P →
      ∀ h : ℝ, 0 < h → h ≤ 1 / 2 → ∀ t ∈ Set.Icc 0 T,
        eLpNorm (fun ω => refreshChain U h (q₀ ω) (B ω) ⌊t / h⌋₊ -
          chainInterp U h (⌊T / h⌋₊ + 1) (q₀ ω) (B ω) t) (ENNReal.ofReal k) P ≤
            ENNReal.ofReal (C * h ^ (1 / 2 : ℝ)) ∧
        eLpNorm (fun ω => refreshChain U h (q₀ ω) (B ω) ⌊t / h⌋₊) (ENNReal.ofReal k) P ≤
          ENNReal.ofReal C := by
  obtain ⟨C₀, hC₀, hmoment⟩ := refreshChain_moments μ U cU CU A m KU hU T k hT hk
  let G := eLpNorm (id : E → E) (ENNReal.ofReal k) (stdGaussian E)
  let M := eLpNorm (fun z : E × E => (1 + ‖z.1‖ + ‖z.2‖) ^ (1 : ℝ))
    (ENNReal.ofReal k) ((gibbsLawU μ U).prod (stdGaussian E))
  let C := 2 * C₀ + Real.sqrt 2 * G.toReal + M.toReal + 1
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hp : 1 ≤ ENNReal.ofReal k := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hk
  have hG : G ≠ ⊤ := (IsGaussian.memLp_id (stdGaussian E) (ENNReal.ofReal k)
    ENNReal.ofReal_ne_top).eLpNorm_ne_top
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Ω _ P _ q₀ B hq₀ hlaw hB hind h hh0 hh t ht
  let i := ⌊t / h⌋₊
  let Q : ℕ → Ω → E := fun j ω => refreshChain U h (q₀ ω) (B ω) j
  let ξ : ℕ → Ω → E := fun j ω => h ^ (-(1 / 2 : ℝ)) •
    (B ω (((j : ℝ) + 1) * h) - B ω (j * h))
  let R : Ω → E := fun ω => ∑ j ∈ Finset.range i,
    refreshRem U (Real.sqrt (2 * h)) (Q j ω) (ξ j ω)
  let F : Ω → E := fun ω => gradient U (Q i ω)
  let D : Ω → E := fun ω => B ω t - B ω (i * h)
  have hslot := grid_slot T h t hh0 ht
  have hqm (j : ℕ) : Measurable (Q j) :=
    measurable_refreshChain U cU CU A m KU hU h q₀ B hq₀ hB.measurable j
  have hξm (j : ℕ) : Measurable (ξ j) :=
    (((continuous_eval_const _).measurable.comp hB.measurable).sub
      ((continuous_eval_const _).measurable.comp hB.measurable)).const_smul _
  have hRm : AEStronglyMeasurable R P := by
    have hm : AEStronglyMeasurable (∑ j ∈ Finset.range i, fun ω =>
        refreshRem U (Real.sqrt (2 * h)) (Q j ω) (ξ j ω)) P := by
      apply Finset.aestronglyMeasurable_sum
      intro j _
      exact ((measurable_refreshRem U cU CU A m KU hU _).comp
        ((hqm j).prodMk (hξm j))).aestronglyMeasurable
    have heq : R = ∑ j ∈ Finset.range i, fun ω =>
        refreshRem U (Real.sqrt (2 * h)) (Q j ω) (ξ j ω) := by
      funext ω
      simp only [R, Finset.sum_apply]
    rw [heq]
    exact hm
  have hFm : AEStronglyMeasurable F P :=
    ((continuous_gradient_potential U cU CU A m KU hU).measurable.comp
      (hqm i)).aestronglyMeasurable
  have hii : (i : ℝ) ≤ T / h + 1 := by
    have hi0 := Nat.floor_le (div_nonneg ht.1 hh0.le)
    have hit : t / h ≤ T / h := (div_le_div_iff_of_pos_right hh0).2 ht.2
    dsimp [i]
    linarith
  have hr := hmoment P q₀ B hq₀ hlaw hB hind h hh0 hh i hii
  have hRlp : eLpNorm R (ENNReal.ofReal k) P ≤ ENNReal.ofReal (C₀ * h ^ (1 / 2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hRm,
      ENNReal.toReal_ofReal hk0.le]
    exact hr.1
  have hFlp : eLpNorm F (ENNReal.ofReal k) P ≤ ENNReal.ofReal C₀ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hFm,
      ENNReal.toReal_ofReal hk0.le]
    exact hr.2
  have hδ0 : 0 ≤ t - i * h := by linarith [hslot.2.1]
  have hδ1 : t - i * h ≤ h := by linarith [hslot.2.2]
  have hDlp : eLpNorm D (ENNReal.ofReal k) P ≤ ENNReal.ofReal (G.toReal * h ^ (1 / 2 : ℝ)) := by
    rw [brownian_increment_lp B hB (i * h) t k (by positivity) ht.1 hk0]
    change G * ENNReal.ofReal (|t - i * h| ^ (1 / 2 : ℝ)) ≤ _
    nth_rw 1 [← ENNReal.ofReal_toReal hG]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [abs_of_nonneg hδ0]
    exact hδ1
  constructor
  · have heq : (fun ω => refreshChain U h (q₀ ω) (B ω) i -
        chainInterp U h (⌊T / h⌋₊ + 1) (q₀ ω) (B ω) t) =
        R - Real.sqrt 2 • D + (t - i * h) • F := by
      funext ω
      exact chainInterp_error U h hh0 _ i hslot.1 (q₀ ω) (B ω) (hB.zero ω) t hslot.2
    change eLpNorm (fun ω => refreshChain U h (q₀ ω) (B ω) i -
      chainInterp U h (⌊T / h⌋₊ + 1) (q₀ ω) (B ω) t) _ _ ≤ _
    rw [heq]
    calc
      _ ≤ eLpNorm (R - Real.sqrt 2 • D) (ENNReal.ofReal k) P +
          eLpNorm ((t - i * h) • F) (ENNReal.ofReal k) P := eLpNorm_add_le hp
      _ ≤ (eLpNorm R (ENNReal.ofReal k) P + eLpNorm (Real.sqrt 2 • D) (ENNReal.ofReal k) P) +
          eLpNorm ((t - i * h) • F) (ENNReal.ofReal k) P := by
        gcongr
        exact eLpNorm_sub_le hp
      _ ≤ (ENNReal.ofReal (C₀ * h ^ (1 / 2 : ℝ)) +
          ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (G.toReal * h ^ (1 / 2 : ℝ))) +
          ENNReal.ofReal (t - i * h) * ENNReal.ofReal C₀ := by
        rw [eLpNorm_const_smul, eLpNorm_const_smul,
          Real.enorm_eq_ofReal (Real.sqrt_nonneg 2), Real.enorm_eq_ofReal hδ0]
        gcongr
      _ ≤ ENNReal.ofReal (C * h ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hδ0,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hh1 : h ≤ 1 := by linarith
        have hhs : h ≤ h ^ (1 / 2 : ℝ) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
        have hδ := mul_le_mul_of_nonneg_right (hδ1.trans hhs) hC₀.le
        have hM0 : 0 ≤ M.toReal * h ^ (1 / 2 : ℝ) := by positivity
        dsimp [C]
        nlinarith
  · have hZlaw := refreshChain_law μ U cU CU A m KU hU q₀ B hq₀ hlaw hB hind h hh0 hh i
    have hb := eLpNorm_polynomial_bound μ U cU CU A m KU hU 1 k (by norm_num) hk0
      (fun ω => (Q i ω, ξ i ω)) ((hqm i).prodMk (hξm i)) hZlaw (Q i)
      (hqm i).aestronglyMeasurable 1 zero_le_one (fun ω => by
        simp only [one_mul, Real.rpow_one]
        linarith [norm_nonneg (ξ i ω)])
    change eLpNorm (Q i) _ _ ≤ _
    apply hb.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    simp only [one_mul]
    have hnon : 0 ≤ Real.sqrt 2 * G.toReal := by positivity
    linarith

private theorem nonlinear_defect_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (X Y : Ω → E)
    (hX : Measurable X) (hY : Measurable Y) (C L : ℝ) (hC : 0 ≤ C) (_hL : 0 ≤ L)
    (hXlp : eLpNorm X (ENNReal.ofReal (2 * m)) P ≤ ENNReal.ofReal C)
    (hElp : eLpNorm (X - Y) (ENNReal.ofReal (2 * m)) P ≤ ENNReal.ofReal C)
    (hE2 : eLpNorm (X - Y) 2 P ≤ ENNReal.ofReal L) :
    ∫⁻ ω, ‖gradient U (X ω) - gradient U (Y ω)‖ₑ ∂P ≤
      ENNReal.ofReal (A * (1 + 3 * C) ^ m * L) := by
  let F : Ω → ℝ := fun ω => 1 + ‖X ω‖ + ‖Y ω‖
  let H : Ω → ℝ := fun ω => (1 + 2 * ‖X ω‖) + ‖X ω - Y ω‖
  have hm : 1 ≤ m := hU.lipschitz.2.1
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hA : 0 ≤ A := zero_le_one.trans hU.lipschitz.1
  have hp : 1 ≤ ENNReal.ofReal (2 * m) := by
    have h : (1 : ℝ) ≤ 2 * m := by linarith
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h
  have hFm : Measurable F := (measurable_const.add hX.norm).add hY.norm
  have hEm : Measurable (X - Y) := hX.sub hY
  have hF0 (ω : Ω) : 0 ≤ F ω := by dsimp [F]; positivity
  have hH0 (ω : Ω) : 0 ≤ H ω := by dsimp [H]; positivity
  have hFH (ω : Ω) : F ω ≤ H ω := by
    have hy : ‖Y ω‖ ≤ ‖X ω‖ + ‖X ω - Y ω‖ := by
      have heq : Y ω = X ω - (X ω - Y ω) := by module
      nth_rw 1 [heq]
      exact norm_sub_le _ _
    dsimp [F, H]
    linarith
  have hconst : eLpNorm (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal (2 * m)) P = 1 := by
    rw [eLpNorm_const' _ (by positivity) ENNReal.ofReal_ne_top]
    simp only [enorm_one, measure_univ, ENNReal.one_rpow, mul_one]
  have hFlp : eLpNorm F (ENNReal.ofReal (2 * m)) P ≤ ENNReal.ofReal (1 + 3 * C) := by
    calc
      _ ≤ eLpNorm H (ENNReal.ofReal (2 * m)) P := by
        apply eLpNorm_mono hFm.aestronglyMeasurable
        intro ω
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hF0 ω), abs_of_nonneg (hH0 ω)]
        exact hFH ω
      _ ≤ (eLpNorm (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal (2 * m)) P +
          eLpNorm ((2 : ℝ) • (fun ω => ‖X ω‖)) (ENNReal.ofReal (2 * m)) P) +
          eLpNorm (fun ω => ‖(X - Y) ω‖) (ENNReal.ofReal (2 * m)) P := by
        have heq : H = ((fun _ : Ω => (1 : ℝ)) + (2 : ℝ) • (fun ω => ‖X ω‖)) +
            (fun ω => ‖(X - Y) ω‖) := by
          funext ω
          simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [heq]
        exact (eLpNorm_add_le hp).trans (add_le_add (eLpNorm_add_le hp) le_rfl)
      _ ≤ (1 + ENNReal.ofReal 2 * ENNReal.ofReal C) + ENNReal.ofReal C := by
        rw [hconst, eLpNorm_const_smul, eLpNorm_norm _ hX.aestronglyMeasurable,
          eLpNorm_norm _ hEm.aestronglyMeasurable]
        norm_num only [Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by norm_num) (by positivity),
          ← ENNReal.ofReal_add (by positivity) hC]
        congr 1
        ring
  have hpm : (2 : ℝ≥0∞) * ENNReal.ofReal m = ENNReal.ofReal (2 * m) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpower : eLpNorm (fun ω => F ω ^ m) 2 P ≤ ENNReal.ofReal ((1 + 3 * C) ^ m) := by
    have heq := eLpNorm_norm_rpow F (hFm.aestronglyMeasurable (μ := P)) hm0 (p := 2)
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hF0 _)] at heq
    rw [heq, hpm]
    exact (ENNReal.rpow_le_rpow hFlp hm0.le).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg (by positivity) hm0.le)
  have hpowm : Measurable (fun ω => F ω ^ m) := hFm.pow_const _
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq P
    (by norm_num [Real.holderConjugate_iff] : Real.HolderConjugate 2 2)
    hpowm.enorm.aemeasurable hEm.enorm.aemeasurable
  have hrF := eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hpowm.aestronglyMeasurable (μ := P))
  have hrE := eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hEm.aestronglyMeasurable (μ := P))
  norm_num only [ENNReal.toReal_ofNat] at hrF hrE
  rw [← hrF, ← hrE] at hholder
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal A * (‖F ω ^ m‖ₑ * ‖(X - Y) ω‖ₑ) ∂P := by
      apply lintegral_mono
      intro ω
      have hF1 : 1 ≤ F ω := by dsimp [F]; linarith [norm_nonneg (X ω), norm_nonneg (Y ω)]
      have hb := hU.lipschitz.2.2 (X ω) (Y ω)
      have he : ‖gradient U (X ω) - gradient U (Y ω)‖ ≤ A * F ω ^ m * ‖X ω - Y ω‖ :=
        hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hF1 (by linarith : m - 1 ≤ m)) hA) (norm_nonneg _))
      dsimp only
      rw [← ofReal_norm (gradient U (X ω) - gradient U (Y ω)),
        Real.enorm_eq_ofReal (Real.rpow_nonneg (hF0 ω) _), ← ofReal_norm ((X - Y) ω),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hF0 ω) _), ← ENNReal.ofReal_mul hA]
      exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc, Pi.sub_apply] using he)
    _ = ENNReal.ofReal A * ∫⁻ ω, ‖F ω ^ m‖ₑ * ‖(X - Y) ω‖ₑ ∂P :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal ((1 + 3 * C) ^ m) * ENNReal.ofReal L) := by
      exact mul_le_mul' le_rfl (hholder.trans (mul_le_mul' hpower hE2))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ← ENNReal.ofReal_mul hA]
      congr 1
      ring

private theorem expected_weighted_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω × ℝ → E) (hF : Measurable F)
    (T t b c : ℝ) (ht : t ∈ Set.Icc 0 T) (hc : 0 ≤ c)
    (hbound : ∀ s ∈ Set.Icc 0 T, ∫⁻ ω, ‖F (ω, s)‖ₑ ∂P ≤ ENNReal.ofReal c) :
    ∫⁻ ω, ‖∫ s in (0 : ℝ)..t, Real.exp (b * (t - s)) * ‖F (ω, s)‖‖ₑ ∂P ≤
      ENNReal.ofReal (Real.exp (|b| * T) * c * t) := by
  have hw : Measurable (fun z : Ω × ℝ =>
      ENNReal.ofReal (Real.exp (b * (t - z.2))) * ‖F z‖ₑ) := by fun_prop
  calc
    _ ≤ ∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ) t,
        ENNReal.ofReal (Real.exp (b * (t - s))) * ‖F (ω, s)‖ₑ) ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [intervalIntegral.integral_of_le ht.1]
      simpa only [enorm_mul, Real.enorm_eq_ofReal (Real.exp_nonneg _), enorm_norm] using
        enorm_integral_le_lintegral_enorm
          (μ := volume.restrict (Set.Ioc 0 t)) (fun s => Real.exp (b * (t - s)) * ‖F (ω, s)‖)
    _ = ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω,
        ENNReal.ofReal (Real.exp (b * (t - s))) * ‖F (ω, s)‖ₑ ∂P :=
      lintegral_lintegral_swap hw.aemeasurable
    _ ≤ ∫⁻ _s in Set.Ioc 0 t, ENNReal.ofReal (Real.exp (|b| * T)) * ENNReal.ofReal c := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul'
      · apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        calc
          b * (t - s) ≤ |b| * (t - s) :=
            mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith [hs.2])
          _ ≤ |b| * T := mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) (abs_nonneg b)
      · exact hbound s ⟨hs.1.le, hs.2.trans ht.2⟩
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) hc)]

/-- Prop. S7.8 (convergence of the refresh chain): `𝔼|q_{⌊t/h⌋} - q(t)| ≤ C₈h^{1/2}` (`C₈` depends
on the potential and `T` only). -/
theorem refreshChain_l1_error (μ : Measure E) [μ.IsAddHaarMeasure] (U : E → ℝ)
    (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU) (T : ℝ) (hT : 0 < T) :
    ∃ C₈ : ℝ, 0 < C₈ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q₀ : Ω → E) (B : Ω → C(ℝ, E)), Measurable q₀ →
      P.map q₀ = gibbsLawU μ U → IsStdBrownian P B → IndepFun q₀ B P →
      ∀ h : ℝ, 0 < h → h ≤ 1 / 2 → ∀ t ∈ Set.Icc 0 T,
        ∫⁻ ω, ‖refreshChain U h (q₀ ω) (B ω) ⌊t / h⌋₊ -
            langevinSol U (q₀ ω) (Real.sqrt 2 • B ω) t‖ₑ ∂P ≤
          ENNReal.ofReal (C₈ * h ^ (1 / 2 : ℝ)) := by
  have hm : 1 ≤ m := hU.lipschitz.2.1
  have hA : 0 ≤ A := zero_le_one.trans hU.lipschitz.1
  obtain ⟨C₂, hC₂, he₂⟩ := interpolation_moment μ U cU CU A m KU hU T 2 hT (by norm_num)
  obtain ⟨Cₘ, hCₘ, heₘ⟩ := interpolation_moment μ U cU CU A m KU hU T (2 * m) hT (by linarith)
  let K := A * (1 + 3 * Cₘ) ^ m * C₂
  let C₈ := C₂ + Real.exp (|KU| * T) * T * K + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C₈, by dsimp [C₈]; positivity, ?_⟩
  intro Ω _ P _ q₀ B hq₀ hlaw hB hind h hh0 hh t ht
  have ht0 : 0 ≤ t := ht.1
  let X : ℝ → Ω → E := fun s ω => refreshChain U h (q₀ ω) (B ω) ⌊s / h⌋₊
  let Y : ℝ → Ω → E := fun s ω => chainInterp U h (⌊T / h⌋₊ + 1) (q₀ ω) (B ω) s
  let F : Ω × ℝ → E := fun z => gradient U (X z.2 z.1) - gradient U (Y z.2 z.1)
  have hXm (s : ℝ) : Measurable (X s) :=
    measurable_refreshChain U cU CU A m KU hU h q₀ B hq₀ hB.measurable _
  have hYm (s : ℝ) : Measurable (Y s) :=
    measurable_chainInterp U cU CU A m KU hU h _ q₀ B hq₀ hB.measurable s
  have hXjoint := measurable_gridChain_joint U cU CU A m KU hU h q₀ B hq₀ hB.measurable
  have hYjoint := measurable_chainInterp_joint U cU CU A m KU hU h
    (⌊T / h⌋₊ + 1) q₀ B hq₀ hB.measurable
  have hg := (continuous_gradient_potential U cU CU A m KU hU).measurable
  have hFm : Measurable F := (hg.comp hXjoint).sub (hg.comp hYjoint)
  have hδ : h ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hh0.le (by linarith) (by norm_num)
  have h2 (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      eLpNorm (X s - Y s) 2 P ≤ ENNReal.ofReal (C₂ * h ^ (1 / 2 : ℝ)) := by
    simpa only [ENNReal.ofReal_ofNat, X, Y, Pi.sub_def] using
      (he₂ P q₀ B hq₀ hlaw hB hind h hh0 hh s hs).1
  have hdefect (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      ∫⁻ ω, ‖F (ω, s)‖ₑ ∂P ≤ ENNReal.ofReal (K * h ^ (1 / 2 : ℝ)) := by
    have hms := heₘ P q₀ B hq₀ hlaw hB hind h hh0 hh s hs
    have hem0 : eLpNorm (X s - Y s) (ENNReal.ofReal (2 * m)) P ≤
        ENNReal.ofReal (Cₘ * h ^ (1 / 2 : ℝ)) := by
      simpa only [X, Y, Pi.sub_def] using hms.1
    have hel : eLpNorm (X s - Y s) (ENNReal.ofReal (2 * m)) P ≤ ENNReal.ofReal Cₘ :=
      hem0.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    have hb := nonlinear_defect_bound P U cU CU A m KU hU (X s) (Y s) (hXm s) (hYm s)
      Cₘ (C₂ * h ^ (1 / 2 : ℝ)) hCₘ.le (by positivity) hms.2 hel (h2 s hs)
    convert hb using 1
    congr 1
    dsimp [K]
    ring
  have hE1 : ∫⁻ ω, ‖(X t - Y t) ω‖ₑ ∂P ≤ ENNReal.ofReal (C₂ * h ^ (1 / 2 : ℝ)) := by
    have he := (eLpNorm_le_eLpNorm_of_exponent_le (f := X t - Y t) (μ := P)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (h2 t ht)
    rwa [eLpNorm_one_eq_lintegral_enorm ((hXm t).sub (hYm t)).aestronglyMeasurable] at he
  have hi := expected_weighted_integral_bound P F hFm T t KU (K * h ^ (1 / 2 : ℝ)) ht
    (by positivity) hdefect
  have hpoint (ω : Ω) :
      ‖X t ω - langevinSol U (q₀ ω) (Real.sqrt 2 • B ω) t‖ₑ ≤ ‖(X t - Y t) ω‖ₑ +
        ‖∫ s in (0 : ℝ)..t, Real.exp (KU * (t - s)) * ‖F (ω, s)‖‖ₑ := by
    have hb := pathwise_grid_error U cU CU A m KU hU T h hT hh0 (q₀ ω) (B ω) (hB.zero ω) t ht
    have ha := ENNReal.ofReal_le_ofReal hb
    rw [ofReal_norm] at ha
    refine ha.trans (ENNReal.ofReal_add_le.trans ?_)
    simpa only [ofReal_norm, X, Y, F, Pi.sub_apply] using add_le_add le_rfl
      (Real.ofReal_le_enorm (∫ s in (0 : ℝ)..t, Real.exp (KU * (t - s)) * ‖F (ω, s)‖))
  calc
    _ ≤ ∫⁻ ω, ‖(X t - Y t) ω‖ₑ +
        ‖∫ s in (0 : ℝ)..t, Real.exp (KU * (t - s)) * ‖F (ω, s)‖‖ₑ ∂P :=
      lintegral_mono hpoint
    _ = (∫⁻ ω, ‖(X t - Y t) ω‖ₑ ∂P) +
        ∫⁻ ω, ‖∫ s in (0 : ℝ)..t, Real.exp (KU * (t - s)) * ‖F (ω, s)‖‖ₑ ∂P :=
      lintegral_add_left ((hXm t).sub (hYm t)).enorm _
    _ ≤ ENNReal.ofReal (C₂ * h ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal (Real.exp (|KU| * T) * (K * h ^ (1 / 2 : ℝ)) * t) :=
      add_le_add hE1 hi
    _ ≤ ENNReal.ofReal (C₈ * h ^ (1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hTt : 0 ≤ T - t := sub_nonneg.mpr ht.2
      have hpos : 0 ≤ Real.exp (|KU| * T) * K * (T - t) * h ^ (1 / 2 : ℝ) := by positivity
      have hpow : 0 ≤ h ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh0.le _
      dsimp [C₈]
      nlinarith

section Invariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem refreshChain_marginal_law (μ : Measure E) [μ.IsAddHaarMeasure] (U : E → ℝ)
    (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU) (q₀ : Ω → E)
    (B : Ω → C(ℝ, E)) (hq₀ : Measurable q₀) (hlaw : P.map q₀ = gibbsLawU μ U)
    (hB : IsStdBrownian P B) (hind : IndepFun q₀ B P) (h : ℝ) (hh0 : 0 < h) (hh : h ≤ 1 / 2)
    (j : ℕ) : P.map (fun ω => refreshChain U h (q₀ ω) (B ω) j) = gibbsLawU μ U := by
  have hj := refreshChain_law μ U cU CU A m KU hU q₀ B hq₀ hlaw hB hind h hh0 hh j
  have hm : Measurable (fun ω => (refreshChain U h (q₀ ω) (B ω) j,
      h ^ (-(1 / 2 : ℝ)) • (B ω (((j : ℝ) + 1) * h) - B ω (j * h)))) :=
    (measurable_refreshChain U cU CU A m KU hU h q₀ B hq₀ hB.measurable j).prodMk
    ((((continuous_eval_const _).measurable.comp hB.measurable).sub
      ((continuous_eval_const _).measurable.comp hB.measurable)).const_smul (h ^ (-(1 / 2 : ℝ))))
  have hmap := congrArg (fun ν : Measure (E × E) => ν.map Prod.fst) hj
  rw [Measure.map_map measurable_fst hm, Measure.map_fst_prod, measure_univ, one_smul] at hmap
  exact hmap

/-- Thm. S7.9 (finite-dimensional Langevin invariance): `Law q(t) = ν` for every `t ≥ 0`. -/
theorem langevin_gibbs_invariant (μ : Measure E) [μ.IsAddHaarMeasure] (U : E → ℝ)
    (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU) (q₀ : Ω → E)
    (B : Ω → C(ℝ, E)) (hq₀ : Measurable q₀) (hlaw : P.map q₀ = gibbsLawU μ U)
    (hB : IsStdBrownian P B) (hind : IndepFun q₀ B P) (t : ℝ) (ht : 0 ≤ t) :
    P.map (fun ω ↦ langevinSol U (q₀ ω) (Real.sqrt 2 • B ω) t) = gibbsLawU μ U := by
  let Z : Ω → E := fun ω => langevinSol U (q₀ ω) (Real.sqrt 2 • B ω) t
  have hZm : Measurable Z :=
    (continuous_eval_const t).measurable.comp
      ((InfiniteVolume.Stochastic.continuous_langevinSol U cU CU A m KU hU).measurable.comp
        (hq₀.prodMk (hB.measurable.const_smul (Real.sqrt 2))))
  let h : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
  have hh0 (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hh (n : ℕ) : h n ≤ 1 / 2 := by
    dsimp [h]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let X : ℕ → Ω → E := fun n ω => refreshChain U (h n) (q₀ ω) (B ω) ⌊t / h n⌋₊
  have hXm (n : ℕ) : Measurable (X n) :=
    measurable_refreshChain U cU CU A m KU hU (h n) q₀ B hq₀ hB.measurable _
  have hXlaw (n : ℕ) : P.map (X n) = gibbsLawU μ U :=
    refreshChain_marginal_law μ U cU CU A m KU hU q₀ B hq₀ hlaw hB hind (h n) (hh0 n) (hh n) _
  obtain ⟨C, hC, herr⟩ := refreshChain_l1_error μ U cU CU A m KU hU (t + 1) (by linarith)
  have hlim : Tendsto h atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun n => h n ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    hlim.rpow_const_nhds_zero (by norm_num)
  have hupper : Tendsto (fun n => ENNReal.ofReal (C * h n ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto (C * 0)).comp (hpow.const_mul C)
  have he : Tendsto (fun n => eLpNorm (X n - Z) 1 P) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => bot_le)
    intro n
    dsimp only
    rw [eLpNorm_one_eq_lintegral_enorm ((hXm n).sub hZm).aestronglyMeasurable]
    simpa only [Pi.sub_apply, X, Z] using
      herr P q₀ B hq₀ hlaw hB hind (h n) (hh0 n) (hh n) t ⟨ht, by linarith⟩
  have hi := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≠ 0) he
  have hd := hi.tendstoInDistribution_of_aemeasurable (fun n => (hXm n).aemeasurable)
    hZm.aemeasurable
  have hν : IsProbabilityMeasure (gibbsLawU μ U) :=
    (InfiniteVolume.Stochastic.gibbsLawU_spec μ U cU CU A m KU hU).2.2.1
  have hconv := hd.tendsto
  simp only [hXlaw] at hconv
  let νg : ProbabilityMeasure E := ⟨gibbsLawU μ U, hν⟩
  let νz : ProbabilityMeasure E := ⟨P.map Z, inferInstance⟩
  change Tendsto (fun _ : ℕ => νg) atTop (𝓝 νz) at hconv
  have heq : νg = νz := tendsto_nhds_unique tendsto_const_nhds hconv
  exact (congrArg (fun ν : ProbabilityMeasure E => (ν : Measure E)) heq).symm

end Invariance

end

end InfiniteVolume.Stochastic
