module

public import InfiniteVolume.LittlewoodPaley.HolderNorm
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Limits of the periodic approximations

Almost-sure convergence, local Hölder convergence, and identification of the limiting law in
Theorem 1.1 (Deviation 25 in `docs/ERRATA-AND-DEVIATIONS.md`).
-/

public section

open Filter MeasureTheory Topology

namespace InfiniteVolume

private lemma dyadic_rpow_eq (n : ℕ) (b : ℝ) :
    ((2 : ℝ) ^ n) ^ b = ((2 : ℝ) ^ b) ^ n := by
  calc
    ((2 : ℝ) ^ n) ^ b = (2 : ℝ) ^ ((n : ℝ) * b) := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    _ = (2 : ℝ) ^ (b * (n : ℝ)) := by rw [mul_comm]
    _ = ((2 : ℝ) ^ b) ^ n := by
      rw [← Real.rpow_natCast]
      rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]

private lemma holderNorm_enorm_le (α : ℝ) (I : Set ℝ) (f : ℝ → ℂ) {x : ℝ}
    (hx : x ∈ I) : ‖f x‖ₑ ≤ holderNorm α I f := by
  calc
    ‖f x‖ₑ ≤ ⨆ y ∈ I, ‖f y‖ₑ := le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    _ ≤ (⨆ y ∈ I, ‖f y‖ₑ) + _ := le_add_of_nonneg_right bot_le
    _ = holderNorm α I f := by rw [holderNorm]

private lemma spaceTimeHolderNorm_enorm_le (α T : ℝ) (I : Set ℝ)
    (u : ℝ × ℝ → ℂ) {t x : ℝ} (ht : t ∈ Set.Icc (-T) T) (hx : x ∈ I) :
    ‖u (t, x)‖ₑ ≤ spaceTimeHolderNorm α T I u := by
  calc
    ‖u (t, x)‖ₑ ≤ holderNorm α I (fun y ↦ u (t, y)) := by
      exact holderNorm_enorm_le α I (fun y ↦ u (t, y)) hx
    _ ≤ ⨆ s ∈ Set.Icc (-T) T, holderNorm α I (fun y ↦ u (s, y)) :=
      le_iSup_of_le t (le_iSup_of_le ht le_rfl)
    _ = spaceTimeHolderNorm α T I u := by rw [spaceTimeHolderNorm]

private lemma summable_dyadic_decay_succ (C a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => C * ((2 : ℝ) ^ (n + 1)) ^ (-a)) := by
  let q : ℝ := (2 : ℝ) ^ (-a)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable (fun n : ℕ => q ^ (n + 1)) := by
    simpa [Nat.add_comm] using
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq0 hq1)
  have hmul : Summable (fun n : ℕ => C * q ^ (n + 1)) := hgeom.mul_left C
  apply hmul.congr
  intro n
  dsimp [q]
  exact congrArg (fun x : ℝ => C * x) (dyadic_rpow_eq (n + 1) (-a)).symm

private lemma geometric_tail (C q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑' k : ℕ, C * q ^ (n + k + 1) = C * q ^ (n + 1) * (1 - q)⁻¹ := by
  calc
    ∑' k : ℕ, C * q ^ (n + k + 1) =
        ∑' k : ℕ, (C * q ^ (n + 1)) * q ^ k := by
      apply tsum_congr
      intro k
      rw [show n + k + 1 = (n + 1) + k by omega, pow_add]
      ring
    _ = C * q ^ (n + 1) * (∑' k : ℕ, q ^ k) := tsum_mul_left
    _ = C * q ^ (n + 1) * (1 - q)⁻¹ := by
      rw [tsum_geometric_of_lt_one hq0 hq1]

private lemma geometric_tail_eq (C q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑' k : ℕ, C * q ^ (n + k + 1) = (C * q * (1 - q)⁻¹) * q ^ n := by
  rw [geometric_tail C q hq0 hq1 n, pow_succ]
  ring

private lemma ae_eventually_not_mem_of_summable_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : ℕ → Set Ω) (d : ℕ → ℝ) (hd : Summable d)
    (hbound : ∀ n, P (s n) ≤ ENNReal.ofReal (d n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ s n := by
  have hsumBound : (∑' n : ℕ, ENNReal.ofReal (d n)) ≠ ⊤ :=
    (hd.tsum_ofReal_lt_top).ne
  have hsum : ∑' n : ℕ, P (s n) ≠ ⊤ :=
    ne_top_of_le_ne_top hsumBound (tsum_le_tsum hbound)
  have hfinite : ∀ᵐ ω ∂P, {n : ℕ | ω ∈ s n}.Finite :=
    ae_finite_setOfPred_mem hsum
  filter_upwards [hfinite] with ω hω
  obtain ⟨N, hN⟩ := hω.bddAbove
  have hnot : ∀ᶠ n : ℕ in atTop, ω ∉ s n := by
    rw [eventually_atTop]
    refine ⟨N + 1, ?_⟩
    intro n hn hmem
    have hle := hN hmem
    omega
  exact hnot

private lemma geometric_partial_tail (C q : ℝ) (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {N m n : ℕ} (hNm : N ≤ m) :
    ∑ i ∈ Finset.Ico m n, C * q ^ (i + 1) ≤ (C * q * (1 - q)⁻¹) * q ^ N := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hs : Summable (fun k : ℕ => C * q ^ (m + k + 1)) := by
    have h := (summable_geometric_of_lt_one hq0 hq1).mul_left (C * q ^ (m + 1))
    apply h.congr
    intro k
    rw [show m + k + 1 = (m + 1) + k by omega, pow_add]
    ring
  have hs' : Summable (fun k : ℕ => C * q ^ (N + k + 1)) := by
    have h := (summable_geometric_of_lt_one hq0 hq1).mul_left (C * q ^ (N + 1))
    apply h.congr
    intro k
    rw [show N + k + 1 = (N + 1) + k by omega, pow_add]
    ring
  calc
    (∑ k ∈ Finset.range (n - m), C * q ^ (m + k + 1)) ≤
        ∑' k, C * q ^ (m + k + 1) :=
      hs.sum_le_tsum _ (by intro k hk; positivity)
    _ ≤ ∑' k, C * q ^ (N + k + 1) := hs.tsum_le_tsum (fun k =>
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq0 (le_of_lt hq1) (by omega)) hC) hs'
    _ = (C * q * (1 - q)⁻¹) * q ^ N := geometric_tail_eq C q hq0 hq1 N

private lemma spaceTimeHolderNorm_limit_le_of_adjacent
    (α T : ℝ) (I : Set ℝ) (v : ℕ → ℝ × ℝ → ℂ) (f : ℝ × ℝ → ℂ)
    (C q : ℝ) (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ)
    (hpoint : ∀ z, Tendsto (fun m => v m z) atTop (𝓝 (f z)))
    (hadj : ∀ k, n ≤ k →
      spaceTimeHolderNorm α T I (fun z => v (k + 1) z - v k z) ≤
        ENNReal.ofReal (C * q ^ (k + 1))) :
    spaceTimeHolderNorm α T I (fun z => f z - v n z) ≤
      ENNReal.ofReal ((C*q*(1-q)⁻¹)*q^n) := by
  have htail : ∀ j : ℕ,
      spaceTimeHolderNorm α T I (fun z => v (n+j) z - v n z) ≤
        ∑ k ∈ Finset.range j, ENNReal.ofReal (C * q^(n+k+1)) := by
    intro j
    induction j with
    | zero => simp [spaceTimeHolderNorm, holderNorm]
    | succ j ih =>
      have hrec : (fun z => v (n + (j+1)) z - v n z) =
          (fun z => v (n+j) z - v n z) + (fun z => v (n+j+1) z - v (n+j) z) := by
        have hindex : n + (j + 1) = n + j + 1 := by omega
        funext z
        rw [hindex]
        simp only [Pi.add_apply]
        abel
      rw [hrec]
      calc
        _ ≤ spaceTimeHolderNorm α T I (fun z => v (n+j) z - v n z) +
              spaceTimeHolderNorm α T I (fun z => v (n+j+1) z - v (n+j) z) :=
          spaceTimeHolderNorm_add_le α T I _ _
        _ ≤ (∑ k ∈ Finset.range j, ENNReal.ofReal (C*q^(n+k+1))) +
              ENNReal.ofReal (C*q^(n+j+1)) :=
          add_le_add ih (hadj (n+j) (Nat.le_add_right n j))
        _ = ∑ k ∈ Finset.range (j+1), ENNReal.ofReal (C*q^(n+k+1)) := by
          rw [Finset.sum_range_succ]
  have htailE :
      ∑' k : ℕ, ENNReal.ofReal (C*q^(n+k+1)) =
        ENNReal.ofReal ((C*q*(1-q)⁻¹)*q^n) := by
    have hs : Summable (fun k : ℕ => C * q^(n+k+1)) := by
      have hg := summable_geometric_of_lt_one hq0 hq1
      have hs' := hg.mul_left (C * q^(n+1))
      apply hs'.congr
      intro k
      rw [show n+k+1 = (n+1)+k by omega, pow_add]
      ring
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg hC (pow_nonneg hq0 _)) hs]
    rw [geometric_tail_eq C q hq0 hq1 n]
  have hB : ∀ᶠ m : ℕ in atTop,
      spaceTimeHolderNorm α T I (fun z => v m z - v n z) ≤
        ENNReal.ofReal ((C*q*(1-q)⁻¹)*q^n) := by
    filter_upwards [eventually_atTop.2 ⟨n, fun m hm => by
      let j := m-n
      have hj : n+j=m := Nat.add_sub_of_le hm
      calc
        spaceTimeHolderNorm α T I (fun z => v m z - v n z) =
            spaceTimeHolderNorm α T I (fun z => v (n+j) z - v n z) := by rw [hj]
        _ ≤ ∑ k ∈ Finset.range j, ENNReal.ofReal (C*q^(n+k+1)) := htail j
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (C*q^(n+k+1)) := sum_le_tsum _
        _ = ENNReal.ofReal ((C*q*(1-q)⁻¹)*q^n) := htailE⟩] with m hm
    exact hm
  have hconv : ∀ z, Tendsto (fun m => v m z - v n z) atTop (𝓝 (f z - v n z)) := by
    intro z
    exact (hpoint z).sub tendsto_const_nhds
  exact spaceTimeHolderNorm_le_of_tendsto α T I (fun m z => v m z - v n z)
    (fun z => f z - v n z) hconv _ hB

private lemma cauchySeq_of_local_geometric_adjacent
    (v : ℕ → C(ℝ × ℝ, ℂ))
    (hloc : ∀ K : Set (ℝ × ℝ), IsCompact K →
      ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∃ N : ℕ,
        ∀ k ≥ N, ∀ z ∈ K, dist (v (k+1) z) (v k z) ≤ C * q^(k+1)) :
    CauchySeq v := by
  rw [ContinuousMap.hasBasis_compactConvergenceUniformity.cauchySeq_iff]
  intro p hp
  obtain ⟨C, q, hC, hq0, hq1, N, hadj⟩ := hloc p.1 hp.1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_uniformity_dist.mp hp.2
  let D := C * q * (1-q)⁻¹
  have hpow : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have htail : Tendsto (fun n : ℕ => D*q^n) atTop (𝓝 0) := by
    simpa [D] using hpow.const_mul (C*q*(1-q)⁻¹)
  obtain ⟨Nε, hNε⟩ := eventually_atTop.1 (htail.eventually (Iio_mem_nhds hε))
  refine ⟨max N Nε, ?_⟩
  intro m hm n hn z hz
  have hNm : N ≤ max N Nε := le_max_left _ _
  have hNεm : Nε ≤ max N Nε := le_max_right _ _
  have hgeom : ∑ i ∈ Finset.Ico m n, C*q^(i+1) ≤ D*q^(max N Nε) := by
    by_cases hmn : m ≤ n
    · exact geometric_partial_tail C q hC hq0 hq1 (N := max N Nε) hm
    · have hnm : n ≤ m := le_of_not_ge hmn
      rw [Finset.Ico_eq_empty_of_le hnm]
      simp only [Finset.sum_empty, ge_iff_le]
      positivity
  have hsmall : D*q^(max N Nε) < ε := hNε (max N Nε) hNεm
  have hdist : dist (v m z) (v n z) < ε := by
    by_cases hmn : m ≤ n
    · have hstep : ∀ {k}, m ≤ k → k < n →
          dist (v k z) (v (k+1) z) ≤ C*q^(k+1) := by
        intro k hmk hkn
        simpa only [dist_comm] using hadj k (le_trans hNm (le_trans hm hmk)) z hz
      have htriangle := dist_le_Ico_sum_of_dist_le hmn hstep
      have hsum : ∑ i ∈ Finset.Ico m n, C*q^(i+1) ≤ D*q^(max N Nε) := hgeom
      exact lt_of_le_of_lt (htriangle.trans hsum) hsmall
    · have hnm : n ≤ m := le_of_not_ge hmn
      have hstep : ∀ {k}, n ≤ k → k < m →
          dist (v k z) (v (k+1) z) ≤ C*q^(k+1) := by
        intro k hnk hkm
        simpa only [dist_comm] using hadj k (le_trans hNm (le_trans hn hnk)) z hz
      have htriangle := dist_le_Ico_sum_of_dist_le hnm hstep
      have hsum : ∑ i ∈ Finset.Ico n m, C*q^(i+1) ≤ D*q^(max N Nε) :=
        geometric_partial_tail C q hC hq0 hq1 (N := max N Nε) hn
      have hrev : dist (v n z) (v m z) < ε :=
        lt_of_le_of_lt (htriangle.trans hsum) hsmall
      calc
        dist (v m z) (v n z) = dist (v n z) (v m z) := dist_comm _ _
        _ < ε := hrev
  change (v m z, v n z) ∈ p.2
  exact hball hdist

private noncomputable def limitExponent (m : ℕ) : ℝ := 1 / 2 - 1 / ((m : ℝ) + 3)

private lemma limitExponent_mem (m : ℕ) : limitExponent m ∈ Set.Ico (0 : ℝ) (1 / 2) := by
  constructor
  · dsimp [limitExponent]
    have hm : (1 : ℝ) / ((m : ℝ) + 3) ≤ 1 / 3 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      norm_num
    linarith
  · dsimp [limitExponent]
    exact sub_lt_self _ (by positivity)

private lemma limitExponent_tendsto :
    Tendsto limitExponent atTop (𝓝 (1 / 2 : ℝ)) := by
  have hden : Tendsto (fun m : ℕ => (m : ℝ) + 3) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (b - 3)] with m hm
    linarith
  have hinv : Tendsto (fun m : ℕ => ((m : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
    hden.inv_tendsto_atTop
  change Tendsto (fun m : ℕ => (1 / 2 : ℝ) - 1 / ((m : ℝ) + 3)) atTop
    (𝓝 (1 / 2 : ℝ))
  simpa [div_eq_mul_inv] using tendsto_const_nhds.sub hinv

private lemma ae_eventually_not_bad_adjacent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (v : ℕ → Ω → C(ℝ × ℝ, ℂ)) (C a α T : ℝ)
    (ha : 0 < a)
    (hbound : ∀ n : ℕ,
      P {ω | ENNReal.ofReal (C * ((2 : ℝ) ^ (n + 1)) ^ (-a)) <
        spaceTimeHolderNorm α T
          (Set.Icc (-((2 : ℝ) ^ (n + 1)) ^ a) (((2 : ℝ) ^ (n + 1)) ^ a))
          (fun z ↦ v (n + 1) ω z - v n ω z)} ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ (n + 1)) ^ (-a))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ¬ ENNReal.ofReal (C * ((2 : ℝ) ^ (n + 1)) ^ (-a)) <
        spaceTimeHolderNorm α T
          (Set.Icc (-((2 : ℝ) ^ (n + 1)) ^ a) (((2 : ℝ) ^ (n + 1)) ^ a))
          (fun z ↦ v (n + 1) ω z - v n ω z) := by
  have h := ae_eventually_not_mem_of_summable_bound P
    (fun n => {ω | ENNReal.ofReal (C * ((2 : ℝ) ^ (n + 1)) ^ (-a)) <
      spaceTimeHolderNorm α T
        (Set.Icc (-((2 : ℝ) ^ (n + 1)) ^ a) (((2 : ℝ) ^ (n + 1)) ^ a))
        (fun z ↦ v (n + 1) ω z - v n ω z)})
    (fun n => C * ((2 : ℝ) ^ (n + 1)) ^ (-a))
    (summable_dyadic_decay_succ C a ha) hbound
  simpa only [Set.mem_ofPred_eq] using h

private lemma two_nat_rpow (m : ℕ) (b : ℝ) :
    ((2 : ℝ) ^ m) ^ b = (2 : ℝ) ^ ((m : ℝ) * b) := by
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]

private lemma dyadic_radius_mono (a : ℝ) (ha : 0 < a) {n k : ℕ} (hnk : n ≤ k) :
    ((2 : ℝ) ^ n) ^ (a / 2) ≤ ((2 : ℝ) ^ (k + 1)) ^ a := by
  rw [two_nat_rpow, two_nat_rpow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hnk' : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
  have hpow := mul_le_mul_of_nonneg_right hnk' (le_of_lt ha)
  have hn0 : 0 ≤ (n : ℝ) * a := mul_nonneg (Nat.cast_nonneg n) (le_of_lt ha)
  calc
    (n : ℝ) * (a / 2) = ((n : ℝ) * a) / 2 := by ring
    _ ≤ (n : ℝ) * a := by nlinarith
    _ ≤ (k : ℝ) * a := hpow
    _ ≤ ((k + 1 : ℕ) : ℝ) * a := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (le_of_lt ha)

private lemma ennreal_geometric_tail (C q : ℝ) (hC : 0 ≤ C) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (n : ℕ) :
    ∑' k : ℕ, ENNReal.ofReal (C * q^(n+k+1)) =
      ENNReal.ofReal ((C*q*(1-q)⁻¹)*q^n) := by
  have hs : Summable (fun k : ℕ => C * q^(n+k+1)) := by
    have hg := summable_geometric_of_lt_one hq0 hq1
    have hs' := hg.mul_left (C * q^(n+1))
    apply hs'.congr
    intro k
    rw [show n+k+1 = (n+1)+k by omega, pow_add]
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg hC (pow_nonneg hq0 _)) hs]
  rw [geometric_tail_eq C q hq0 hq1 n]

/-- Summable adjacent bounds give a measurable path-space limit, local Hölder convergence, and a
quantitative tail estimate. -/
theorem exists_limit_of_adjacent (C₀ a₀ : ℝ → ℝ → ℝ)
    (hCa : ∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ, 1 ≤ T →
      1 ≤ C₀ α T ∧ 0 < a₀ α T) :
    ∃ C' η' : ℝ → ℝ → ℝ,
      (∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ, 1 ≤ T →
        1 ≤ C' α T ∧ 0 < η' α T) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (v : ℕ → Ω → C(ℝ × ℝ, ℂ)), (∀ n, Measurable (v n)) →
        (∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ, 1 ≤ T → ∀ n : ℕ,
          P {ω | ENNReal.ofReal (C₀ α T * ((2 : ℝ) ^ (n + 1)) ^ (-a₀ α T)) <
            spaceTimeHolderNorm α T
              (Set.Icc (-((2 : ℝ) ^ (n + 1)) ^ a₀ α T) (((2 : ℝ) ^ (n + 1)) ^ a₀ α T))
              (fun z ↦ v (n + 1) ω z - v n ω z)} ≤
            ENNReal.ofReal (C₀ α T * ((2 : ℝ) ^ (n + 1)) ^ (-a₀ α T))) →
        ∃ w : Ω → C(ℝ × ℝ, ℂ), Measurable w ∧
          (∀ᵐ ω ∂P, Tendsto (fun n ↦ v n ω) atTop (𝓝 (w ω))) ∧
          (∀ᵐ ω ∂P, ∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ,
            1 ≤ T → ∀ a b : ℝ,
            Tendsto
              (fun n ↦ spaceTimeHolderNorm α T (Set.Icc a b)
                (fun z ↦ w ω z - v n ω z)) atTop (𝓝 0)) ∧
          ∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ, 1 ≤ T → ∀ n : ℕ,
            P {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η' α T)) <
                spaceTimeHolderNorm α T
                  (Set.Icc (-((2 : ℝ) ^ n) ^ η' α T) (((2 : ℝ) ^ n) ^ η' α T))
                  (fun z ↦ w ω z - v n ω z)} ≤
              ENNReal.ofReal (C' α T * ((2 : ℝ) ^ n) ^ (-η' α T)) := by
  classical
  let η' : ℝ → ℝ → ℝ := fun α T => a₀ α T / 2
  let qOf : ℝ → ℝ → ℝ := fun α T => (2 : ℝ) ^ (-a₀ α T)
  let DOf : ℝ → ℝ → ℝ := fun α T =>
    C₀ α T * qOf α T * (1 - qOf α T)⁻¹
  let C' : ℝ → ℝ → ℝ := fun α T => max 1 (DOf α T)
  refine ⟨C', η', ?_, ?_⟩
  · intro α hα T hT
    have hparams := hCa α hα T hT
    constructor
    · exact le_max_left _ _
    · dsimp [η']
      linarith [hparams.2]
  · intro Ω _ P _ v hv hprob
    let bad : ℕ → ℕ → ℕ → Set Ω := fun m j n =>
      {ω | ENNReal.ofReal
          (C₀ (limitExponent m) ((j : ℝ) + 1) *
            ((2 : ℝ) ^ (n + 1)) ^ (-a₀ (limitExponent m) ((j : ℝ) + 1))) <
        spaceTimeHolderNorm (limitExponent m) ((j : ℝ) + 1)
          (Set.Icc (-((2 : ℝ) ^ (n + 1)) ^ a₀ (limitExponent m) ((j : ℝ) + 1))
            (((2 : ℝ) ^ (n + 1)) ^ a₀ (limitExponent m) ((j : ℝ) + 1)))
          (fun z ↦ v (n + 1) ω z - v n ω z)}
    have hnotBad (m j : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ bad m j n := by
      have hTj : 1 ≤ (j : ℝ) + 1 := by
        have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hparams := hCa (limitExponent m) (limitExponent_mem m) ((j : ℝ) + 1) hTj
      exact ae_eventually_not_bad_adjacent P v
        (C₀ (limitExponent m) ((j : ℝ) + 1))
        (a₀ (limitExponent m) ((j : ℝ) + 1)) (limitExponent m) ((j : ℝ) + 1)
        hparams.2 (by
          intro n
          simpa [bad] using hprob (limitExponent m) (limitExponent_mem m)
            ((j : ℝ) + 1) hTj n)
    have hgood : ∀ᵐ ω ∂P, ∀ m j, ∀ᶠ n : ℕ in atTop, ω ∉ bad m j n := by
      rw [ae_all_iff]
      intro m
      rw [ae_all_iff]
      intro j
      exact hnotBad m j
    have hcauchyOfGood (ω : Ω) (hω : ∀ m j, ∀ᶠ n : ℕ in atTop, ω ∉ bad m j n) :
        CauchySeq (fun n => v n ω) := by
      apply cauchySeq_of_local_geometric_adjacent
      intro K hK
      obtain ⟨a, ha⟩ := (hK.image continuous_fst).bddBelow
      obtain ⟨b, hb⟩ := (hK.image continuous_fst).bddAbove
      obtain ⟨c, hc⟩ := (hK.image continuous_snd).bddBelow
      obtain ⟨d, hd⟩ := (hK.image continuous_snd).bddAbove
      change ∀ y ∈ Prod.fst '' K, a ≤ y at ha
      change ∀ y ∈ Prod.fst '' K, y ≤ b at hb
      change ∀ y ∈ Prod.snd '' K, c ≤ y at hc
      change ∀ y ∈ Prod.snd '' K, y ≤ d at hd
      let R : ℝ := max (max |a| |b|) (max |c| |d|) + 1
      have haR : |a| ≤ R := by
        dsimp [R]
        linarith [le_max_left |a| |b|,
          le_max_left (max |a| |b|) (max |c| |d|)]
      have hbR : |b| ≤ R := by
        dsimp [R]
        linarith [le_max_right |a| |b|,
          le_max_left (max |a| |b|) (max |c| |d|)]
      have hcR : |c| ≤ R := by
        dsimp [R]
        linarith [le_max_left |c| |d|,
          le_max_right (max |a| |b|) (max |c| |d|)]
      have hdR : |d| ≤ R := by
        dsimp [R]
        linarith [le_max_right |c| |d|,
          le_max_right (max |a| |b|) (max |c| |d|)]
      have hR : 0 < R := by dsimp [R]; positivity
      have hcoords (z : ℝ × ℝ) (hz : z ∈ K) : |z.1| ≤ R ∧ |z.2| ≤ R := by
        have hz1lo : a ≤ z.1 := ha z.1 ⟨z, hz, rfl⟩
        have hz1hi : z.1 ≤ b := hb z.1 ⟨z, hz, rfl⟩
        have hz2lo : c ≤ z.2 := hc z.2 ⟨z, hz, rfl⟩
        have hz2hi : z.2 ≤ d := hd z.2 ⟨z, hz, rfl⟩
        constructor
        · rw [abs_le]
          constructor
          · calc
              -R ≤ -|a| := neg_le_neg haR
              _ ≤ a := neg_abs_le a
              _ ≤ z.1 := hz1lo
          · calc
              z.1 ≤ b := hz1hi
              _ ≤ |b| := le_abs_self b
              _ ≤ R := hbR
        · rw [abs_le]
          constructor
          · calc
              -R ≤ -|c| := neg_le_neg hcR
              _ ≤ c := neg_abs_le c
              _ ≤ z.2 := hz2lo
          · calc
              z.2 ≤ d := hz2hi
              _ ≤ |d| := le_abs_self d
              _ ≤ R := hdR
      obtain ⟨j, hj⟩ := exists_nat_gt R
      have hRj : R ≤ (j : ℝ) + 1 := by linarith
      let Tj : ℝ := (j : ℝ) + 1
      have hTj : 1 ≤ Tj := by
        dsimp [Tj]
        have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      let αb : ℝ := limitExponent 0
      have hαb : αb ∈ Set.Ico (0 : ℝ) (1 / 2) := by
        dsimp [αb]
        exact limitExponent_mem 0
      have hparams := hCa αb hαb Tj hTj
      let Cb : ℝ := C₀ αb Tj
      let ab : ℝ := a₀ αb Tj
      let q : ℝ := (2 : ℝ) ^ (-ab)
      have hqpos : 0 < q := by
        dsimp [q]
        exact Real.rpow_pos_of_pos (by norm_num) _
      have hq0 : 0 ≤ q := le_of_lt hqpos
      have hq1 : q < 1 := by
        dsimp [q]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hparams.2])
      have hrad : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (k + 1)) ^ ab) atTop atTop := by
        apply (tendsto_rpow_atTop hparams.2).comp
        exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
      obtain ⟨Nbad, hNbad⟩ := eventually_atTop.1 (hω 0 j)
      obtain ⟨Nrad, hNrad⟩ := eventually_atTop.1 (hrad.eventually_ge_atTop R)
      refine ⟨Cb, q, ?_, hq0, hq1, max Nbad Nrad, ?_⟩
      · dsimp [Cb]
        linarith [hparams.1]
      · intro k hk z hz
        have hzcoords := hcoords z hz
        have htime : z.1 ∈ Set.Icc (-Tj) Tj := by
          rw [Set.mem_Icc]
          have hz1 := abs_le.mp hzcoords.1
          constructor <;> linarith [hz1.1, hz1.2, hRj]
        have hradius : R ≤ ((2 : ℝ) ^ (k + 1)) ^ ab :=
          hNrad k (le_trans (le_max_right Nbad Nrad) hk)
        have hx : z.2 ∈ Set.Icc (-((2 : ℝ) ^ (k + 1)) ^ ab)
            (((2 : ℝ) ^ (k + 1)) ^ ab) := by
          rw [Set.mem_Icc]
          have hz2 := abs_le.mp hzcoords.2
          constructor <;> linarith [hz2.1, hz2.2, hradius]
        have hkbad : ω ∉ bad 0 j k := hNbad k (le_trans (le_max_left Nbad Nrad) hk)
        have hnot : ¬ ENNReal.ofReal
            (Cb * ((2 : ℝ) ^ (k + 1)) ^ (-ab)) <
            spaceTimeHolderNorm αb Tj
              (Set.Icc (-((2 : ℝ) ^ (k + 1)) ^ ab) (((2 : ℝ) ^ (k + 1)) ^ ab))
              (fun z ↦ v (k + 1) ω z - v k ω z) := by
          simpa [bad, αb, Cb, ab, Tj] using hkbad
        have hnorm := le_of_not_gt hnot
        have hhead := spaceTimeHolderNorm_enorm_le αb Tj
          (Set.Icc (-((2 : ℝ) ^ (k + 1)) ^ ab) (((2 : ℝ) ^ (k + 1)) ^ ab))
          (fun z ↦ v (k + 1) ω z - v k ω z) htime hx
        have hpoint := hhead.trans hnorm
        have hpow : ((2 : ℝ) ^ (k + 1)) ^ (-ab) = q ^ (k + 1) := by
          dsimp [q]
          exact dyadic_rpow_eq (k + 1) (-ab)
        have hreal : ‖v (k + 1) ω z - v k ω z‖ ≤ Cb * q ^ (k + 1) := by
          have hnonneg : 0 ≤ Cb * q ^ (k + 1) :=
            mul_nonneg (by linarith [hparams.1]) (pow_nonneg hq0 _)
          have hpoint' : ENNReal.ofReal ‖v (k + 1) ω z - v k ω z‖ ≤
              ENNReal.ofReal (Cb * q ^ (k + 1)) := by
            simpa only [ofReal_norm, hpow] using hpoint
          exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hpoint'
        rw [dist_eq_norm]
        exact hreal
    let E : Set Ω := {ω | ∃ c : C(ℝ × ℝ, ℂ),
      Tendsto (fun n => v n ω) atTop (𝓝 c)}
    have hE : MeasurableSet E := by
      change MeasurableSet {ω | ∃ c : C(ℝ × ℝ, ℂ),
        Tendsto (fun n => v n ω) atTop (𝓝 c)}
      exact measurableSet_exists_tendsto hv
    let w : Ω → C(ℝ × ℝ, ℂ) := fun ω =>
      if hω : ω ∈ E then Classical.choose hω else 0
    let modified : ℕ → Ω → C(ℝ × ℝ, ℂ) := fun n ω =>
      if ω ∈ E then v n ω else 0
    have hmodified (n : ℕ) : Measurable (modified n) := by
      exact Measurable.ite hE (hv n) measurable_const
    have hmodified_tendsto (ω : Ω) :
        Tendsto (fun n => modified n ω) atTop (𝓝 (w ω)) := by
      by_cases hω : ω ∈ E
      · simpa [modified, w, hω] using Classical.choose_spec hω
      · simp [modified, w, hω]
    have hmodified_tendsto' : Tendsto modified atTop (𝓝 w) :=
      tendsto_pi_nhds.2 hmodified_tendsto
    have hw : Measurable w := measurable_of_tendsto_metrizable hmodified hmodified_tendsto'
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ v n ω) atTop (𝓝 (w ω)) := by
      filter_upwards [hgood] with ω hω
      have hc := hcauchyOfGood ω hω
      obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc
      have hωE : ω ∈ E := ⟨c, hc⟩
      simpa [w, hωE] using Classical.choose_spec hωE
    refine ⟨w, hw, hlim, ?_, ?_⟩
    · have hHolder : ∀ᵐ ω ∂P, ∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ,
          1 ≤ T → ∀ a b : ℝ,
          Tendsto
            (fun n ↦ spaceTimeHolderNorm α T (Set.Icc a b)
              (fun z ↦ w ω z - v n ω z)) atTop (𝓝 0) := by
        filter_upwards [hgood, hlim] with ω hω hlimω
        intro α hα T hT a b
        have hmEv := limitExponent_tendsto.eventually
          (Ioi_mem_nhds hα.2)
        obtain ⟨m, hm⟩ := eventually_atTop.1 hmEv
        have hαle : α ≤ limitExponent m := le_of_lt (hm m le_rfl)
        obtain ⟨j, hj⟩ := exists_nat_gt T
        let Tj : ℝ := (j : ℝ) + 1
        have hTj : 1 ≤ Tj := by
          dsimp [Tj]
          have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        have hTle : T ≤ Tj := by dsimp [Tj]; linarith
        have hparams := hCa (limitExponent m) (limitExponent_mem m) Tj hTj
        let Cb : ℝ := C₀ (limitExponent m) Tj
        let ab : ℝ := a₀ (limitExponent m) Tj
        let q : ℝ := (2 : ℝ) ^ (-ab)
        have hqpos : 0 < q := by
          dsimp [q]
          exact Real.rpow_pos_of_pos (by norm_num) _
        have hq0 : 0 ≤ q := le_of_lt hqpos
        have hq1 : q < 1 := by
          dsimp [q]
          exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hparams.2])
        let R : ℝ := max |a| |b| + 1
        have haR : |a| ≤ R := by dsimp [R]; linarith [le_max_left |a| |b|]
        have hbR : |b| ≤ R := by dsimp [R]; linarith [le_max_right |a| |b|]
        have hrad : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (k + 1)) ^ ab) atTop atTop := by
          apply (tendsto_rpow_atTop hparams.2).comp
          exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        obtain ⟨Nbad, hNbad⟩ := eventually_atTop.1 (hω m j)
        obtain ⟨Nrad, hNrad⟩ := eventually_atTop.1 (hrad.eventually_ge_atTop R)
        let N := max Nbad Nrad
        have hCb : 0 ≤ Cb := by dsimp [Cb]; linarith [hparams.1]
        have hadj (k : ℕ) (hk : N ≤ k) :
            spaceTimeHolderNorm α T (Set.Icc a b)
              (fun z ↦ v (k + 1) ω z - v k ω z) ≤ ENNReal.ofReal (Cb * q^(k+1)) := by
          have hkbad : ω ∉ bad m j k :=
            hNbad k (le_trans (le_max_left Nbad Nrad) hk)
          have hnot : ¬ ENNReal.ofReal
              (Cb * ((2 : ℝ) ^ (k + 1)) ^ (-ab)) <
              spaceTimeHolderNorm (limitExponent m) Tj
                (Set.Icc (-((2 : ℝ) ^ (k + 1)) ^ ab) (((2 : ℝ) ^ (k + 1)) ^ ab))
                (fun z ↦ v (k + 1) ω z - v k ω z) := by
            simpa [bad, Cb, ab, Tj] using hkbad
          have hnorm := le_of_not_gt hnot
          have hradius : R ≤ ((2 : ℝ) ^ (k + 1)) ^ ab :=
            hNrad k (le_trans (le_max_right Nbad Nrad) hk)
          have hI : Set.Icc a b ⊆
              Set.Icc (-((2 : ℝ) ^ (k + 1)) ^ ab) (((2 : ℝ) ^ (k + 1)) ^ ab) := by
            intro x hx
            have hlo : -R ≤ x := by
              calc
                -R ≤ -|a| := neg_le_neg haR
                _ ≤ a := neg_abs_le a
                _ ≤ x := hx.1
            have hhi : x ≤ R := by
              calc
                x ≤ b := hx.2
                _ ≤ |b| := le_abs_self b
                _ ≤ R := hbR
            rw [Set.mem_Icc]
            constructor <;> linarith
          have hmono := spaceTimeHolderNorm_mono hα.1 hαle hTle hI
            (fun z ↦ v (k + 1) ω z - v k ω z)
          have hpow : ((2 : ℝ) ^ (k + 1)) ^ (-ab) = q^(k+1) := by
            dsimp [q]
            exact dyadic_rpow_eq (k + 1) (-ab)
          calc
            _ ≤ spaceTimeHolderNorm (limitExponent m) Tj
                (Set.Icc (-((2 : ℝ) ^ (k + 1)) ^ ab) (((2 : ℝ) ^ (k + 1)) ^ ab))
                (fun z ↦ v (k + 1) ω z - v k ω z) := hmono
            _ ≤ ENNReal.ofReal (Cb * q^(k+1)) := by simpa [hpow] using hnorm
        have hpoint : ∀ z, Tendsto (fun k => v k ω z) atTop (𝓝 (w ω z)) := by
          intro z
          exact (continuous_eval_const z).continuousAt.tendsto.comp hlimω
        let I : Set ℝ := Set.Icc a b
        have htailBound (n : ℕ) (hn : N ≤ n) :
            spaceTimeHolderNorm α T I (fun z ↦ w ω z - v n ω z) ≤
              ENNReal.ofReal ((Cb*q*(1-q)⁻¹)*q^n) := by
          exact spaceTimeHolderNorm_limit_le_of_adjacent α T I
            (fun k z => v k ω z) (fun z => w ω z) Cb q hCb hq0 hq1 n hpoint
            (fun k hk => hadj k (le_trans hn hk))
        have hupper : ∀ᶠ n : ℕ in atTop,
            spaceTimeHolderNorm α T I (fun z ↦ w ω z - v n ω z) ≤
              ENNReal.ofReal ((Cb*q*(1-q)⁻¹)*q^n) := by
          filter_upwards [eventually_atTop.2 ⟨N, fun n hn => htailBound n hn⟩] with n hn
          exact hn
        have hpow : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
        have hdec : Tendsto (fun n : ℕ => (Cb*q*(1-q)⁻¹)*q^n) atTop (𝓝 0) := by
          simpa using hpow.const_mul (Cb*q*(1-q)⁻¹)
        have hdecE : Tendsto
            (fun n : ℕ => ENNReal.ofReal ((Cb*q*(1-q)⁻¹)*q^n)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdec
        have hlower : ∀ᶠ n : ℕ in atTop,
            (0 : ENNReal) ≤ spaceTimeHolderNorm α T I (fun z ↦ w ω z - v n ω z) :=
          Eventually.of_forall fun _ => bot_le
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecE
          hlower hupper
      exact hHolder
    · intro α hα T hT n
      have hparams := hCa α hα T hT
      let Cb : ℝ := C₀ α T
      let ab : ℝ := a₀ α T
      let q : ℝ := (2 : ℝ) ^ (-ab)
      let r : ℝ := (2 : ℝ) ^ (-(ab / 2))
      let D : ℝ := Cb*q*(1-q)⁻¹
      let I (N : ℕ) : Set ℝ := Set.Icc (-((2 : ℝ) ^ N) ^ (ab / 2))
        (((2 : ℝ) ^ N) ^ (ab / 2))
      let badAt (k : ℕ) : Set Ω :=
        {ω | ENNReal.ofReal (Cb * ((2 : ℝ) ^ (k + 1)) ^ (-ab)) <
          spaceTimeHolderNorm α T
            (Set.Icc (-((2 : ℝ) ^ (k + 1)) ^ ab) (((2 : ℝ) ^ (k + 1)) ^ ab))
            (fun z ↦ v (k + 1) ω z - v k ω z)}
      have hCb : 0 ≤ Cb := by dsimp [Cb]; linarith [hparams.1]
      have hab : 0 < ab := by dsimp [ab]; exact hparams.2
      have hqpos : 0 < q := by dsimp [q]; exact Real.rpow_pos_of_pos (by norm_num) _
      have hq0 : 0 ≤ q := le_of_lt hqpos
      have hq1 : q < 1 := by
        dsimp [q]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hab])
      have hrpos : 0 < r := by dsimp [r]; exact Real.rpow_pos_of_pos (by norm_num) _
      have hr0 : 0 ≤ r := le_of_lt hrpos
      have hr1 : r < 1 := by
        dsimp [r]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hab])
      have hqle : q ≤ r := by
        dsimp [q, r]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hab])
      have hqeq : q = r^2 := by
        dsimp [q, r]
        rw [← Real.rpow_natCast (2 ^ (-(ab / 2))) 2,
          ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hqpow (k : ℕ) : q^k = r^(2*k) := by rw [hqeq, pow_mul]
      have hthreshold : ((2 : ℝ) ^ n) ^ (-(ab / 2)) = r^n := by
        dsimp [r]
        exact dyadic_rpow_eq n (-(ab / 2))
      have hbound (k : ℕ) : P (badAt k) ≤ ENNReal.ofReal (Cb*q^(k+1)) := by
        simpa [badAt, q, dyadic_rpow_eq] using hprob α hα T hT k
      have htailMeasure (N : ℕ) :
          P (⋃ k : ℕ, badAt (N+k)) ≤ ENNReal.ofReal (D*q^N) := by
        calc
          P (⋃ k : ℕ, badAt (N+k)) ≤ ∑' k : ℕ, P (badAt (N+k)) := measure_iUnion_le _
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (Cb*q^(N+k+1)) := tsum_le_tsum (fun k => hbound (N+k))
          _ = ENNReal.ofReal (D*q^N) := by
            simpa [D] using ennreal_geometric_tail Cb q hCb hq0 hq1 N
      have hnull : P {ω | ¬ Tendsto (fun k => v k ω) atTop (𝓝 (w ω))} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        simpa only [Set.mem_ofPred_eq, not_not] using hlim
      let tailBad (N : ℕ) : Set Ω := ⋃ k : ℕ, badAt (N+k)
      let htarget (N : ℕ) : Set Ω :=
        {ω | ENNReal.ofReal (r^N) <
          spaceTimeHolderNorm α T (I N) (fun z ↦ w ω z - v N ω z)}
      have hD : 0 ≤ D := by
        dsimp [D]
        positivity
      have hprobSmall (N : ℕ) (hsmall : D*r^N ≤ 1) :
          P (htarget N) ≤ ENNReal.ofReal (max 1 D * r^N) := by
        have hsubset : htarget N ⊆ tailBad N ∪
            {ω | ¬ Tendsto (fun k => v k ω) atTop (𝓝 (w ω))} := by
          intro ω hω
          simp only [htarget, Set.mem_ofPred_eq] at hω
          by_cases hlimω : Tendsto (fun k => v k ω) atTop (𝓝 (w ω))
          · left
            by_contra htail
            have hnotbad (k : ℕ) : ω ∉ badAt (N+k) := by
              intro hk
              exact htail (Set.mem_iUnion.2 ⟨k, hk⟩)
            have hpoint : ∀ z, Tendsto (fun k => v k ω z) atTop (𝓝 (w ω z)) := by
              intro z
              exact (continuous_eval_const z).continuousAt.tendsto.comp hlimω
            have hadj (k : ℕ) (hk : N ≤ k) :
                spaceTimeHolderNorm α T (I N) (fun z => v (k+1) ω z - v k ω z) ≤
                  ENNReal.ofReal (Cb*q^(k+1)) := by
              have hkbad : ω ∉ badAt k := by
                have hle : N + (k-N) = k := Nat.add_sub_of_le hk
                simpa [hle] using hnotbad (k-N)
              have hnot : ¬ ENNReal.ofReal
                  (Cb * ((2 : ℝ) ^ (k + 1)) ^ (-ab)) <
                  spaceTimeHolderNorm α T
                    (Set.Icc (-((2 : ℝ) ^ (k + 1)) ^ ab) (((2 : ℝ) ^ (k + 1)) ^ ab))
                    (fun z => v (k+1) ω z-v k ω z) := by
                simpa [badAt] using hkbad
              have hnorm := le_of_not_gt hnot
              have hrad : ((2 : ℝ)^N)^(ab/2) ≤ ((2 : ℝ)^(k+1))^ab :=
                dyadic_radius_mono ab hab hk
              have hI : I N ⊆ Set.Icc (-((2 : ℝ)^(k+1))^ab) (((2 : ℝ)^(k+1))^ab) := by
                intro x hx
                change -((2 : ℝ)^N)^(ab/2) ≤ x ∧ x ≤ ((2 : ℝ)^N)^(ab/2) at hx
                change -((2 : ℝ)^(k+1))^ab ≤ x ∧ x ≤ ((2 : ℝ)^(k+1))^ab
                constructor
                · calc
                    -((2 : ℝ)^(k+1))^ab ≤ -((2 : ℝ)^N)^(ab/2) := neg_le_neg hrad
                    _ ≤ x := hx.1
                · exact le_trans hx.2 hrad
              have hmono := @spaceTimeHolderNorm_mono α α T T (I N)
                (Set.Icc (-((2 : ℝ)^(k+1))^ab) (((2 : ℝ)^(k+1))^ab))
                hα.1 le_rfl le_rfl hI (fun z => v (k+1) ω z-v k ω z)
              have hpow : ((2 : ℝ)^(k+1))^(-ab)=q^(k+1) := by
                dsimp [q]
                exact dyadic_rpow_eq (k+1) (-ab)
              calc
                _ ≤ spaceTimeHolderNorm α T
                    (Set.Icc (-((2 : ℝ)^(k+1))^ab) (((2 : ℝ)^(k+1))^ab))
                    (fun z => v (k+1) ω z-v k ω z) := hmono
                _ ≤ ENNReal.ofReal (Cb*q^(k+1)) := by simpa [hpow] using hnorm
            have htail := spaceTimeHolderNorm_limit_le_of_adjacent α T (I N)
              (fun k z => v k ω z) (fun z => w ω z) Cb q hCb hq0 hq1 N hpoint hadj
            have hqbound : D*q^N ≤ r^N := by
              rw [hqpow, show 2*N=N+N by omega, pow_add]
              have hmul := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hr0 N)
              simpa [D, mul_assoc, mul_left_comm, mul_comm] using hmul
            have hupper : spaceTimeHolderNorm α T (I N) (fun z => w ω z-v N ω z) ≤
                ENNReal.ofReal (r^N) :=
              htail.trans (ENNReal.ofReal_le_ofReal hqbound)
            exact (not_lt_of_ge hupper) hω
          · exact Or.inr hlimω
        calc
          P (htarget N) ≤ P (tailBad N ∪
              {ω | ¬ Tendsto (fun k => v k ω) atTop (𝓝 (w ω))}) := measure_mono hsubset
          _ ≤ P (tailBad N) +
                P {ω | ¬ Tendsto (fun k => v k ω) atTop (𝓝 (w ω))} := measure_union_le _ _
          _ = P (tailBad N) := by rw [hnull]; simp
          _ ≤ ENNReal.ofReal (D*q^N) := by
            simpa [tailBad] using htailMeasure N
          _ ≤ ENNReal.ofReal (max 1 D * r^N) := by
            apply ENNReal.ofReal_le_ofReal
            have hqpowle : q^N ≤ r^N := by
              rw [hqpow]
              exact pow_le_pow_of_le_one hr0 (le_of_lt hr1) (by omega)
            calc
              D*q^N ≤ D*r^N := mul_le_mul_of_nonneg_left hqpowle hD
              _ ≤ max 1 D * r^N :=
                mul_le_mul_of_nonneg_right (le_max_right 1 D) (pow_nonneg hr0 N)
      have hDr : D*r^n ≤ 1 ∨ 1 < D*r^n := by
        rcases lt_or_ge 1 (D*r^n) with hlarge | hsmall
        · exact Or.inr hlarge
        · exact Or.inl hsmall
      have hprobLarge : P (htarget n) ≤ ENNReal.ofReal (max 1 D * r^n) := by
        rcases hDr with hsmall | hlarge
        · exact hprobSmall n hsmall
        · have hC : 1 ≤ max 1 D * r^n := by
            calc
              1 ≤ D*r^n := le_of_lt hlarge
              _ ≤ max 1 D * r^n :=
                mul_le_mul_of_nonneg_right (le_max_right 1 D) (pow_nonneg hr0 n)
          have hmeasure : P (htarget n) ≤ 1 := by
            calc
              P (htarget n) ≤ P Set.univ := measure_mono (Set.subset_univ _)
              _ = 1 := measure_univ
          exact hmeasure.trans (by simpa using ENNReal.ofReal_le_ofReal hC)
      simp only [htarget] at hprobLarge
      rw [← hthreshold] at hprobLarge
      simpa [htarget, I, η', C', qOf, DOf, Cb, ab, D, q, r] using hprobLarge

/-- Coupling errors on expanding intervals imply convergence of the initial data. -/
theorem ae_tendsto_of_coupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (φL : ℕ → Ω → C(ℝ, ℂ)) (φ : Ω → C(ℝ, ℂ))
    (C η : ℝ) (hη : 0 < η)
    (hcoup : ∀ n : ℕ, P {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η)) <
        holderNorm 0 (Set.Icc (-((2 : ℝ) ^ n) ^ η) (((2 : ℝ) ^ n) ^ η))
          (fun x ↦ φ ω x - φL n ω x)} ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ (-η))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ φL n ω) atTop (𝓝 (φ ω)) := by
  let q : ℝ := (2 : ℝ) ^ (-η)
  let Cplus : ℝ := max C 0
  let bad (n : ℕ) : Set Ω := {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η)) <
      holderNorm 0 (Set.Icc (-((2 : ℝ) ^ n) ^ η) (((2 : ℝ) ^ n) ^ η))
        (fun x ↦ φ ω x - φL n ω x)}
  have hqpos : 0 < q := by
    dsimp [q]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hq0 : 0 ≤ q := le_of_lt hqpos
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hCplus : 0 ≤ Cplus := by dsimp [Cplus]; positivity
  have hpow (n : ℕ) : ((2 : ℝ) ^ n) ^ (-η) = q ^ n := by
    dsimp [q]
    exact dyadic_rpow_eq n (-η)
  have hsumReal : Summable (fun n : ℕ => Cplus * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left Cplus
  have hsumBound : (∑' (n : ℕ), ENNReal.ofReal (Cplus * q ^ n)) ≠ ⊤ := by
    exact (hsumReal.tsum_ofReal_lt_top).ne
  have hbound (n : ℕ) : P (bad n) ≤ ENNReal.ofReal (Cplus * q ^ n) := by
    calc
      P (bad n) ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ (-η)) := by
        simpa [bad] using hcoup n
      _ ≤ ENNReal.ofReal (Cplus * q ^ n) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hpow]
        exact mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hq0 n)
  have hsum : ∑' (n : ℕ), P (bad n) ≠ ⊤ :=
    ne_top_of_le_ne_top hsumBound (tsum_le_tsum hbound)
  have hfinite : ∀ᵐ ω ∂P, {n : ℕ | ω ∈ bad n}.Finite :=
    ae_finite_setOfPred_mem hsum
  have heventually : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ bad n := by
    filter_upwards [hfinite] with ω hω
    obtain ⟨N, hN⟩ := hω.bddAbove
    have hnot : ∀ᶠ n : ℕ in atTop, ω ∉ bad n := by
      rw [eventually_atTop]
      refine ⟨N + 1, ?_⟩
      intro n hn hmem
      have hle := hN hmem
      omega
    exact hnot
  have hradius : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp <| tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hsmall : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n) ^ (-η)) atTop (𝓝 0) := by
    convert hradius.inv_tendsto_atTop using 1
    ext n
    rw [Real.rpow_neg (by positivity)]
    rfl
  filter_upwards [heventually] with ω hω
  apply (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn).2
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  let R : ℝ := max |a| |b| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hxR : ∀ x ∈ K, x ∈ Set.Icc (-R) R := by
    intro x hx
    have hax : a ≤ x := ha hx
    have hxb : x ≤ b := hb hx
    have hxabs : |x| ≤ R := by
      rw [abs_le]
      constructor
      · dsimp [R]
        linarith [neg_abs_le a, le_max_left |a| |b|]
      · dsimp [R]
        linarith [le_abs_self b, le_max_right |a| |b|]
    exact abs_le.mp hxabs
  filter_upwards [hradius.eventually_ge_atTop R, hsmall.eventually (Iio_mem_nhds hε), hω]
    with n hnr hne hn
  intro x hx
  have hxwin : x ∈ Set.Icc (-((2 : ℝ) ^ n) ^ η) (((2 : ℝ) ^ n) ^ η) := by
    rcases hxR x hx with ⟨hxlo, hxhi⟩
    constructor <;> linarith
  have hnot : ¬ ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η)) <
      holderNorm 0 (Set.Icc (-((2 : ℝ) ^ n) ^ η) (((2 : ℝ) ^ n) ^ η))
        (fun x ↦ φ ω x - φL n ω x) := by
    simpa [bad] using hn
  have hnorm : holderNorm 0 (Set.Icc (-((2 : ℝ) ^ n) ^ η) (((2 : ℝ) ^ n) ^ η))
      (fun x ↦ φ ω x - φL n ω x) ≤ ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η)) :=
    le_of_not_gt hnot
  have hpoint : ‖φ ω x - φL n ω x‖ₑ ≤ ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η)) := by
    have hhead : ‖φ ω x - φL n ω x‖ₑ ≤
        holderNorm 0 (Set.Icc (-((2 : ℝ) ^ n) ^ η) (((2 : ℝ) ^ n) ^ η))
          (fun x ↦ φ ω x - φL n ω x) := by
      rw [holderNorm]
      simp only [ite_true, add_zero]
      exact le_iSup_of_le x (le_iSup_of_le hxwin le_rfl)
    exact hhead.trans hnorm
  have hreal : ‖φ ω x - φL n ω x‖ ≤ ((2 : ℝ) ^ n) ^ (-η) := by
    apply (ENNReal.ofReal_le_ofReal_iff
      (le_of_lt (Real.rpow_pos_of_pos (by positivity) _))).1
    simpa only [ofReal_norm] using hpoint
  exact lt_of_le_of_lt (by simpa only [dist_eq_norm] using hreal) hne

/-- A.s. convergence of random continuous functions whose laws converge weakly identifies the
limit law on `C(ℝ, ℂ)`. -/
theorem map_eq_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : ProbabilityMeasure C(ℝ, ℂ))
    (ν : ℕ → ProbabilityMeasure C(ℝ, ℂ))
    (hν : Tendsto ν atTop (𝓝 μ)) (X : ℕ → Ω → C(ℝ, ℂ)) (Y : Ω → C(ℝ, ℂ))
    (hX : ∀ n, AEMeasurable (X n) P) (hY : AEMeasurable Y P)
    (hlaw : ∀ n, P.map (X n) = (ν n : Measure C(ℝ, ℂ)))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) :
    P.map Y = (μ : Measure C(ℝ, ℂ)) := by
  let mP : ProbabilityMeasure Ω := P.toProbabilityMeasure
  let mapX : ℕ → ProbabilityMeasure C(ℝ, ℂ) := fun n => mP.map (X n)
  let mapY : ProbabilityMeasure C(ℝ, ℂ) := mP.map Y
  have hmapX (n : ℕ) : mapX n = ν n := by
    apply Subtype.ext
    exact hlaw n
  have hmap : Tendsto mapX atTop (𝓝 mapY) := by
    apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).2
    intro f
    have hdct : Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop
        (𝓝 (∫ ω, f (Y ω) ∂P)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      · intro n
        exact (f.continuous.aestronglyMeasurable.comp_aemeasurable (hX n))
      · exact integrable_const _
      · intro n
        filter_upwards with ω
        exact f.norm_coe_le_norm _
      · filter_upwards [hlim] with ω hω
        exact f.continuous.continuousAt.tendsto.comp hω
    have hmap_int (n : ℕ) :
        (∫ x, f x ∂(mapX n : Measure C(ℝ, ℂ))) = ∫ ω, f (X n ω) ∂P := by
      exact integral_map (hX n) (by fun_prop)
    have hmap_intY :
        (∫ x, f x ∂(mapY : Measure C(ℝ, ℂ))) = ∫ ω, f (Y ω) ∂P := by
      exact integral_map hY (by fun_prop)
    simpa only [hmap_int, hmap_intY] using hdct
  have hmapX_eq : mapX = ν := funext hmapX
  have hmapν : Tendsto mapX atTop (𝓝 μ) := by
    rw [hmapX_eq]
    exact hν
  have heq : mapY = μ := tendsto_nhds_unique hmap hmapν
  have hmeasure : (mapY : Measure C(ℝ, ℂ)) = P.map Y := rfl
  rw [← hmeasure, heq]

end InfiniteVolume

end
