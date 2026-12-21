module

public import InfiniteVolume.Difference.Probability
public import InfiniteVolume.Dynamics.Deterministic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjacent-volume tail estimate

The coupling probability estimate and the deterministic good-event estimate give the
adjacent-volume tail bound on the coupling probability space.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace InfiniteVolume

universe u

private lemma adjacent_holderNorm_neg (α : ℝ) (I : Set ℝ) (f : ℝ → ℂ) :
    holderNorm α I (fun x ↦ -f x) = holderNorm α I f := by
  simp only [holderNorm, neg_sub_neg, enorm_neg, enorm_sub_rev]

private lemma adjacent_radius_eq (L η θ : ℝ) (hL : 0 ≤ L) :
    (L ^ (η / 4)) ^ θ = L ^ ((η / 4) * θ) := by
  rw [← Real.rpow_mul hL]

private lemma adjacent_radius_tail_eq (L η θ : ℝ) (hL : 0 ≤ L) :
    ((L ^ (η / 4)) ^ θ) ^ (-100 : ℝ) = L ^ (-(100 * ((η / 4) * θ))) := by
  rw [← Real.rpow_mul hL (η / 4) θ]
  rw [← Real.rpow_mul hL ((η / 4) * θ) (-100)]
  congr 1
  ring

private lemma adjacent_half_scale (x a : ℝ) (hx : 0 ≤ x) :
    x ^ (-a) = 2 ^ a * (2 * x) ^ (-a) := by
  have hpow : (2 : ℝ) ^ (-a) * (2 : ℝ) ^ a = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  calc
    x ^ (-a) = ((2 : ℝ) ^ (-a) * (2 : ℝ) ^ a) * x ^ (-a) := by rw [hpow]; ring
    _ = ((2 : ℝ) ^ (-a) * x ^ (-a)) * (2 : ℝ) ^ a := by ring
    _ = (2 * x) ^ (-a) * 2 ^ a := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx]
    _ = (2 : ℝ) ^ a * (2 * x) ^ (-a) := by ring

private lemma adjacent_measure_union_five {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (A B C D E : Set Ω) :
    P (A ∪ (B ∪ (C ∪ (D ∪ E)))) ≤ P A + P B + P C + P D + P E := by
  calc
    P (A ∪ (B ∪ (C ∪ (D ∪ E)))) ≤ P A + P (B ∪ (C ∪ (D ∪ E))) :=
      measure_union_le (μ := P) A (B ∪ (C ∪ (D ∪ E)))
    _ ≤ P A + (P B + P (C ∪ (D ∪ E))) :=
      add_le_add le_rfl (measure_union_le (μ := P) B (C ∪ (D ∪ E)))
    _ ≤ P A + (P B + (P C + P (D ∪ E))) := by
      exact add_le_add le_rfl (add_le_add le_rfl
        (measure_union_le (μ := P) C (D ∪ E)))
    _ ≤ P A + (P B + (P C + (P D + P E))) := by
      exact add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
        (measure_union_le (μ := P) D E)))
    _ = P A + P B + P C + P D + P E := by ac_rfl

/-- The estimate for adjacent volumes in the proof of Theorem 1.1 (lines 1696–1809),
`M = 2^{n+1}`. -/
theorem adjacent_volume_tail (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (C η : ℝ) (hC : 1 ≤ C)
    (hη : 0 < η) (α : ℝ) (hα0 : 0 ≤ α) (hα : α < 1 / 2) (T : ℝ) (hT : 1 ≤ T) :
    ∃ C₀ a : ℝ, 1 ≤ C₀ ∧ 0 < a ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (φL : ℕ → Ω → C(ℝ, ℂ)) (φ : Ω → C(ℝ, ℂ))
        (Φ : ℕ → C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)),
        (∀ n, Measurable (φL n)) → (∀ n, P.map (φL n) = gibbs p (2 ^ n)) →
        (∀ n, IsGibbsFlow p (2 ^ n) (Φ n)) →
        (∀ n : ℕ, P {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η)) <
            holderNorm 0 (Set.Icc (-((2 : ℝ) ^ n) ^ η) (((2 : ℝ) ^ n) ^ η))
              (fun x ↦ φ ω x - φL n ω x)} ≤
          ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ (-η))) →
        ∀ n : ℕ, P {ω | ENNReal.ofReal (C₀ * ((2 : ℝ) ^ (n + 1)) ^ (-a)) <
            spaceTimeHolderNorm α T (Set.Icc (-((2 : ℝ) ^ (n + 1)) ^ a)
              (((2 : ℝ) ^ (n + 1)) ^ a))
              (fun z ↦ Φ (n + 1) (φL (n + 1) ω) z - Φ n (φL n ω) z)} ≤
          ENNReal.ofReal (C₀ * ((2 : ℝ) ^ (n + 1)) ^ (-a)) := by
  let δ : ℝ := min (1 / 20) ((1 / 2 - α) / 4)
  have hδ0 : 0 < δ := by
    dsimp [δ]
    apply lt_min
    · norm_num
    · positivity
  have hδsmall : δ ≤ 1 / 20 := by
    exact min_le_left _ _
  have hδalpha : δ ≤ (1 / 2 - α) / 4 := by
    exact min_le_right _ _
  have hδlt : δ < 1 / 4 := by
    have : (1 / 20 : ℝ) < 1 / 4 := by norm_num
    exact lt_of_le_of_lt hδsmall this
  obtain ⟨A₀₀, hA₀₀, hprobAll⟩ :=
    prob_not_goodEvent_le p hp3 hp5 δ hδ0 hδlt
  obtain ⟨A₁, hA₁, hprob⟩ := hprobAll A₀₀ le_rfl
  have hA₀₀' : 1 ≤ A₀₀ := hA₀₀
  obtain ⟨J, hJ, aDet, Ldet, haDet, hLdet, hDet⟩ :=
    spaceTimeHolderNorm_sub_le_of_goodEvent p hp3 hp5 α hα0 hα T hT η hη δ hδ0
      (by rfl) A₀₀ hA₀₀'
  let θ : ℝ := (2 : ℝ) ^ (-(J : ℝ))
  let c : ℝ := (η / 4) * θ
  let β : ℝ := 100 * c
  let a : ℝ := min aDet (min η β)
  have hθ : 0 < θ := by
    dsimp [θ]
    positivity
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hβ : 0 < β := by
    dsimp [β]
    positivity
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min haDet (lt_min hη hβ)
  have haDet' : a ≤ aDet := by
    dsimp [a]
    exact min_le_left _ _
  have haη : a ≤ η := by
    dsimp [a]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have haβ : a ≤ β := by
    dsimp [a]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hpow2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  let B : ℝ := max (max Ldet 20) ((10 : ℝ) ^ c⁻¹)
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  have hBdet : Ldet ≤ B := by
    dsimp [B]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hB20 : 20 ≤ B := by
    dsimp [B]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hBpow : (10 : ℝ) ^ c⁻¹ ≤ B := by
    dsimp [B]
    exact le_max_right _ _
  obtain ⟨n₀, hn₀⟩ :=
    Filter.eventually_atTop.1 (hpow2.eventually_ge_atTop (B / 2))
  let K : ℝ := (2 : ℝ) ^ n₀
  let coeff : ℝ := A₁ + C * 2 ^ a + C
  let C₀ : ℝ := K ^ a + coeff
  have hKone : 1 ≤ K := by
    dsimp [K]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hcoeff : 0 ≤ coeff := by
    dsimp [coeff]
    positivity
  have hC₀ : 1 ≤ C₀ := by
    have hKa : 1 ≤ K ^ a := Real.one_le_rpow hKone ha.le
    dsimp [C₀]
    linarith [hcoeff]
  have hC₀coeff : coeff ≤ C₀ := by
    have hKa : 0 ≤ K ^ a := Real.rpow_nonneg (by positivity) _
    dsimp [C₀]
    linarith
  have hC₀small : K ^ a ≤ C₀ := by
    have hcoeff' : 0 ≤ coeff := hcoeff
    dsimp [C₀]
    linarith
  refine ⟨C₀, a, hC₀, ha, ?_⟩
  intro Ω _ P _ φL φ Φ hmeas hmap hflow hcoupling n
  let x : ℝ := (2 : ℝ) ^ n
  let L : ℝ := (2 : ℝ) ^ (n + 1)
  let R : ℝ := (L ^ (η / 4)) ^ θ
  let I : Set ℝ := Set.Icc (-x ^ η) (x ^ η)
  let Eout : Set Ω := {ω | ENNReal.ofReal (C₀ * L ^ (-a)) <
    spaceTimeHolderNorm α T (Set.Icc (-L ^ a) (L ^ a))
      (fun z ↦ Φ (n + 1) (φL (n + 1) ω) z - Φ n (φL n ω) z)}
  let Ec₀ : Set Ω := {ω | ENNReal.ofReal (x ^ (-η)) <
    holderNorm 0 (Set.Icc (-x ^ η) (x ^ η))
      (fun y ↦ φ ω y - φL n ω y)}
  let Ec₁ : Set Ω := {ω | ENNReal.ofReal (L ^ (-η)) <
    holderNorm 0 (Set.Icc (-L ^ η) (L ^ η))
      (fun y ↦ φ ω y - φL (n + 1) ω y)}
  let Eg : Set Ω := {ω | ¬ goodEvent p δ A₀₀ T R
    (Φ (n + 1) (φL (n + 1) ω)) (Φ n (φL n ω))}
  let Es₀ : Set Ω := {ω | ¬ IsPeriodicNLSSolution p L (φL (n + 1) ω)
    (Φ (n + 1) (φL (n + 1) ω))}
  let Es₁ : Set Ω := {ω | ¬ IsPeriodicNLSSolution p (L / 2) (φL n ω)
    (Φ n (φL n ω))}
  change P Eout ≤ ENNReal.ofReal (C₀ * L ^ (-a))
  have hxone : 1 ≤ x := by
    dsimp [x]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hLscale : L = 2 * x := by
    dsimp [L, x]
    rw [pow_succ]
    ring
  have hhalf : L / 2 = x := by
    rw [hLscale]
    ring
  have hLpos : 0 < L := by
    rw [hLscale]
    positivity
  have hRpos : 0 < R := by
    dsimp [R]
    positivity
  have hLge (hn : n₀ ≤ n) : B ≤ L := by
    have hpow := hn₀ n hn
    have hxB : B / 2 ≤ x := by
      dsimp [x]
      exact hpow
    calc
      B = 2 * (B / 2) := by ring
      _ ≤ 2 * x := mul_le_mul_of_nonneg_left hxB (by norm_num)
      _ = L := hLscale.symm
  have hRge (hn : n₀ ≤ n) : 10 ≤ R := by
    have hLbound := hLge hn
    have hthreshold : (10 : ℝ) ^ c⁻¹ ≤ L := le_trans hBpow hLbound
    have hthresholdEq : ((10 : ℝ) ^ c⁻¹) ^ c = 10 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10) c⁻¹ c]
      rw [inv_mul_cancel₀ (ne_of_gt hc)]
      simp
    calc
      10 = (10 ^ c⁻¹) ^ c := hthresholdEq.symm
      _ ≤ L ^ c := Real.rpow_le_rpow (by positivity) hthreshold hc.le
      _ = R := by
        dsimp [R, c]
        exact (adjacent_radius_eq L η θ (le_of_lt hLpos)).symm
  have hLdet (hn : n₀ ≤ n) : Ldet ≤ L := le_trans hBdet (hLge hn)
  have hL20 (hn : n₀ ≤ n) : 20 ≤ L := le_trans hB20 (hLge hn)
  have hsolAE (k : ℕ) : ∀ᵐ ω ∂P,
      IsPeriodicNLSSolution p ((2 : ℝ) ^ k) (φL k ω) (Φ k (φL k ω)) := by
    exact MeasureTheory.ae_of_ae_map (μ := P) (f := φL k)
      (p := fun ψ ↦ IsPeriodicNLSSolution p ((2 : ℝ) ^ k) ψ (Φ k ψ))
      (hmeas k).aemeasurable (by rw [hmap k]; exact (hflow k).2.1)
  by_cases hn : n₀ ≤ n
  · have hLlarge : 20 ≤ L := hL20 hn
    have hRlarge : 10 ≤ R := hRge hn
    have hprobGood : P Eg ≤ ENNReal.ofReal (A₁ * (T * R) ^ (-100 : ℝ)) := by
      dsimp [Eg]
      exact hprob Ω P L hLlarge (φL (n + 1)) (φL n) (Φ (n + 1)) (Φ n)
        (hmeas (n + 1)) (hmeas n) (by simpa [L] using hmap (n + 1))
        (by simpa [L, pow_succ] using hmap n)
        (by simpa [L] using hflow (n + 1))
        (by simpa [L, pow_succ] using hflow n) T hT R hRlarge
    have hprobC₀ : P Ec₀ ≤ ENNReal.ofReal (C * x ^ (-η)) := by
      dsimp [Ec₀, x]
      exact hcoupling n
    have hprobC₁ : P Ec₁ ≤ ENNReal.ofReal (C * L ^ (-η)) := by
      dsimp [Ec₁, L]
      exact hcoupling (n + 1)
    have hsolL : ∀ᵐ ω ∂P, IsPeriodicNLSSolution p L (φL (n + 1) ω)
        (Φ (n + 1) (φL (n + 1) ω)) := by
      simpa [L] using hsolAE (n + 1)
    have hsolhalf : ∀ᵐ ω ∂P, IsPeriodicNLSSolution p (L / 2) (φL n ω)
        (Φ n (φL n ω)) := by
      simpa [hhalf] using hsolAE n
    have hmeasureS₀ : P Es₀ = 0 := ae_iff.mp (by simpa [L, Es₀] using hsolAE (n + 1))
    have hmeasureS₁ : P Es₁ = 0 := ae_iff.mp (by simpa [hhalf, Es₁] using hsolAE n)
    have hsubset : Eout ⊆ Ec₀ ∪ (Ec₁ ∪ (Eg ∪ (Es₀ ∪ Es₁))) := by
      intro ω hω
      by_contra hnot
      have hnot₀ : ω ∉ Ec₀ := by
        intro hmem
        exact hnot (Or.inl hmem)
      have hnot₁ : ω ∉ Ec₁ := by
        intro hmem
        exact hnot (Or.inr (Or.inl hmem))
      have hnotg : ω ∉ Eg := by
        intro hmem
        exact hnot (Or.inr (Or.inr (Or.inl hmem)))
      have hnotS₀ : ω ∉ Es₀ := by
        intro hmem
        exact hnot (Or.inr (Or.inr (Or.inr (Or.inl hmem))))
      have hnotS₁ : ω ∉ Es₁ := by
        intro hmem
        exact hnot (Or.inr (Or.inr (Or.inr (Or.inr hmem))))
      have hbound₀ : holderNorm 0 I (fun y ↦ φ ω y - φL n ω y) ≤
          ENNReal.ofReal (x ^ (-η)) :=
        not_lt.mp (by simpa [Ec₀, I] using hnot₀)
      have hbound₁large : holderNorm 0 (Set.Icc (-L ^ η) (L ^ η))
          (fun y ↦ φ ω y - φL (n + 1) ω y) ≤ ENNReal.ofReal (L ^ (-η)) :=
        not_lt.mp (by simpa [Ec₁] using hnot₁)
      have hxy : x ^ η ≤ L ^ η := by
        rw [hLscale]
        exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      have hI : I ⊆ Set.Icc (-L ^ η) (L ^ η) := by
        intro y hy
        constructor
        · linarith [hy.1]
        · exact le_trans hy.2 hxy
      have hbound₁ : holderNorm 0 I (fun y ↦ φ ω y - φL (n + 1) ω y) ≤
          ENNReal.ofReal (L ^ (-η)) :=
        (holderNorm_mono_set 0 hI _).trans hbound₁large
      have hneg : holderNorm 0 I (fun y ↦ -(φ ω y - φL (n + 1) ω y)) =
          holderNorm 0 I (fun y ↦ φ ω y - φL (n + 1) ω y) :=
        adjacent_holderNorm_neg 0 I _
      have hsum : holderNorm 0 I (fun y ↦ φL (n + 1) ω y - φL n ω y) ≤
          ENNReal.ofReal (2 * x ^ (-η)) := by
        have hid : (fun y ↦ φL (n + 1) ω y - φL n ω y) =
            (fun y ↦ φ ω y - φL n ω y) +
              (fun y ↦ -(φ ω y - φL (n + 1) ω y)) := by
          funext y
          dsimp
          ring
        calc
          holderNorm 0 I (fun y ↦ φL (n + 1) ω y - φL n ω y) =
              holderNorm 0 I ((fun y ↦ φ ω y - φL n ω y) +
                (fun y ↦ -(φ ω y - φL (n + 1) ω y))) := by rw [hid]
          _ ≤ holderNorm 0 I (fun y ↦ φ ω y - φL n ω y) +
              holderNorm 0 I (fun y ↦ -(φ ω y - φL (n + 1) ω y)) :=
            holderNorm_add_le 0 I _ _
          _ = holderNorm 0 I (fun y ↦ φ ω y - φL n ω y) +
              holderNorm 0 I (fun y ↦ φ ω y - φL (n + 1) ω y) := by rw [hneg]
          _ ≤ ENNReal.ofReal (x ^ (-η)) + ENNReal.ofReal (L ^ (-η)) :=
            add_le_add hbound₀ hbound₁
          _ ≤ ENNReal.ofReal (x ^ (-η)) + ENNReal.ofReal (x ^ (-η)) := by
            have hLpow : L ^ (-η) ≤ x ^ (-η) := by
              rw [hLscale]
              exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith)
                (by linarith)
            exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hLpow)
          _ = ENNReal.ofReal (2 * x ^ (-η)) := by
            rw [← ENNReal.ofReal_add (Real.rpow_nonneg (by positivity) _)
              (Real.rpow_nonneg (by positivity) _)]
            congr 1
            ring
      have hgood : goodEvent p δ A₀₀ T R
          (Φ (n + 1) (φL (n + 1) ω)) (Φ n (φL n ω)) := by
        simpa [Eg] using hnotg
      have hsol₀ : IsPeriodicNLSSolution p L (φL (n + 1) ω)
          (Φ (n + 1) (φL (n + 1) ω)) := by
        simpa [Es₀] using hnotS₀
      have hsol₁ : IsPeriodicNLSSolution p (L / 2) (φL n ω) (Φ n (φL n ω)) := by
        simpa [Es₁] using hnotS₁
      have hinitial : holderNorm 0 (Set.Icc (-((L / 2) ^ η)) ((L / 2) ^ η))
          (fun y ↦ φL (n + 1) ω y - φL n ω y) ≤
            ENNReal.ofReal (2 * (L / 2) ^ (-η)) := by
        simpa [hhalf] using hsum
      have hdet := hDet L (hLdet hn) (Φ (n + 1) (φL (n + 1) ω))
        (Φ n (φL n ω)) (φL (n + 1) ω) (φL n ω) hsol₀ hsol₁ hgood hinitial
      have hLone : 1 ≤ L := by linarith [hL20 hn]
      have hradius : L ^ a ≤ L ^ aDet :=
        Real.rpow_le_rpow_of_exponent_le hLone haDet'
      have hspaceMono : spaceTimeHolderNorm α T (Set.Icc (-L ^ a) (L ^ a))
          (fun z ↦ Φ (n + 1) (φL (n + 1) ω) z - Φ n (φL n ω) z) ≤
            spaceTimeHolderNorm α T (Set.Icc (-L ^ aDet) (L ^ aDet))
              (fun z ↦ Φ (n + 1) (φL (n + 1) ω) z - Φ n (φL n ω) z) := by
        apply spaceTimeHolderNorm_mono hα0 le_rfl le_rfl
        exact Set.Icc_subset_Icc (neg_le_neg hradius) hradius
      have hpowdet : L ^ (-aDet) ≤ L ^ (-a) :=
        Real.rpow_le_rpow_of_exponent_le hLone (by linarith [haDet'])
      have hdetBound : ENNReal.ofReal (L ^ (-aDet)) ≤ ENNReal.ofReal (C₀ * L ^ (-a)) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          L ^ (-aDet) ≤ L ^ (-a) := hpowdet
          _ = 1 * L ^ (-a) := by ring
          _ ≤ C₀ * L ^ (-a) :=
            mul_le_mul_of_nonneg_right hC₀ (Real.rpow_nonneg (by positivity) _)
      have hfinal := hspaceMono.trans (hdet.trans hdetBound)
      exact (not_lt_of_ge hfinal) (by simpa [Eout] using hω)
    have hlargeProb : P Eout ≤
        ENNReal.ofReal (C₀ * L ^ (-a)) := by
      calc
        P Eout ≤ P (Ec₀ ∪ (Ec₁ ∪ (Eg ∪ (Es₀ ∪ Es₁)))) := measure_mono hsubset
        _ ≤ P Ec₀ + P Ec₁ + P Eg + P Es₀ + P Es₁ :=
          adjacent_measure_union_five P Ec₀ Ec₁ Eg Es₀ Es₁
        _ ≤ ENNReal.ofReal (C * x ^ (-η)) + ENNReal.ofReal (C * L ^ (-η)) +
            ENNReal.ofReal (A₁ * (T * R) ^ (-100 : ℝ)) + 0 + 0 := by
          exact add_le_add (add_le_add (add_le_add (add_le_add hprobC₀ hprobC₁)
            hprobGood) (by simp [hmeasureS₀])) (by simp [hmeasureS₁])
        _ ≤ ENNReal.ofReal (C₀ * L ^ (-a)) := by
          have hpowx : x ^ (-η) ≤ x ^ (-a) :=
            Real.rpow_le_rpow_of_exponent_le hxone (by linarith [haη])
          have hscale : x ^ (-a) = 2 ^ a * L ^ (-a) := by
            rw [hLscale]
            exact adjacent_half_scale x a (by positivity)
          have hpowL : L ^ (-η) ≤ L ^ (-a) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hL20 hn])
              (by linarith [haη])
          have hpowR : (T * R) ^ (-100 : ℝ) ≤ L ^ (-a) := by
            have hTR : R ≤ T * R := by
              calc
                R = 1 * R := by ring
                _ ≤ T * R := mul_le_mul_of_nonneg_right hT hRpos.le
            have hRtoL : R ^ (-100 : ℝ) = L ^ (-β) := by
              dsimp [R, β, c]
              exact adjacent_radius_tail_eq L η θ (le_of_lt hLpos)
            calc
              (T * R) ^ (-100 : ℝ) ≤ R ^ (-100 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos hRpos hTR (by norm_num)
              _ = L ^ (-β) := hRtoL
              _ ≤ L ^ (-a) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [hL20 hn])
                  (by linarith [haβ])
          have hsumReal : C * x ^ (-η) + C * L ^ (-η) +
              A₁ * (T * R) ^ (-100 : ℝ) ≤ C₀ * L ^ (-a) := by
            calc
              C * x ^ (-η) + C * L ^ (-η) + A₁ * (T * R) ^ (-100 : ℝ) ≤
                  C * 2 ^ a * L ^ (-a) + C * L ^ (-a) + A₁ * L ^ (-a) := by
                apply add_le_add
                · apply add_le_add
                  · calc
                      C * x ^ (-η) ≤ C * x ^ (-a) :=
                        mul_le_mul_of_nonneg_left hpowx (by linarith [hC])
                      _ = C * 2 ^ a * L ^ (-a) := by rw [hscale]; ring
                  · exact mul_le_mul_of_nonneg_left hpowL (by linarith [hC])
                · exact mul_le_mul_of_nonneg_left hpowR (by linarith [hA₁])
              _ = (A₁ + C * 2 ^ a + C) * L ^ (-a) := by ring
              _ ≤ C₀ * L ^ (-a) :=
                mul_le_mul_of_nonneg_right hC₀coeff (Real.rpow_nonneg (by positivity) _)
          have hnonneg₀ : 0 ≤ C * x ^ (-η) := by positivity
          have hnonneg₁ : 0 ≤ C * L ^ (-η) := by positivity
          have hnonneg₂ : 0 ≤ A₁ * (T * R) ^ (-100 : ℝ) := by positivity
          have hreal :
              ENNReal.ofReal (C * x ^ (-η)) + ENNReal.ofReal (C * L ^ (-η)) +
                  ENNReal.ofReal (A₁ * (T * R) ^ (-100 : ℝ)) =
                ENNReal.ofReal (C * x ^ (-η) + C * L ^ (-η) +
                  A₁ * (T * R) ^ (-100 : ℝ)) := by
            rw [← ENNReal.ofReal_add hnonneg₀ hnonneg₁,
              ← ENNReal.ofReal_add (add_nonneg hnonneg₀ hnonneg₁) hnonneg₂]
          rw [show ENNReal.ofReal (C * x ^ (-η)) + ENNReal.ofReal (C * L ^ (-η)) +
              ENNReal.ofReal (A₁ * (T * R) ^ (-100 : ℝ)) + 0 + 0 =
              ENNReal.ofReal (C * x ^ (-η)) + ENNReal.ofReal (C * L ^ (-η)) +
              ENNReal.ofReal (A₁ * (T * R) ^ (-100 : ℝ)) by simp]
          rw [hreal]
          exact ENNReal.ofReal_le_ofReal hsumReal
    exact hlargeProb
  · have hnlt : n < n₀ := Nat.lt_of_not_ge hn
    have hLleK : L ≤ K := by
      have hnat : n + 1 ≤ n₀ := Nat.succ_le_of_lt hnlt
      dsimp [L, K]
      exact_mod_cast (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hnat)
    have hLone : 1 ≤ L := by
      dsimp [L]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hpow : 1 ≤ K ^ a * L ^ (-a) := by
      have hle : L ^ a ≤ K ^ a := Real.rpow_le_rpow (by linarith) hLleK ha.le
      have hcancel : L ^ (-a) * L ^ a = 1 := by
        rw [← Real.rpow_add (by linarith : 0 < L)]
        simp
      calc
        1 = L ^ (-a) * L ^ a := hcancel.symm
        _ ≤ L ^ (-a) * K ^ a :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by linarith) _)
        _ = K ^ a * L ^ (-a) := by ring
    have htargetOne : 1 ≤ C₀ * L ^ (-a) := by
      calc
        1 ≤ K ^ a * L ^ (-a) := hpow
        _ ≤ C₀ * L ^ (-a) :=
          mul_le_mul_of_nonneg_right hC₀small (Real.rpow_nonneg (by linarith) _)
    calc
      P Eout ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (C₀ * L ^ (-a)) := by
        calc
          1 = ENNReal.ofReal 1 := by simp
          _ ≤ ENNReal.ofReal (C₀ * L ^ (-a)) := ENNReal.ofReal_le_ofReal htargetOne

end InfiniteVolume

end
