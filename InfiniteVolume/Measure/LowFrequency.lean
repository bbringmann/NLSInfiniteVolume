module

public import InfiniteVolume.Measure.Moments
public import InfiniteVolume.Measure.Crude
public import InfiniteVolume.LittlewoodPaley.Norms
public import InfiniteVolume.LittlewoodPaley.Bernstein
public import InfiniteVolume.Frozen.Prelim.MaximumTail
public import InfiniteVolume.Frozen.Gibbs.Characterization
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gibbs tails for local norms

The local-window maximum estimate from `measure:lem-moments-maximum`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private noncomputable def localWindowPower (p : ℝ) (j : ℤ) (φ : C(ℝ, ℂ)) : ℝ :=
  (∫ x in ((j : ℝ) - 1)..((j : ℝ) + 1), ‖φ x‖ ^ (p + 1)) ^ (1 / (p + 1))

/-- The local `L^(p+1)` norm on `[-2R,2R]` has an exponential tail, uniformly in `L ≥ 10`.
This is the grid-cover and maximum-tail part of `measure:lem-moments-maximum`. -/
theorem gibbs_localLpNorm_tail (p : ℝ) (hp : 1 < p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℝ, 10 ≤ L → ∀ R : ℝ, 10 ≤ R → ∀ t : ℝ, 0 < t →
      gibbs p L {φ | ENNReal.ofReal (C * (Real.log R + t) ^ (1 / (p + 1))) ≤
          localLpNorm (ENNReal.ofReal (p + 1)) (Set.Icc (-2 * R) (2 * R)) φ} ≤
        ENNReal.ofReal (C * Real.exp (-c * t)) := by
  obtain ⟨β, Cw, hβ, hCw, hwindow⟩ := gibbs_window_tail p hp
  let q : ℝ := p + 1
  let C₀ : ℝ := 4 * β ^ (-1 / q) * 2 ^ (1 / q)
  let C : ℝ := max C₀ Cw
  have hq : 1 < q := by dsimp [q]; linarith
  have hqpos : 0 < q := by linarith
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hCpos : 0 < C := by dsimp [C]; exact lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hCwC : Cw ≤ C := by dsimp [C]; exact le_max_right _ _
  refine ⟨C, 1, hCpos, by norm_num, ?_⟩
  intro L hL R hR t ht
  have hLpos : 0 < L := by linarith
  rcases gibbs_characterization p L hp hLpos with ⟨hprob, _⟩
  let : IsProbabilityMeasure (gibbs p L) := hprob
  let J : Finset ℤ := Finset.Icc ⌈-2 * R⌉ ⌊2 * R⌋
  have hRpos : 0 < R := by linarith
  have hneg : (-2 * R : ℝ) ≤ 0 := by nlinarith
  have hpos : (0 : ℝ) ≤ 2 * R := by nlinarith
  have hzero : (0 : ℤ) ∈ J := by
    dsimp [J]
    simp only [Finset.mem_Icc]
    constructor
    · exact Int.ceil_le.mpr (by simpa using hneg)
    · exact Int.le_floor.2 (by simpa using hpos)
  let : Nonempty {j : ℤ // j ∈ J} := ⟨⟨0, hzero⟩⟩
  let X : {j : ℤ // j ∈ J} → C(ℝ, ℂ) → ℝ := fun j φ => localWindowPower p j φ
  have hXnonneg (j : {j : ℤ // j ∈ J}) (φ : C(ℝ, ℂ)) : 0 ≤ X j φ := by
    dsimp [X, localWindowPower]
    apply Real.rpow_nonneg
    apply intervalIntegral.integral_nonneg_of_forall (by linarith : (j.1 : ℝ) - 1 ≤ j.1 + 1)
    intro x
    positivity
  have hX : ∀ s : ℝ, 0 ≤ s → ∀ j : {j : ℤ // j ∈ J},
      gibbs p L {φ | β ^ (-1 / q) * (0 + s) ^ (1 / q) ≤ |X j φ|} ≤
        ENNReal.ofReal (Cw * Real.exp (-s)) := by
    intro s hs j
    have h := hwindow L hL j.1 s hs
    have hwindow' : gibbs p L
        {φ | β ^ (-1 / q) * s ^ (1 / q) ≤ X j φ} ≤
        ENNReal.ofReal (Cw * Real.exp (-s)) := by
      simpa [X, localWindowPower, q, zero_add] using h
    have hsets : {φ : C(ℝ, ℂ) | β ^ (-1 / q) * (0 + s) ^ (1 / q) ≤ |X j φ|} =
        {φ | β ^ (-1 / q) * (0 + s) ^ (1 / q) ≤ X j φ} := by
      ext φ
      simp only [Set.mem_ofPred_eq]
      rw [abs_of_nonneg (hXnonneg j φ)]
    rw [hsets]
    simpa only [zero_add] using hwindow'
  have hX' : ∀ s : ℝ, 0 ≤ s → ∀ j : {j : ℤ // j ∈ J},
      gibbs p L {φ | β ^ (-1 / q) * (0 + s) ^ (1 / q) ≤ |X j φ|} ≤
        ENNReal.ofReal (Cw * Real.exp (-1 * s)) := by
    intro s hs j
    have hexp : -s = -1 * s := by ring
    rw [← hexp]
    exact hX s hs j
  have hmax := maximum_tail_estimate (gibbs p L) X 0 Cw β 1 q
    (by norm_num) hCw hβ (by norm_num) (by linarith) hX'
  have hcardJ : ((J.card : ℕ) : ℝ) ≤ R ^ 2 := by
    have hcard := card_window_grid_le R hR
    have hRquad : 4 * R + 1 ≤ R ^ 2 := by nlinarith
    dsimp [J]
    exact hcard.trans hRquad
  have hcardpos : 0 < (J.card : ℝ) := by
    have : 0 < J.card := Finset.card_pos.mpr ⟨0, hzero⟩
    exact_mod_cast this
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hlogcard : Real.log (J.card : ℝ) ≤ 2 * Real.log R := by
    calc
      Real.log (J.card : ℝ) ≤ Real.log (R ^ 2) := Real.log_le_log hcardpos hcardJ
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hbase : 0 ≤ Real.log R + t := by positivity
  have hmaxThreshold :
      β ^ (-1 / q) * (Real.log (J.card : ℝ) + t) ^ (1 / q) ≤
        (C₀ / 4) * (Real.log R + t) ^ (1 / q) := by
    have harg : 0 ≤ Real.log (J.card : ℝ) + t := by positivity
    have hargle : Real.log (J.card : ℝ) + t ≤ 2 * (Real.log R + t) := by linarith
    have hpow := Real.rpow_le_rpow harg hargle (by positivity : 0 ≤ (1 / q : ℝ))
    dsimp [C₀]
    calc
      β ^ (-1 / q) * (Real.log (J.card : ℝ) + t) ^ (1 / q) ≤
          β ^ (-1 / q) * (2 * (Real.log R + t)) ^ (1 / q) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (le_of_lt hβ) _)
      _ = (4 * β ^ (-1 / q) * 2 ^ (1 / q) / 4) * (Real.log R + t) ^ (1 / q) := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hbase]
        ring
  have htargetSlack : C₀ / 2 < C := by
    exact lt_of_lt_of_le (by linarith [hC₀]) (le_max_left _ _)
  have hlocal_bound (φ : C(ℝ, ℂ))
      (hφ : ¬ β ^ (-1 / q) * (Real.log (J.card : ℝ) + t) ^ (1 / q) ≤
        ⨆ j : {j : ℤ // j ∈ J}, |X j φ|) :
      localLpNorm (ENNReal.ofReal q) (Set.Icc (-2 * R) (2 * R)) φ <
        ENNReal.ofReal (C * (Real.log R + t) ^ (1 / q)) := by
    have hmax_lt : (⨆ j : {j : ℤ // j ∈ J}, |X j φ|) <
        β ^ (-1 / q) * (Real.log (J.card : ℝ) + t) ^ (1 / q) := lt_of_not_ge hφ
    have hqof : ENNReal.ofReal q = ENNReal.ofReal (p + 1) := by rfl
    have hgrid := localLpNorm_le_two_mul_iSup_window (ENNReal.ofReal q)
      ((ENNReal.one_le_ofReal).2 (by linarith)) R hR φ
    have hgrid' : localLpNorm (ENNReal.ofReal q) (Set.Icc (-2 * R) (2 * R)) φ ≤
        2 * ⨆ j : {j : ℤ // j ∈ J},
          eLpNorm (⇑φ) (ENNReal.ofReal q)
            (volume.restrict (Set.Icc ((j.1 : ℝ) - 1) (j.1 + 1))) := by
      simpa only [J, iSup_subtype'] using hgrid
    have hnorm_eq (j : {j : ℤ // j ∈ J}) :
        eLpNorm (⇑φ) (ENNReal.ofReal q)
          (volume.restrict (Set.Icc ((j.1 : ℝ) - 1) (j.1 + 1))) =
          ENNReal.ofReal (X j φ) := by
      rw [eLpNorm_window_eq q (by linarith) (⇑φ) φ.continuous _ _ (by linarith)]
      rfl
    have hnorm_le : ∀ j : {j : ℤ // j ∈ J},
        eLpNorm (⇑φ) (ENNReal.ofReal q)
          (volume.restrict (Set.Icc ((j.1 : ℝ) - 1) (j.1 + 1))) ≤
          ENNReal.ofReal (β ^ (-1 / q) * (Real.log (J.card : ℝ) + t) ^ (1 / q)) := by
      intro j
      rw [hnorm_eq]
      apply ENNReal.ofReal_le_ofReal
      have hjle : X j φ ≤ ⨆ j : {j : ℤ // j ∈ J}, |X j φ| := by
        have hle := le_ciSup (Finite.bddAbove_range (fun j : {j : ℤ // j ∈ J} => |X j φ|)) j
        simpa only [abs_of_nonneg (hXnonneg j φ)] using hle
      exact le_trans hjle hmax_lt.le
    have hsup_le : (⨆ j : {j : ℤ // j ∈ J},
        eLpNorm (⇑φ) (ENNReal.ofReal q)
          (volume.restrict (Set.Icc ((j.1 : ℝ) - 1) (j.1 + 1)))) ≤
        ENNReal.ofReal (β ^ (-1 / q) * (Real.log (J.card : ℝ) + t) ^ (1 / q)) :=
      iSup_le hnorm_le
    have hbound : localLpNorm (ENNReal.ofReal q) (Set.Icc (-2 * R) (2 * R)) φ ≤
        ENNReal.ofReal (2 * (β ^ (-1 / q) * (Real.log (J.card : ℝ) + t) ^ (1 / q))) := by
      calc
        localLpNorm (ENNReal.ofReal q) (Set.Icc (-2 * R) (2 * R)) φ ≤
            2 * ⨆ j : {j : ℤ // j ∈ J},
              eLpNorm (⇑φ) (ENNReal.ofReal q)
                (volume.restrict (Set.Icc ((j.1 : ℝ) - 1) (j.1 + 1))) := hgrid'
        _ ≤ 2 * ENNReal.ofReal (β ^ (-1 / q) *
            (Real.log (J.card : ℝ) + t) ^ (1 / q)) := by gcongr
        _ = ENNReal.ofReal (2 * (β ^ (-1 / q) *
            (Real.log (J.card : ℝ) + t) ^ (1 / q))) := by
          calc
            2 * ENNReal.ofReal _ = ENNReal.ofReal 2 * ENNReal.ofReal _ := by norm_num
            _ = _ := (ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))).symm
    have hstrict : 2 * (β ^ (-1 / q) * (Real.log (J.card : ℝ) + t) ^ (1 / q)) <
        C * (Real.log R + t) ^ (1 / q) := by
      calc
        2 * (β ^ (-1 / q) * (Real.log (J.card : ℝ) + t) ^ (1 / q)) ≤
            2 * ((C₀ / 4) * (Real.log R + t) ^ (1 / q)) := by gcongr
        _ = C₀ / 2 * (Real.log R + t) ^ (1 / q) := by dsimp [C₀]; ring
        _ < C * (Real.log R + t) ^ (1 / q) := by
          exact mul_lt_mul_of_pos_right htargetSlack (Real.rpow_pos_of_pos (by positivity) _)
    exact lt_of_le_of_lt hbound ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hstrict)
  have hsubset :
      {φ : C(ℝ, ℂ) | ENNReal.ofReal (C * (Real.log R + t) ^ (1 / q)) ≤
        localLpNorm (ENNReal.ofReal q) (Set.Icc (-2 * R) (2 * R)) φ} ⊆
      {φ | β ^ (-1 / q) * (0 + Real.log (J.card : ℝ) + t) ^ (1 / q) ≤
        ⨆ j : {j : ℤ // j ∈ J}, |X j φ|} := by
    intro φ hφ
    by_contra hnot
    have hnot' : ¬ β ^ (-1 / q) * (Real.log (J.card : ℝ) + t) ^ (1 / q) ≤
        ⨆ j : {j : ℤ // j ∈ J}, |X j φ| := by
      simpa only [Set.mem_ofPred_eq, zero_add] using hnot
    have hloc := hlocal_bound φ hnot'
    exact (not_lt_of_ge hφ) hloc
  calc
    gibbs p L {φ | ENNReal.ofReal (C * (Real.log R + t) ^ (1 / q)) ≤
        localLpNorm (ENNReal.ofReal q) (Set.Icc (-2 * R) (2 * R)) φ} ≤
      gibbs p L {φ | β ^ (-1 / q) * (0 + Real.log (J.card : ℝ) + t) ^ (1 / q) ≤
        ⨆ j : {j : ℤ // j ∈ J}, |X j φ|} := measure_mono hsubset
    _ ≤ ENNReal.ofReal (Cw * Real.exp (-1 * t)) := by
      simpa [J, X, q, one_div] using hmax t ht
    _ ≤ ENNReal.ofReal (C * Real.exp (-1 * t)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right hCwC (Real.exp_nonneg _)

/-- The low-frequency projection has an exponential local Hölder-norm tail, by local
Bernstein together with the local-norm and weighted `L¹` tails. -/
theorem gibbs_lowFreq_tail (p : ℝ) (hp : 1 < p) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ L : ℝ, 10 ≤ L → ∀ j : ℕ, ∀ R : ℝ, 10 ≤ R →
      ∀ t : ℝ, 0 < t →
      gibbs p L {φ | ENNReal.ofReal (C * (2 ^ j : ℝ) ^ (1 / (p + 1)) *
            (Real.log R + t) ^ (1 / (p + 1))) <
          holderNorm 0 (Set.Icc (-R) R) (lowFreq j φ)} ≤
        ENNReal.ofReal (C * Real.exp (-c * t)) := by
  obtain ⟨Cl, cl, hCl, hcl, hlocalTail⟩ := gibbs_localLpNorm_tail p hp
  obtain ⟨Cw, cw, hCw, hcw, hweightedTail⟩ := gibbs_weightedL1_tail p hp
  let q : ℝ := p + 1
  let a : ℝ := 1 / q
  obtain ⟨Cb, hCb, hBernstein⟩ := holderNorm_lowFreq_le 10 (by norm_num) q
    (by dsimp [q]; linarith)
  let M : ℝ := Cl + Cw
  let C : ℝ := 1 + M + Cb * M
  let c : ℝ := min cl cw / 2
  have hq : 1 < q := by dsimp [q]; linarith
  have hqpos : 0 < q := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hCpos : 0 < C := by dsimp [C, M]; positivity
  have hCge1 : 1 ≤ C := by dsimp [C, M]; linarith [mul_nonneg hCb.le (add_nonneg hCl.le hCw.le)]
  have hCM : M ≤ C := by
    dsimp [C]
    have hnonneg : 0 ≤ 1 + Cb * M := by dsimp [M]; positivity
    linarith
  have hCbM : Cb * M ≤ C := by
    dsimp [C]
    have hnonneg : 0 ≤ 1 + M := by dsimp [M]; positivity
    linarith
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C, c, hCge1, hc, ?_⟩
  intro L hL j R hR t ht
  let A : Set C(ℝ, ℂ) := {φ | ENNReal.ofReal (Cl * (Real.log R + t / 2) ^ a) ≤
    localLpNorm (ENNReal.ofReal q) (Set.Icc (-2 * R) (2 * R)) φ}
  let B : Set C(ℝ, ℂ) := {φ | ENNReal.ofReal (Cw * (t / 2) ^ a) < weightedL1 10 φ}
  let scale : ℝ := (2 ^ j : ℝ) ^ a
  let targetPower : ℝ := (Real.log R + t) ^ a
  have ht2 : 0 < t / 2 := by positivity
  have hRpos : 0 < R := by linarith
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hlogt : 0 < Real.log R + t := by positivity
  have hscale1 : 1 ≤ scale := by
    dsimp [scale]
    apply Real.one_le_rpow
    · exact one_le_pow₀ (by norm_num)
    · exact ha.le
  have hscale_nonneg : 0 ≤ scale := le_trans (by norm_num) hscale1
  have htargetPower_pos : 0 < targetPower := by
    dsimp [targetPower]
    exact Real.rpow_pos_of_pos hlogt _
  have hlocalPower : (Real.log R + t / 2) ^ a ≤ targetPower := by
    dsimp [targetPower]
    apply Real.rpow_le_rpow (by positivity) (by linarith) ha.le
  have hweightedPower : (t / 2) ^ a ≤ targetPower := by
    dsimp [targetPower]
    apply Real.rpow_le_rpow (by positivity) (by linarith [hlogR]) ha.le
  have hRN : 1 ≤ R * (2 ^ j : ℝ) := by
    calc
      1 ≤ R := by linarith
      _ ≤ R * (2 ^ j : ℝ) := by
        have h2j : 1 ≤ (2 ^ j : ℝ) := one_le_pow₀ (by norm_num)
        simpa using mul_le_mul_of_nonneg_left h2j hRpos.le
  have hfar : (R * (2 ^ j : ℝ)) ^ (-10 : ℝ) ≤ 1 := by
    calc
      (R * (2 ^ j : ℝ)) ^ (-10 : ℝ) ≤ (R * (2 ^ j : ℝ)) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hRN (by norm_num)
      _ = 1 := by simp
  have htailFactor : (R * (2 ^ j : ℝ)) ^ (-10 : ℝ) ≤ scale :=
    hfar.trans hscale1
  have hscale_mul_power :
      (R * (2 ^ j : ℝ)) ^ (-10 : ℝ) * (t / 2) ^ a ≤ scale * targetPower := by
    exact mul_le_mul htailFactor hweightedPower (by positivity) (by positivity)
  have hlocalTail' : gibbs p L A ≤ ENNReal.ofReal (Cl * Real.exp (-cl * (t / 2))) := by
    have h := hlocalTail L hL R hR (t / 2) ht2
    simpa [A, q, a, mul_comm, mul_left_comm, mul_assoc] using h
  have hweightedTail' : gibbs p L B ≤ ENNReal.ofReal (Cw * Real.exp (-cw * (t / 2))) := by
    have h := hweightedTail L hL (t / 2) ht2
    simpa [B, q, a] using h
  have hsubset :
      {φ : C(ℝ, ℂ) | ENNReal.ofReal (C * scale * targetPower) <
        holderNorm 0 (Set.Icc (-R) R) (lowFreq j φ)} ⊆ A ∪ B := by
    intro φ hφ
    by_contra hnot
    have hnotA : φ ∉ A := by
      intro hA
      exact hnot (Or.inl hA)
    have hnotB : φ ∉ B := by
      intro hB
      exact hnot (Or.inr hB)
    have hlocal :
        localLpNorm (ENNReal.ofReal q) (Set.Icc (-2 * R) (2 * R)) φ ≤
          ENNReal.ofReal (Cl * (Real.log R + t / 2) ^ a) := by
      exact le_of_lt (lt_of_not_ge (by simpa [A] using hnotA))
    have hweighted : weightedL1 10 (⇑φ) ≤ ENNReal.ofReal (Cw * (t / 2) ^ a) := by
      exact le_of_not_gt (by simpa [B] using hnotB)
    have hbern := hBernstein j R hR (⇑φ) φ.continuous.aestronglyMeasurable
    have hbern' :
        holderNorm 0 (Set.Icc (-R) R) (lowFreq j φ) ≤
          ENNReal.ofReal (Cb * scale) *
              localLpNorm (ENNReal.ofReal q) (Set.Icc (-2 * R) (2 * R)) φ +
            ENNReal.ofReal (Cb * (R * (2 ^ j : ℝ)) ^ (-10 : ℝ)) *
              weightedL1 10 (⇑φ) := by
      simpa [q, a, scale] using hbern
    have hterm1Real :
        Cb * scale * (Cl * (Real.log R + t / 2) ^ a) ≤
          Cb * Cl * scale * targetPower := by
      calc
        Cb * scale * (Cl * (Real.log R + t / 2) ^ a) =
            (Cb * Cl * scale) * (Real.log R + t / 2) ^ a := by ring
        _ ≤ (Cb * Cl * scale) * targetPower :=
          mul_le_mul_of_nonneg_left hlocalPower (by positivity)
        _ = Cb * Cl * scale * targetPower := by ring
    have hterm2Real :
        Cb * (R * (2 ^ j : ℝ)) ^ (-10 : ℝ) * (Cw * (t / 2) ^ a) ≤
          Cb * Cw * scale * targetPower := by
      calc
        Cb * (R * (2 ^ j : ℝ)) ^ (-10 : ℝ) * (Cw * (t / 2) ^ a) =
            Cb * Cw * ((R * (2 ^ j : ℝ)) ^ (-10 : ℝ) * (t / 2) ^ a) := by ring
        _ ≤ Cb * Cw * (scale * targetPower) :=
          mul_le_mul_of_nonneg_left hscale_mul_power (by positivity)
        _ = Cb * Cw * scale * targetPower := by ring
    have hterm1 :
        ENNReal.ofReal (Cb * scale) *
            localLpNorm (ENNReal.ofReal q) (Set.Icc (-2 * R) (2 * R)) φ ≤
          ENNReal.ofReal (Cb * Cl * scale * targetPower) := by
      calc
        ENNReal.ofReal (Cb * scale) *
            localLpNorm (ENNReal.ofReal q) (Set.Icc (-2 * R) (2 * R)) φ ≤
          ENNReal.ofReal (Cb * scale) *
            ENNReal.ofReal (Cl * (Real.log R + t / 2) ^ a) :=
          mul_le_mul_of_nonneg_left hlocal (by positivity)
        _ = ENNReal.ofReal (Cb * scale * (Cl * (Real.log R + t / 2) ^ a)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (Cb * Cl * scale * targetPower) :=
          ENNReal.ofReal_le_ofReal hterm1Real
    have hterm2 :
        ENNReal.ofReal (Cb * (R * (2 ^ j : ℝ)) ^ (-10 : ℝ)) *
            weightedL1 10 (⇑φ) ≤ ENNReal.ofReal (Cb * Cw * scale * targetPower) := by
      calc
        ENNReal.ofReal (Cb * (R * (2 ^ j : ℝ)) ^ (-10 : ℝ)) *
            weightedL1 10 (⇑φ) ≤
          ENNReal.ofReal (Cb * (R * (2 ^ j : ℝ)) ^ (-10 : ℝ)) *
            ENNReal.ofReal (Cw * (t / 2) ^ a) :=
          mul_le_mul_of_nonneg_left hweighted (by positivity)
        _ = ENNReal.ofReal
            (Cb * (R * (2 ^ j : ℝ)) ^ (-10 : ℝ) * (Cw * (t / 2) ^ a)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (Cb * Cw * scale * targetPower) :=
          ENNReal.ofReal_le_ofReal hterm2Real
    have hsumReal :
        Cb * Cl * scale * targetPower + Cb * Cw * scale * targetPower ≤
          C * scale * targetPower := by
      calc
        Cb * Cl * scale * targetPower + Cb * Cw * scale * targetPower =
            Cb * M * scale * targetPower := by dsimp [M]; ring
        _ = (Cb * M) * (scale * targetPower) := by ring
        _ ≤ C * (scale * targetPower) :=
          mul_le_mul_of_nonneg_right hCbM
            (mul_nonneg hscale_nonneg (le_of_lt htargetPower_pos))
        _ = C * scale * targetPower := by ring
    have hbernBound :
        holderNorm 0 (Set.Icc (-R) R) (lowFreq j φ) ≤
          ENNReal.ofReal (C * scale * targetPower) := by
      calc
        holderNorm 0 (Set.Icc (-R) R) (lowFreq j φ) ≤
            ENNReal.ofReal (Cb * scale) *
                localLpNorm (ENNReal.ofReal q) (Set.Icc (-2 * R) (2 * R)) φ +
              ENNReal.ofReal (Cb * (R * (2 ^ j : ℝ)) ^ (-10 : ℝ)) *
                weightedL1 10 (⇑φ) := hbern'
        _ ≤ ENNReal.ofReal (Cb * Cl * scale * targetPower) +
              ENNReal.ofReal (Cb * Cw * scale * targetPower) := add_le_add hterm1 hterm2
        _ = ENNReal.ofReal
              (Cb * Cl * scale * targetPower + Cb * Cw * scale * targetPower) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ ENNReal.ofReal (C * scale * targetPower) := ENNReal.ofReal_le_ofReal hsumReal
    exact (not_lt_of_ge hbernBound) hφ
  have hlocalExp : Real.exp (-cl * (t / 2)) ≤ Real.exp (-c * t) := by
    apply Real.exp_le_exp.mpr
    have hmin := min_le_left cl cw
    have hprod : min cl cw * (t / 2) ≤ cl * (t / 2) :=
      mul_le_mul_of_nonneg_right hmin (by positivity)
    dsimp [c]
    nlinarith [hprod]
  have hweightExp : Real.exp (-cw * (t / 2)) ≤ Real.exp (-c * t) := by
    apply Real.exp_le_exp.mpr
    have hmin := min_le_right cl cw
    have hprod : min cl cw * (t / 2) ≤ cw * (t / 2) :=
      mul_le_mul_of_nonneg_right hmin (by positivity)
    dsimp [c]
    nlinarith [hprod]
  have hscalar :
      Cl * Real.exp (-cl * (t / 2)) + Cw * Real.exp (-cw * (t / 2)) ≤
        C * Real.exp (-c * t) := by
    calc
      Cl * Real.exp (-cl * (t / 2)) + Cw * Real.exp (-cw * (t / 2)) ≤
          Cl * Real.exp (-c * t) + Cw * Real.exp (-c * t) :=
        add_le_add (mul_le_mul_of_nonneg_left hlocalExp hCl.le)
          (mul_le_mul_of_nonneg_left hweightExp hCw.le)
      _ = M * Real.exp (-c * t) := by dsimp [M]; ring
      _ ≤ C * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right hCM (Real.exp_nonneg _)
  calc
    gibbs p L {φ | ENNReal.ofReal (C * (2 ^ j : ℝ) ^ (1 / (p + 1)) *
          (Real.log R + t) ^ (1 / (p + 1))) <
        holderNorm 0 (Set.Icc (-R) R) (lowFreq j φ)} ≤ gibbs p L (A ∪ B) := by
      apply measure_mono
      simpa [q, a, scale, targetPower] using hsubset
    _ ≤ gibbs p L A + gibbs p L B := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Cl * Real.exp (-cl * (t / 2))) +
          ENNReal.ofReal (Cw * Real.exp (-cw * (t / 2))) :=
      add_le_add hlocalTail' hweightedTail'
    _ = ENNReal.ofReal
          (Cl * Real.exp (-cl * (t / 2)) + Cw * Real.exp (-cw * (t / 2))) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := ENNReal.ofReal_le_ofReal hscalar

end InfiniteVolume

end
