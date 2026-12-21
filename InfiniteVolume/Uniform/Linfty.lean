module

public import InfiniteVolume.Uniform.Holder
import InfiniteVolume.Frozen.Main.Measures
import InfiniteVolume.Frozen.Prelim.MaximumTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform local space-time supremum tails

The time grid and the time-Hölder error reduce the local space-time supremum to fixed-time
Gibbs tails.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private noncomputable abbrev linftyGridSize (T R : ℝ) : ℕ :=
  ⌊2 * T * (T * R) ^ 125⌋₊ + 1

private noncomputable abbrev linftyGridIndex (T R : ℝ) := Fin (linftyGridSize T R)

private noncomputable def linftyGridTime (T R : ℝ) (j : linftyGridIndex T R) : ℝ :=
  -T + (j.val : ℝ) / (T * R) ^ 125

private theorem linftyGrid_time_mem (T R : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R)
    (j : linftyGridIndex T R) :
    linftyGridTime T R j ∈ Set.Icc (-T) T := by
  have hTR : 1 ≤ T * R := by nlinarith
  have hS : 0 < (T * R) ^ 125 := by positivity
  have hj : j.val ≤ ⌊2 * T * (T * R) ^ 125⌋₊ := by
    have hjlt : j.val < linftyGridSize T R := j.isLt
    change j.val < ⌊2 * T * (T * R) ^ 125⌋₊ + 1 at hjlt
    omega
  have hjR : (j.val : ℝ) ≤ (⌊2 * T * (T * R) ^ 125⌋₊ : ℝ) := by
    exact_mod_cast hj
  have hfloor := Nat.floor_le (show 0 ≤ 2 * T * (T * R) ^ 125 by positivity)
  have hjle : (j.val : ℝ) / (T * R) ^ 125 ≤ 2 * T := by
    apply (div_le_iff₀ hS).2
    calc
      (j.val : ℝ) ≤ (⌊2 * T * (T * R) ^ 125⌋₊ : ℝ) := hjR
      _ ≤ 2 * T * (T * R) ^ 125 := hfloor
  constructor
  · dsimp [linftyGridTime]
    have hjnonneg : 0 ≤ (j.val : ℝ) / (T * R) ^ 125 := by positivity
    linarith
  · dsimp [linftyGridTime]
    linarith

private theorem linftyGrid_cover (T R t : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R)
    (ht : t ∈ Set.Icc (-T) T) :
    ∃ j : linftyGridIndex T R,
      |t - linftyGridTime T R j| ≤ (T * R) ^ (-125 : ℝ) := by
  have hTR : 1 ≤ T * R := by nlinarith
  have hS : 0 < (T * R) ^ 125 := by positivity
  let k : ℕ := ⌊(t + T) * (T * R) ^ 125⌋₊
  have hklt : k < linftyGridSize T R := by
    have hh := Nat.floor_mono
      (show (t + T) * (T * R) ^ 125 ≤ 2 * T * (T * R) ^ 125 by nlinarith [ht.2])
    change k < ⌊2 * T * (T * R) ^ 125⌋₊ + 1
    dsimp [k]
    omega
  let j : linftyGridIndex T R := ⟨k, hklt⟩
  have hklo := Nat.floor_le
    (show 0 ≤ (t + T) * (T * R) ^ 125 by nlinarith [ht.1])
  have hkhi := Nat.lt_floor_add_one ((t + T) * (T * R) ^ 125)
  have hlo : (k : ℝ) / (T * R) ^ 125 ≤ t + T := by
    apply (div_le_iff₀ hS).2
    dsimp [k]
    exact hklo
  have hhi' : t + T ≤ ((k : ℝ) + 1) / (T * R) ^ 125 :=
    (le_div_iff₀ hS).2 hkhi.le
  have hhi : t + T ≤ (k : ℝ) / (T * R) ^ 125 + 1 / (T * R) ^ 125 := by
    simpa only [add_div] using hhi'
  have hdist : |t - linftyGridTime T R j| ≤ 1 / (T * R) ^ 125 := by
    rw [abs_le]
    constructor
    · dsimp [linftyGridTime, j]
      linarith
    · dsimp [linftyGridTime, j]
      linarith
  have hpow : 1 / (T * R) ^ 125 = (T * R) ^ (-125 : ℝ) := by
    rw [Real.rpow_neg (by positivity : 0 ≤ T * R)]
    simp
  exact ⟨j, hdist.trans_eq hpow⟩

private theorem linftyGrid_card_eq (T R : ℝ) :
    Fintype.card (linftyGridIndex T R) = ⌊2 * T * (T * R) ^ 125⌋₊ + 1 := by
  change Fintype.card (Fin (linftyGridSize T R)) = _
  rw [Fintype.card_fin]

private theorem linftyGrid_card_le_four (T R : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R) :
    (Fintype.card (linftyGridIndex T R) : ℝ) ≤ 4 * T * (T * R) ^ 125 := by
  let S := T * R
  have hS : 1 ≤ S := by dsimp [S]; nlinarith
  have hf := Nat.floor_le (show 0 ≤ 2 * T * S ^ 125 by positivity)
  have hS125 : (1 : ℝ) ≤ S ^ 125 := one_le_pow₀ hS (n := 125)
  have hx : 1 ≤ 2 * T * S ^ 125 := by
    calc
      1 ≤ 2 * T := by linarith
      _ = (2 * T) * 1 := by ring
      _ ≤ (2 * T) * S ^ 125 := mul_le_mul_of_nonneg_left hS125 (by positivity)
  have hfloor : (⌊2 * T * S ^ 125⌋₊ : ℝ) ≤ 2 * T * S ^ 125 := by
    simpa [S] using hf
  have hcardVal : (Fintype.card (linftyGridIndex T R) : ℝ) =
      (⌊2 * T * S ^ 125⌋₊ : ℝ) + 1 := by
    rw [linftyGrid_card_eq]
    norm_num [S]
  rw [hcardVal]
  nlinarith [hfloor, hx]

private theorem linftyGrid_card_poly (T R : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R) :
    (Fintype.card (linftyGridIndex T R) : ℝ) ≤ 4 * (T + R) ^ 251 := by
  let S := T * R
  have hcard := linftyGrid_card_le_four T R hT hR
  have hTR : T * R ≤ (T + R) ^ 2 := by nlinarith [sq_nonneg (T - R)]
  have hTle : T ≤ T + R := by linarith
  have hpow : S ^ 125 ≤ (T + R) ^ 250 := by
    dsimp [S]
    calc
      (T * R) ^ 125 ≤ ((T + R) ^ 2) ^ 125 := by gcongr
      _ = (T + R) ^ 250 := by rw [← pow_mul]
  have hcoef : 4 * T ≤ 4 * (T + R) := by nlinarith only [hTle]
  calc
    (Fintype.card (linftyGridIndex T R) : ℝ) ≤ 4 * T * S ^ 125 := by
      simpa [S] using hcard
    _ ≤ 4 * (T + R) * (T + R) ^ 250 := by
      calc
        4 * T * S ^ 125 ≤ 4 * T * (T + R) ^ 250 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ 4 * (T + R) * (T + R) ^ 250 :=
          mul_le_mul_of_nonneg_right hcoef (pow_nonneg (by positivity) _)
    _ = 4 * (T + R) ^ 251 := by rw [mul_assoc, ← pow_succ']

private theorem linftyGrid_card_pos (T R : ℝ) :
    0 < (Fintype.card (linftyGridIndex T R) : ℝ) := by
  rw [show Fintype.card (linftyGridIndex T R) =
    ⌊2 * T * (T * R) ^ 125⌋₊ + 1 by exact linftyGrid_card_eq T R]
  positivity

private theorem linftyGrid_card_log (T R : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R) :
    Real.log (Fintype.card (linftyGridIndex T R) : ℝ) ≤
      3 + 251 * Real.log (T + R) := by
  have hcardPos := linftyGrid_card_pos T R
  have hpoly := linftyGrid_card_poly T R hT hR
  have hh := Real.log_le_log hcardPos hpoly
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity), Real.log_pow] at hh
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  calc
    Real.log (Fintype.card (linftyGridIndex T R) : ℝ) ≤
        Real.log 4 + 251 * Real.log (T + R) := hh
    _ ≤ 3 + 251 * Real.log (T + R) := by
      have h4' : Real.log 4 ≤ 3 := by linarith only [h4]
      exact add_le_add_left h4' _

private theorem linfty_fixed_time_input (p L R G g q : ℝ) (hR : 10 ≤ R) (hL : 10 ≤ L)
    (hG : 0 < G)
    (hexp : 1 / q = 2 / (p + 3))
    (hgibbs : ∀ R : ℝ, 10 ≤ R → ∀ t : ℝ, 1 ≤ t → ∀ L : ℝ, 10 ≤ L →
      gibbs p L {φ | ENNReal.ofReal (G * (Real.log R + t) ^ (2 / (p + 3))) ≤
        holderNorm 0 (Set.Icc (-R) R) φ} ≤ ENNReal.ofReal (G * Real.exp (-g * t)))
    (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)) (hΦ : IsGibbsFlow p L Φ) (t : ℝ)
    (X : C(ℝ, ℂ) → ℝ) (hXnonneg : ∀ φ, 0 ≤ X φ)
    (hnorm : ∀ φ, holderNorm 0 (Set.Icc (-R) R) ((Φ φ).curry t) =
      ENNReal.ofReal (G * X φ))
    (v : ℝ) (hv : 0 ≤ v) :
    gibbs p L {φ | (Real.log R + 1 + v) ^ (1 / q) ≤ |X φ|} ≤
      ENNReal.ofReal (G * Real.exp (-g) * Real.exp (-g * v)) := by
  let A := Real.log R + 1
  let S₀ : Set C(ℝ, ℂ) := {ψ | ENNReal.ofReal (G * (A + v) ^ (1 / q)) ≤
    holderNorm 0 (Set.Icc (-R) R) ψ}
  have htail := hgibbs R hR (1 + v) (by linarith) L hL
  have hsubset : {φ | (Real.log R + 1 + v) ^ (1 / q) ≤ |X φ|} ⊆
      {φ | (Φ φ).curry t ∈ S₀} := by
    intro φ hφ
    have hreal : (Real.log R + 1 + v) ^ (1 / q) ≤ X φ := by
      simpa [abs_of_nonneg (hXnonneg φ)] using hφ
    have hmulX : G * (A + v) ^ (1 / q) ≤ G * X φ := by
      exact mul_le_mul_of_nonneg_left (by simpa [A] using hreal) hG.le
    change ENNReal.ofReal (G * (A + v) ^ (1 / q)) ≤
      holderNorm 0 (Set.Icc (-R) R) ((Φ φ).curry t)
    rw [hnorm]
    exact ENNReal.ofReal_le_ofReal hmulX
  calc
    gibbs p L {φ | (Real.log R + 1 + v) ^ (1 / q) ≤ |X φ|} ≤
        gibbs p L {φ | (Φ φ).curry t ∈ S₀} := measure_mono hsubset
    _ ≤ gibbs p L S₀ := hΦ.gibbs_slice_le t S₀
    _ ≤ ENNReal.ofReal (G * Real.exp (-g * (1 + v))) := by
      have hthreshold : (A + v) ^ (1 / q) =
          (Real.log R + (1 + v)) ^ (2 / (p + 3)) := by
        rw [hexp]
        congr 1
        dsimp [A]
        ring
      have hset : S₀ = {ψ : C(ℝ, ℂ) | ENNReal.ofReal
          (G * (Real.log R + (1 + v)) ^ (2 / (p + 3))) ≤
            holderNorm 0 (Set.Icc (-R) R) ψ} := by
        ext ψ
        simp only [S₀, Set.mem_ofPred_eq]
        rw [hthreshold]
      simpa only [← hset] using htail
    _ = ENNReal.ofReal (G * Real.exp (-g) * Real.exp (-g * v)) := by
      congr 1
      rw [show -g * (1 + v) = -g + -g * v by ring, Real.exp_add]
      ring

private theorem linfty_measure_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsZeroOrProbabilityMeasure P] (s : Set Ω) : P s ≤ 1 := by
  rcases eq_zero_or_isProbabilityMeasure P with hzero | hprob
  · simp [hzero]
  · let : IsProbabilityMeasure P := hprob
    calc
      P s ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ

private theorem linfty_maximum_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsZeroOrProbabilityMeasure P] {J : Type*} [Fintype J] [Nonempty J]
    (X : J → Ω → ℝ) (A B g q : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (hg : 0 < g)
    (hq : 0 < q)
    (hinput : ∀ v : ℝ, 0 ≤ v → ∀ j : J,
      P {ω | (A + v) ^ (1 / q) ≤ |X j ω|} ≤ ENNReal.ofReal (B * Real.exp (-g * v)))
    (v : ℝ) (hv : 0 < v) :
    P {ω | (A + g⁻¹ * Real.log (Fintype.card J) + v) ^ (1 / q) ≤
      ⨆ j : J, |X j ω|} ≤ ENNReal.ofReal (B * Real.exp (-g * v)) := by
  rcases eq_zero_or_isProbabilityMeasure P with hzero | hprob
  · simp [hzero]
  · let : IsProbabilityMeasure P := hprob
    have hinput' : ∀ v : ℝ, 0 ≤ v → ∀ j : J,
        P {ω | 1 ^ (-1 / q) * (A + v) ^ (1 / q) ≤ |X j ω|} ≤
          ENNReal.ofReal (B * Real.exp (-g * v)) := by
      intro v hv j
      simpa only [Real.one_rpow, one_mul] using hinput v hv j
    have hmax := maximum_tail_estimate P X A B 1 g q hA hB (by norm_num) hg hq hinput'
    simpa only [Real.one_rpow, one_mul] using hmax v hv

private theorem holderNorm_eq_restrict_norm (R : ℝ) (f : C(ℝ, ℂ)) :
    holderNorm 0 (Set.Icc (-R) R) f =
      ENNReal.ofReal ‖f.restrict (Set.Icc (-R) R)‖ := by
  rw [holderNorm_zero_eq]
  calc
    (⨆ x ∈ Set.Icc (-R) R, ‖f x‖ₑ) = ⨆ x : Set.Icc (-R) R, ‖f x.1‖ₑ := by
      exact (iSup_subtype'' _ (fun x ↦ ‖f x‖ₑ)).symm
    _ = ‖f.restrict (Set.Icc (-R) R)‖ₑ := by
      rw [ContinuousMap.enorm_eq_iSup_enorm]
      congr 1
    _ = ENNReal.ofReal ‖f.restrict (Set.Icc (-R) R)‖ := by rw [← ofReal_norm]

private theorem spaceTimeHolderNorm_le_grid_add (T R δ : ℝ) (J : Type*)
    (τ : J → ℝ) (hδ1 : δ ≤ 1)
    (hτ : ∀ j, τ j ∈ Set.Icc (-T) T)
    (hcover : ∀ t ∈ Set.Icc (-T) T, ∃ j, |t - τ j| ≤ δ)
    (u : C(ℝ × ℝ, ℂ)) :
    spaceTimeHolderNorm 0 T (Set.Icc (-R) R) u ≤
      (⨆ j : J, holderNorm 0 (Set.Icc (-R) R) (fun x ↦ u (τ j, x))) +
        ENNReal.ofReal (δ ^ (1 / 5 : ℝ)) *
          mixedHolderNorm (1 / 5) 0 (Set.Icc (-T) T) (Set.Icc (-R) R) u := by
  let H := mixedHolderNorm (1 / 5) 0 (Set.Icc (-T) T) (Set.Icc (-R) R) u
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc (-T) T) (j : J)
      (hjt : |t - τ j| ≤ δ) :
      holderNorm 0 (Set.Icc (-R) R) (fun x ↦ u (t, x) - u (τ j, x)) ≤
        ENNReal.ofReal (δ ^ (1 / 5 : ℝ)) * H := by
    by_cases hEq : t = τ j
    · subst t
      simp [holderNorm_zero_eq]
    · have hpos : 0 < |t - τ j| := abs_pos.mpr (sub_ne_zero.mpr hEq)
      have hpow : |t - τ j| ^ (1 / 5 : ℝ) ≤ δ ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hjt (by norm_num)
      have hden : ENNReal.ofReal (|t - τ j| ^ (1 / 5 : ℝ)) ≤
          ENNReal.ofReal (δ ^ (1 / 5 : ℝ)) := ENNReal.ofReal_le_ofReal hpow
      have hden0 : ENNReal.ofReal (|t - τ j| ^ (1 / 5 : ℝ)) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hpos _)
      have hdenTop : ENNReal.ofReal (|t - τ j| ^ (1 / 5 : ℝ)) ≠ ⊤ :=
        ENNReal.ofReal_ne_top
      have hpair : 0 < |t - τ j| ∧ |t - τ j| ≤ 1 :=
        ⟨hpos, hjt.trans hδ1⟩
      have hsemi : holderNorm 0 (Set.Icc (-R) R)
          (fun x ↦ u (t, x) - u (τ j, x)) /
            ENNReal.ofReal (|t - τ j| ^ (1 / 5 : ℝ)) ≤ H := by
        dsimp [H, mixedHolderNorm]
        rw [ite_eq_right (by norm_num : (1 / 5 : ℝ) ≠ 0)]
        apply le_add_left
        exact le_iSup_of_le t (le_iSup_of_le ht <| le_iSup_of_le (τ j) <|
          le_iSup_of_le (hτ j) <| le_iSup_of_le hpair le_rfl)
      have hmul := (ENNReal.div_le_iff hden0 hdenTop).mp hsemi
      calc
        _ ≤ ENNReal.ofReal (|t - τ j| ^ (1 / 5 : ℝ)) * H := by
          simpa [mul_comm] using hmul
        _ ≤ ENNReal.ofReal (δ ^ (1 / 5 : ℝ)) * H := by gcongr
  unfold spaceTimeHolderNorm
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  obtain ⟨j, hj⟩ := hcover t ht
  have hdecomp : (fun x ↦ u (t, x)) =
      (fun x ↦ u (τ j, x)) + (fun x ↦ u (t, x) - u (τ j, x)) := by
    funext x
    simp
  rw [hdecomp]
  calc
    holderNorm 0 (Set.Icc (-R) R)
        (fun x ↦ u (τ j, x) + (u (t, x) - u (τ j, x))) ≤
        holderNorm 0 (Set.Icc (-R) R) (fun x ↦ u (τ j, x)) +
          holderNorm 0 (Set.Icc (-R) R) (fun x ↦ u (t, x) - u (τ j, x)) :=
      holderNorm_zero_add_le _ _ _
    _ ≤ _ := add_le_add (le_iSup_of_le j le_rfl) (hdiff t ht j hj)

/-- Uniform local space-time supremum tail, from the time grid and Hölder control. -/
theorem uniform_linfty_tail (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ L : ℝ, 10 ≤ L →
      ∀ Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ), IsGibbsFlow p L Φ →
      ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R → ∀ lam : ℝ, 0 < lam →
        gibbs p L {φ | ENNReal.ofReal (C * (Real.log (T + R) + lam) ^ (2 / (p + 3)) +
              C * (T * R) ^ (-20 : ℝ) * lam ^ 2) <
            spaceTimeHolderNorm 0 T (Set.Icc (-R) R) (Φ φ)} ≤
          ENNReal.ofReal (C * Real.exp (-c * lam)) := by
  classical
  have hp : 1 < p := by linarith
  obtain ⟨G, g, hG, hg, hgibbs⟩ := gibbs_tail_estimate p hp
  obtain ⟨H, hHrate, hHbound, hHratePos, hHtail⟩ :=
    uniform_hoelder_tail p hp3 hp5 (1 / 5) (by norm_num) (by norm_num)
  let q : ℝ := (p + 3) / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hexp : 1 / q = 2 / (p + 3) := by dsimp [q]; field_simp
  let K : ℝ := 3 + 254 / g
  let Cg : ℝ := G * K ^ (1 / q)
  let B : ℝ := G * Real.exp (-g)
  let c : ℝ := min g hHrate
  let C : ℝ := max (max (max (max 1 Cg) (9 * H)) (B + H)) (Real.exp c)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 1 ≤ C := by
    dsimp [C]
    calc
      1 ≤ max 1 Cg := le_max_left _ _
      _ ≤ max (max 1 Cg) (9 * H) := le_max_left _ _
      _ ≤ max (max (max 1 Cg) (9 * H)) (B + H) := le_max_left _ _
      _ ≤ max (max (max (max 1 Cg) (9 * H)) (B + H)) (Real.exp c) := le_max_left _ _
  have hCgrid : Cg ≤ C := by
    dsimp [C]
    calc
      Cg ≤ max 1 Cg := le_max_right _ _
      _ ≤ max (max 1 Cg) (9 * H) := le_max_left _ _
      _ ≤ max (max (max 1 Cg) (9 * H)) (B + H) := le_max_left _ _
      _ ≤ max (max (max (max 1 Cg) (9 * H)) (B + H)) (Real.exp c) := le_max_left _ _
  have hCerror : 9 * H ≤ C := by
    dsimp [C]
    calc
      9 * H ≤ max (max 1 Cg) (9 * H) := le_max_right _ _
      _ ≤ max (max (max 1 Cg) (9 * H)) (B + H) := le_max_left _ _
      _ ≤ max (max (max (max 1 Cg) (9 * H)) (B + H)) (Real.exp c) := le_max_left _ _
  have hCB : B + H ≤ C := by
    dsimp [C]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hCexp : Real.exp c ≤ C := by
    dsimp [C]
    exact le_max_right _ _
  have hc : 0 < c := by dsimp [c]; exact lt_min hg hHratePos
  refine ⟨C, c, hC, hc, ?_⟩
  intro L hL Φ hΦ T hT R hR lam hlam
  let : IsZeroOrProbabilityMeasure (gibbs p L) := by
    unfold gibbs
    infer_instance
  let S := T * R
  let δ := S ^ (-125 : ℝ)
  have hsizeExists : ∃ n : ℕ, n = ⌊2 * T * (T * R) ^ 125⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ := hsizeExists
  let J := Fin n
  let τ : J → ℝ := fun j ↦ -T + (j.val : ℝ) / (T * R) ^ 125
  have hnpos : 0 < n := by rw [hn]; omega
  let : Nonempty J := ⟨⟨0, hnpos⟩⟩
  have hS : 1 ≤ S := by dsimp [S]; nlinarith
  have hδeq : δ = S ^ (-125 : ℝ) := rfl
  have hδfrac : δ = 1 / S ^ 125 := by
    dsimp [δ]
    rw [Real.rpow_neg (by positivity : 0 ≤ S)]
    simp
  have hδ1 : δ ≤ 1 := by
    rw [hδfrac]
    rw [one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hS (n := 125))
  have hdeltaPow : δ ^ (1 / 5 : ℝ) = S ^ (-25 : ℝ) := by
    rw [hδeq, ← Real.rpow_mul (by positivity : 0 ≤ S)]
    norm_num
  have hτmem : ∀ j, τ j ∈ Set.Icc (-T) T := by
    intro j
    have hjval : j.val ≤ ⌊2 * T * (T * R) ^ 125⌋₊ := by
      have hjlt := j.isLt
      have hjlt' : j.val < ⌊2 * T * (T * R) ^ 125⌋₊ + 1 := by
        calc
          j.val < n := hjlt
          _ = ⌊2 * T * (T * R) ^ 125⌋₊ + 1 := hn
      omega
    let j₀ : linftyGridIndex T R := ⟨j.val, by
      change j.val < ⌊2 * T * (T * R) ^ 125⌋₊ + 1
      exact Nat.lt_succ_of_le hjval
    ⟩
    have hEq : τ j = linftyGridTime T R j₀ := by rfl
    rw [hEq]
    exact linftyGrid_time_mem T R hT hR j₀
  have hcover : ∀ t ∈ Set.Icc (-T) T, ∃ j : J, |t - τ j| ≤ δ := by
    intro t ht
    obtain ⟨j₀, hj⟩ := linftyGrid_cover T R t hT hR ht
    have hjbound : j₀.val < n := by rw [hn]; exact j₀.isLt
    let j : J := ⟨j₀.val, hjbound⟩
    refine ⟨j, ?_⟩
    have hEq : τ j = linftyGridTime T R j₀ := by rfl
    rw [hEq]
    simpa [S, hδeq] using hj
  have hcardVal : (Fintype.card J : ℝ) =
      (⌊2 * T * S ^ 125⌋₊ : ℝ) + 1 := by
    have hcardEq : Fintype.card J = ⌊2 * T * S ^ 125⌋₊ + 1 := by
      rw [Fintype.card_fin, hn]
    rw [hcardEq]
    norm_num [S]
  have hsumPos : 0 < T + R := by linarith
  have hlogCard : Real.log (Fintype.card J : ℝ) ≤ 3 + 251 * Real.log (T + R) := by
    have hcardEq : Fintype.card J = Fintype.card (linftyGridIndex T R) := by
      rw [Fintype.card_fin, hn, linftyGrid_card_eq]
    rw [hcardEq]
    exact linftyGrid_card_log T R hT hR
  have hlogLower : 1 ≤ Real.log (T + R) := by
    apply (Real.le_log_iff_exp_le hsumPos).2
    have hsum3 : 3 ≤ T + R := by linarith
    exact le_trans Real.exp_one_lt_three.le hsum3
  have hlogTR : Real.log (T + R) ≤ T + R := by
    have hh := Real.log_le_sub_one_of_pos hsumPos
    calc
      Real.log (T + R) ≤ T + R - 1 := hh
      _ ≤ T + R := by linarith
  have hTRsum : T + R ≤ 2 * S := by
    have hTRT : T ≤ S := by
      have hh : 0 ≤ T * (R - 1) := mul_nonneg (by linarith) (by linarith)
      dsimp [S]
      nlinarith only [hh]
    have hTRR : R ≤ S := by
      have hh : 0 ≤ R * (T - 1) := mul_nonneg (by linarith) (by linarith)
      dsimp [S]
      nlinarith only [hh]
    linarith only [hTRT, hTRR]
  have hlogsum : 1 ≤ Real.log (T + R) := hlogLower
  let z := Real.log (T + R) + lam
  have hz1 : 1 ≤ z := by dsimp [z]; linarith
  have hgridArg : Real.log R + 1 + g⁻¹ * Real.log (Fintype.card J : ℝ) + lam ≤ K * z := by
    have hlogR : Real.log R ≤ Real.log (T + R) :=
      Real.log_le_log (by linarith) (by linarith)
    have hterm : g⁻¹ * Real.log (Fintype.card J : ℝ) ≤ (254 / g) * z := by
      rw [inv_eq_one_div]
      have hbasic : 3 + 251 * Real.log (T + R) ≤ 254 * z := by
        dsimp [z]
        nlinarith only [hlogsum, hlam]
      calc
        (1 / g) * Real.log (Fintype.card J : ℝ) ≤ (1 / g) * (3 + 251 * Real.log (T + R)) :=
          mul_le_mul_of_nonneg_left hlogCard (by positivity)
        _ = (3 + 251 * Real.log (T + R)) / g := by ring
        _ ≤ (254 * z) / g := div_le_div_of_nonneg_right hbasic hg.le
        _ = (254 / g) * z := by field_simp
    dsimp [K, z]
    linarith only [hlogR, hlogsum, hz1, hterm]
  have hqPos : 0 < 1 / q := by positivity
  have hgridPow : (Real.log R + 1 + g⁻¹ * Real.log (Fintype.card J : ℝ) + lam) ^ (1 / q) ≤
      K ^ (1 / q) * z ^ (1 / q) := by
    have harg0 : 0 ≤ Real.log R + 1 + g⁻¹ * Real.log (Fintype.card J : ℝ) + lam := by
      have hlogR0 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
      have hcardOne : 1 ≤ (Fintype.card J : ℝ) := by
        rw [hcardVal]
        have hfloorNonneg : 0 ≤ (⌊2 * T * S ^ 125⌋₊ : ℝ) := Nat.cast_nonneg _
        linarith
      have hcardlog : 0 ≤ Real.log (Fintype.card J : ℝ) := Real.log_nonneg hcardOne
      positivity
    calc
      _ ≤ (K * z) ^ (1 / q) := Real.rpow_le_rpow harg0 hgridArg hqPos.le
      _ = K ^ (1 / q) * z ^ (1 / q) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ K) (by positivity : 0 ≤ z)]
  let X : J → C(ℝ, ℂ) → ℝ := fun j φ ↦
    ‖((Φ φ).curry (τ j)).restrict (Set.Icc (-R) R)‖ / G
  have hXnonneg (j : J) (φ : C(ℝ, ℂ)) : 0 ≤ X j φ := by
    dsimp [X]
    positivity
  have hnormEq (j : J) (φ : C(ℝ, ℂ)) :
      holderNorm 0 (Set.Icc (-R) R) ((Φ φ).curry (τ j)) =
        ENNReal.ofReal (G * X j φ) := by
    rw [holderNorm_eq_restrict_norm]
    congr 1
    dsimp [X]
    field_simp
  have hinput (v : ℝ) (hv : 0 ≤ v) (j : J) :
      gibbs p L {φ | (Real.log R + 1 + v) ^ (1 / q) ≤ |X j φ|} ≤
        ENNReal.ofReal (B * Real.exp (-g * v)) := by
    simpa [B] using linfty_fixed_time_input p L R G g q hR hL hG hexp hgibbs Φ hΦ
      (τ j) (X j) (fun φ ↦ hXnonneg j φ) (fun φ ↦ hnormEq j φ) v hv
  have hmaxTail :
      gibbs p L {φ | (Real.log R + 1 + g⁻¹ * Real.log (Fintype.card J : ℝ) + lam) ^
          (1 / q) ≤ ⨆ j : J, |X j φ|} ≤ ENNReal.ofReal (B * Real.exp (-g * lam)) :=
    linfty_maximum_tail (gibbs p L) X (Real.log R + 1) B g q
      (by have hlogR0 := Real.log_nonneg (by linarith : 1 ≤ R); linarith) hB hg hq
      hinput lam hlam
  let Agrid : Set C(ℝ, ℂ) := {φ | ENNReal.ofReal (Cg * z ^ (1 / q)) <
    ⨆ j : J, holderNorm 0 (Set.Icc (-R) R) ((Φ φ).curry (τ j))}
  let Amax : Set C(ℝ, ℂ) := {φ |
    (Real.log R + 1 + g⁻¹ * Real.log (Fintype.card J : ℝ) + lam) ^ (1 / q) ≤
      ⨆ j : J, |X j φ|}
  have hgridSubset : Agrid ⊆ Amax := by
    intro φ hφ
    by_contra hnot
    have hsup : (⨆ j : J, |X j φ|) <
        (Real.log R + 1 + g⁻¹ * Real.log (Fintype.card J : ℝ) + lam) ^ (1 / q) :=
      lt_of_not_ge hnot
    have hgridBound (j : J) :
        holderNorm 0 (Set.Icc (-R) R) ((Φ φ).curry (τ j)) ≤
          ENNReal.ofReal (Cg * z ^ (1 / q)) := by
      rw [hnormEq]
      apply ENNReal.ofReal_le_ofReal
      have hXrange : BddAbove (Set.range (fun k : J => |X k φ|)) :=
        (Set.finite_range _).bddAbove
      have hXle : |X j φ| ≤ ⨆ k : J, |X k φ| := le_ciSup hXrange j
      have hbase : X j φ <
          (Real.log R + 1 + g⁻¹ * Real.log (Fintype.card J : ℝ) + lam) ^ (1 / q) := by
        have habs := hXle.trans_lt hsup
        simpa [abs_of_nonneg (hXnonneg j φ)] using habs
      have hgrid := hgridPow
      dsimp [z, Cg] at hgrid ⊢
      calc
        G * X j φ ≤ G *
            (Real.log R + 1 + g⁻¹ * Real.log (Fintype.card J : ℝ) + lam) ^ (1 / q) :=
          mul_le_mul_of_nonneg_left (le_of_lt hbase) hG.le
        _ ≤ G * (K ^ (1 / q) *
            (Real.log (T + R) + lam) ^ (1 / q)) := mul_le_mul_of_nonneg_left hgrid hG.le
        _ = G * K ^ (1 / q) * z ^ (1 / q) := by ring
    have hsupGrid :
        (⨆ j : J, holderNorm 0 (Set.Icc (-R) R) ((Φ φ).curry (τ j))) ≤
          ENNReal.ofReal (Cg * z ^ (1 / q)) := iSup_le hgridBound
    exact (not_lt_of_ge hsupGrid) hφ
  let Aholder : Set C(ℝ, ℂ) := {φ | ENNReal.ofReal (H * z ^ 2) <
    mixedHolderNorm (1 / 5) 0 (Set.Icc (-T) T) (Set.Icc (-R) R) (Φ φ)}
  have hholderTail : gibbs p L Aholder ≤
      ENNReal.ofReal (H * Real.exp (-hHrate * lam)) := by
    simpa [Aholder, z] using hHtail L hL Φ hΦ T hT R hR lam hlam
  have hgridRelation : ∀ φ : C(ℝ, ℂ),
      spaceTimeHolderNorm 0 T (Set.Icc (-R) R) (Φ φ) ≤
        (⨆ j : J, holderNorm 0 (Set.Icc (-R) R) ((Φ φ).curry (τ j))) +
          ENNReal.ofReal (δ ^ (1 / 5 : ℝ)) *
            mixedHolderNorm (1 / 5) 0 (Set.Icc (-T) T) (Set.Icc (-R) R) (Φ φ) := by
    intro φ
    exact spaceTimeHolderNorm_le_grid_add T R δ J τ hδ1 hτmem hcover (Φ φ)
  let Aevent : Set C(ℝ, ℂ) := {φ | ENNReal.ofReal (C * z ^ (1 / q) +
      C * S ^ (-20 : ℝ) * lam ^ 2) <
        spaceTimeHolderNorm 0 T (Set.Icc (-R) R) (Φ φ)}
  by_cases hlam1 : 1 ≤ lam
  · have hlogline : z ≤ 3 * S * lam := by
      dsimp [z]
      calc
        Real.log (T + R) + lam ≤ T + R + lam := by linarith [hlogTR]
        _ ≤ 2 * S + lam := by linarith [hTRsum]
        _ ≤ 3 * S * lam := by
          have h1 : S ≤ S * lam := le_mul_of_one_le_right (by linarith only [hS]) hlam1
          have h2 : lam ≤ S * lam := le_mul_of_one_le_left (by linarith only [hlam]) hS
          linarith only [h1, h2]
    have hS2le5 : S ^ (2 : ℝ) ≤ S ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hS (by norm_num)
    have hS2Nat : S ^ (2 : ℝ) = S ^ 2 := Real.rpow_natCast S 2
    have hzsq : z ^ 2 ≤ 9 * S ^ (5 : ℝ) * lam ^ 2 := by
      calc
        z ^ 2 ≤ (3 * S * lam) ^ 2 := pow_le_pow_left₀ (by linarith only [hz1]) hlogline 2
        _ = 9 * S ^ 2 * lam ^ 2 := by ring
        _ = 9 * S ^ (2 : ℝ) * lam ^ 2 := by rw [hS2Nat]
        _ ≤ 9 * S ^ (5 : ℝ) * lam ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hS2le5 (by positivity)) (sq_nonneg lam)
    have herrorReal : δ ^ (1 / 5 : ℝ) * (H * z ^ 2) ≤
        9 * H * S ^ (-20 : ℝ) * lam ^ 2 := by
      rw [hdeltaPow]
      calc
        S ^ (-25 : ℝ) * (H * z ^ 2) ≤
            S ^ (-25 : ℝ) * (H * (9 * S ^ (5 : ℝ) * lam ^ 2)) := by gcongr
        _ = 9 * H * S ^ (-20 : ℝ) * lam ^ 2 := by
          have hpow : S ^ (-25 : ℝ) * S ^ (5 : ℝ) = S ^ (-20 : ℝ) := by
            rw [← Real.rpow_add (by positivity : 0 < S)]
            norm_num
          calc
            S ^ (-25 : ℝ) * (H * (9 * S ^ (5 : ℝ) * lam ^ 2)) =
                (9 * H) * (S ^ (-25 : ℝ) * S ^ (5 : ℝ)) * lam ^ 2 := by ring
            _ = 9 * H * S ^ (-20 : ℝ) * lam ^ 2 := by rw [hpow]
    have herrorBound (φ : C(ℝ, ℂ))
        (hφ : φ ∉ Aholder) :
        ENNReal.ofReal (δ ^ (1 / 5 : ℝ)) *
            mixedHolderNorm (1 / 5) 0 (Set.Icc (-T) T) (Set.Icc (-R) R) (Φ φ) ≤
          ENNReal.ofReal (C * S ^ (-20 : ℝ) * lam ^ 2) := by
      have hHbound : mixedHolderNorm (1 / 5) 0 (Set.Icc (-T) T) (Set.Icc (-R) R)
          (Φ φ) ≤ ENNReal.ofReal (H * z ^ 2) := le_of_not_gt hφ
      calc
        _ ≤ ENNReal.ofReal (δ ^ (1 / 5 : ℝ)) * ENNReal.ofReal (H * z ^ 2) := by gcongr
        _ = ENNReal.ofReal (δ ^ (1 / 5 : ℝ) * (H * z ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (C * S ^ (-20 : ℝ) * lam ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          calc
            δ ^ (1 / 5 : ℝ) * (H * z ^ 2) ≤ 9 * H * S ^ (-20 : ℝ) * lam ^ 2 :=
              herrorReal
            _ ≤ C * S ^ (-20 : ℝ) * lam ^ 2 := by
              have hcoeff : 9 * H ≤ C := by
                dsimp [C]
                exact le_trans (le_max_right _ _) (le_max_of_le_left (le_max_left _ _))
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoeff
                  (Real.rpow_nonneg (by positivity : 0 ≤ S) _)) (sq_nonneg lam)
    have hsubset : Aevent ⊆ Agrid ∪ Aholder := by
      intro φ hφ
      by_contra hnot
      have hnotGrid : φ ∉ Agrid := by
        intro hmem
        exact hnot (Or.inl hmem)
      have hnotHolder : φ ∉ Aholder := by
        intro hmem
        exact hnot (Or.inr hmem)
      have hgridBound :
          (⨆ j : J, holderNorm 0 (Set.Icc (-R) R) ((Φ φ).curry (τ j))) ≤
            ENNReal.ofReal (Cg * z ^ (1 / q)) := le_of_not_gt hnotGrid
      have hupper := hgridRelation φ
      have hsum : ENNReal.ofReal (Cg * z ^ (1 / q)) +
          ENNReal.ofReal (C * S ^ (-20 : ℝ) * lam ^ 2) ≤
            ENNReal.ofReal (C * z ^ (1 / q) + C * S ^ (-20 : ℝ) * lam ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        gcongr
      have hbound : spaceTimeHolderNorm 0 T (Set.Icc (-R) R) (Φ φ) ≤
          ENNReal.ofReal (C * z ^ (1 / q) + C * S ^ (-20 : ℝ) * lam ^ 2) := by
        calc
          _ ≤ (⨆ j : J, holderNorm 0 (Set.Icc (-R) R) ((Φ φ).curry (τ j))) +
              ENNReal.ofReal (δ ^ (1 / 5 : ℝ)) *
                mixedHolderNorm (1 / 5) 0 (Set.Icc (-T) T) (Set.Icc (-R) R) (Φ φ) :=
            hupper
          _ ≤ _ := by
            apply add_le_add hgridBound (herrorBound φ hnotHolder)
          _ ≤ _ := hsum
      exact (not_lt_of_ge hbound) hφ
    have hmeasure : gibbs p L Aevent ≤
        ENNReal.ofReal (B * Real.exp (-g * lam)) +
        ENNReal.ofReal (H * Real.exp (-hHrate * lam)) := by
      calc
        gibbs p L Aevent ≤ gibbs p L (Agrid ∪ Aholder) := measure_mono hsubset
        _ ≤ gibbs p L Agrid + gibbs p L Aholder := measure_union_le _ _
        _ ≤ _ := add_le_add (measure_mono hgridSubset |> fun h ↦ h.trans hmaxTail)
          hholderTail
    have hdecayGrid : B * Real.exp (-g * lam) ≤ B * Real.exp (-c * lam) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hB)
      apply Real.exp_le_exp.mpr
      dsimp [c]
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left g hHrate)) (le_of_lt hlam)
    have hdecayHolder : H * Real.exp (-hHrate * lam) ≤ H * Real.exp (-c * lam) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith [hHbound])
      apply Real.exp_le_exp.mpr
      dsimp [c]
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_right g hHrate)) (le_of_lt hlam)
    have hfinal : gibbs p L Aevent ≤ ENNReal.ofReal (C * Real.exp (-c * lam)) := by
      calc
        gibbs p L Aevent ≤ ENNReal.ofReal (B * Real.exp (-g * lam)) +
          ENNReal.ofReal (H * Real.exp (-hHrate * lam)) := hmeasure
        _ ≤ ENNReal.ofReal (B * Real.exp (-c * lam)) +
          ENNReal.ofReal (H * Real.exp (-c * lam)) := by
          gcongr
        _ = ENNReal.ofReal ((B + H) * Real.exp (-c * lam)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
        _ ≤ ENNReal.ofReal (C * Real.exp (-c * lam)) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right hCB (Real.exp_nonneg _)
    simpa [Aevent, hexp, z] using hfinal
  · have hlarge : 1 ≤ C * Real.exp (-c * lam) := by
      have hlamlt1 : lam < 1 := lt_of_not_ge hlam1
      have hexp : 1 ≤ Real.exp (c * (1 - lam)) := by
        apply (Real.one_le_exp_iff).2
        exact mul_nonneg (le_of_lt hc) (by linarith)
      calc
        1 ≤ Real.exp (c * (1 - lam)) := hexp
        _ = Real.exp c * Real.exp (-c * lam) := by
          rw [← Real.exp_add]
          congr 1
          ring
        _ ≤ C * Real.exp (-c * lam) :=
          mul_le_mul_of_nonneg_right hCexp (Real.exp_nonneg _)
    have hsmall : gibbs p L Aevent ≤ ENNReal.ofReal (C * Real.exp (-c * lam)) := by
      calc
        gibbs p L Aevent ≤ 1 := linfty_measure_le_one (gibbs p L) Aevent
        _ = ENNReal.ofReal 1 := by norm_num
        _ ≤ ENNReal.ofReal (C * Real.exp (-c * lam)) := ENNReal.ofReal_le_ofReal hlarge
    simpa [Aevent, hexp, z] using hsmall

end InfiniteVolume

end
