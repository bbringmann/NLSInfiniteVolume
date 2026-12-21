module

public import InfiniteVolume.Measure.Moments
public import InfiniteVolume.LittlewoodPaley.Norms
public import InfiniteVolume.Frozen.Gibbs.Characterization
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Gibbs tail for the weighted global `L¹` norm

The crude weighted bound `measure:cor-crude`, proved by a countable union bound over unit windows.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private noncomputable def windowWeightTwo (j : ℤ) : ℝ := (jp (j : ℝ))⁻¹ ^ 2

private noncomputable def windowWeightEight (j : ℤ) : ℝ := (jp (j : ℝ))⁻¹ ^ 8

private noncomputable def window (j : ℤ) : Set ℝ :=
  Set.Icc ((j : ℝ) - 1) ((j : ℝ) + 1)

private noncomputable def windowLpNorm (p : ℝ) (j : ℤ) (φ : C(ℝ, ℂ)) : ℝ≥0∞ :=
  eLpNorm (⇑φ) (ENNReal.ofReal (p + 1)) (volume.restrict (window j))

private noncomputable def weightedWindowSup (p : ℝ) (φ : C(ℝ, ℂ)) : ℝ≥0∞ :=
  ⨆ j : ℤ, ENNReal.ofReal (windowWeightTwo j) * windowLpNorm p j φ

private noncomputable def windowRealNorm (p : ℝ) (j : ℤ) (φ : C(ℝ, ℂ)) : ℝ :=
  (∫ x in ((j : ℝ) - 1)..((j : ℝ) + 1), ‖φ x‖ ^ (p + 1)) ^ (1 / (p + 1))

private lemma jp_pos (x : ℝ) : 0 < jp x := by
  unfold jp
  positivity

private lemma jp_sq (x : ℝ) : jp x ^ 2 = 1 + x ^ 2 := by
  unfold jp
  rw [Real.sq_sqrt]
  positivity

private lemma jp_abs_le (x : ℝ) : |x| ≤ jp x := by
  unfold jp
  apply (Real.le_sqrt (abs_nonneg x) (by positivity)).2
  nlinarith [sq_abs x]

private lemma summable_windowWeightEight :
    Summable (fun j : ℤ => windowWeightEight j) := by
  have hseries : Summable (fun j : ℤ => 1 / |(j : ℝ)| ^ 8) := by
    simpa [Real.rpow_neg, Real.rpow_natCast, one_div] using
      Real.summable_abs_int_rpow (by norm_num : 1 < (8 : ℝ))
  have hdelta : Summable (fun j : ℤ => if j = 0 then (1 : ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro j hj
    have hj' : j ≠ 0 := by simpa using hj
    simp [hj']
  have hmajor : Summable (fun j : ℤ => 1 / |(j : ℝ)| ^ 8 + if j = 0 then (1 : ℝ) else 0) :=
    hseries.add hdelta
  apply Summable.of_nonneg_of_le (fun j => by
    unfold windowWeightEight
    positivity) ?_ hmajor
  intro j
  by_cases hj : j = 0
  · subst j
    simp [windowWeightEight, jp]
  · have habs : 1 ≤ |(j : ℝ)| := by
      have hpos : 0 < |j| := abs_pos.mpr hj
      have h : (1 : ℤ) ≤ |j| := Int.one_le_abs hj
      exact_mod_cast h
    have hrec : 1 / jp (j : ℝ) ≤ 1 / |(j : ℝ)| :=
      one_div_le_one_div_of_le (by linarith [habs]) (jp_abs_le _)
    have hrec' : (jp (j : ℝ))⁻¹ ≤ |(j : ℝ)|⁻¹ := by
      simpa only [one_div] using hrec
    have hpow := pow_le_pow_left₀
      (inv_nonneg.mpr (le_of_lt (jp_pos (j : ℝ)))) hrec' 8
    have htarget : (jp (j : ℝ))⁻¹ ^ 8 ≤ 1 / |(j : ℝ)| ^ 8 := by
      simpa only [one_div, inv_pow] using hpow
    simpa [windowWeightEight, hj] using htarget

private lemma summable_exp_neg_abs_int :
    Summable (fun j : ℤ => Real.exp (-|(j : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using Real.summable_exp_neg_nat

private lemma jp_le_two_mul_of_dist_le_one {x y : ℝ} (hxy : |x - y| ≤ 1) :
    jp y ≤ 2 * jp x := by
  have hxy' : (x - y) ^ 2 ≤ 1 := by
    have h := abs_le.mp hxy
    nlinarith
  have hbase : 1 + y ^ 2 ≤ (2 * jp x) ^ 2 := by
    rw [mul_pow, jp_sq]
    nlinarith [sq_nonneg (x - y)]
  unfold jp
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · exact hbase

private lemma inv_pow_ten_le_of_mem_window (j : ℤ) {x : ℝ} (hx : x ∈ window j) :
    (jp x)⁻¹ ^ 10 ≤ 2 ^ 10 * (jp (j : ℝ))⁻¹ ^ 10 := by
  have hdist : |x - (j : ℝ)| ≤ 1 := by
    rcases hx with ⟨hxlo, hxhi⟩
    rw [abs_le]
    constructor <;> linarith
  have hjp : jp (j : ℝ) ≤ 2 * jp x := jp_le_two_mul_of_dist_le_one hdist
  have hrec : (jp x)⁻¹ ≤ 2 * (jp (j : ℝ))⁻¹ := by
    have h := one_div_le_one_div_of_le (jp_pos (j : ℝ)) hjp
    calc
      (jp x)⁻¹ = 2 * (1 / (2 * jp x)) := by field_simp [ne_of_gt (jp_pos x)]
      _ ≤ 2 * (1 / jp (j : ℝ)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 2 * (jp (j : ℝ))⁻¹ := by rw [one_div]
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt (jp_pos x))) hrec 10
  simpa [mul_pow] using hpow

private lemma lintegral_norm_window_le_two_mul (p : ℝ) (hp : 1 < p)
    (φ : C(ℝ, ℂ)) (j : ℤ) :
    (∫⁻ x in window j, ‖φ x‖ₑ) ≤ 2 * windowLpNorm p j φ := by
  let q : ℝ := p + 1
  let μ : Measure ℝ := volume.restrict (window j)
  have hq : 1 < q := by dsimp [q]; linarith
  have hqpos : 0 < q := by linarith
  have hmeas : AEStronglyMeasurable (⇑φ) μ := φ.continuous.aestronglyMeasurable.restrict
  have hμ : μ Set.univ = 2 := by
    dsimp [μ, window]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := (1 : ℝ≥0∞)) (q := ENNReal.ofReal q)
    ((ENNReal.one_le_ofReal).2 (by linarith)) hmeas
  have hexp : 1 - 1 / q ≤ 1 := by
    have hqinv : 0 ≤ 1 / q := one_div_nonneg.mpr hqpos.le
    linarith
  have hfactor : (2 : ℝ≥0∞) ^ (1 - 1 / q) ≤ 2 := by
    calc
      (2 : ℝ≥0∞) ^ (1 - 1 / q) ≤ (2 : ℝ≥0∞) ^ 1 :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 2 := by simp
  have hqnorm : ENNReal.ofReal q ≠ 0 := by positivity
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    (∫⁻ x in window j, ‖φ x‖ₑ) = eLpNorm (⇑φ) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm hmeas]
    _ ≤ eLpNorm (⇑φ) (ENNReal.ofReal q) μ * μ Set.univ ^
          (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal) := hcomp
    _ = eLpNorm (⇑φ) (ENNReal.ofReal q) μ * (2 : ℝ≥0∞) ^ (1 - 1 / q) := by
      rw [hμ]
      simp [ENNReal.toReal_ofReal hqpos.le]
    _ ≤ 2 * eLpNorm (⇑φ) (ENNReal.ofReal q) μ := by
      calc
        eLpNorm (⇑φ) (ENNReal.ofReal q) μ * (2 : ℝ≥0∞) ^ (1 - 1 / q) ≤
            eLpNorm (⇑φ) (ENNReal.ofReal q) μ * 2 :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
        _ = 2 * eLpNorm (⇑φ) (ENNReal.ofReal q) μ := by ac_rfl
    _ = 2 * windowLpNorm p j φ := by rfl

private lemma weightedL1_le_weightedWindowSup (p : ℝ) (hp : 1 < p)
    (φ : C(ℝ, ℂ)) :
    weightedL1 10 (⇑φ) ≤
      ENNReal.ofReal (2 ^ 11 * (∑' j : ℤ, windowWeightEight j)) * weightedWindowSup p φ := by
  let A : ℝ := ∑' j : ℤ, windowWeightEight j
  have hA : Summable (fun j : ℤ => windowWeightEight j) := summable_windowWeightEight
  have hA_nonneg : ∀ j : ℤ, 0 ≤ windowWeightEight j := fun j => by
    unfold windowWeightEight
    positivity
  have hcover : (⋃ j : ℤ, window j) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ]
    constructor
    · intro _
      trivial
    · intro _
      refine ⟨⌊x⌋, ?_⟩
      have hfloor : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
      have hceil : x < (⌊x⌋ : ℤ) + 1 := Int.lt_floor_add_one x
      dsimp [window]
      constructor <;> linarith
  have hlocal (j : ℤ) :
      (∫⁻ x in window j, ENNReal.ofReal (jp x ^ (-10 : ℝ)) * ‖φ x‖ₑ) ≤
        ENNReal.ofReal (2 ^ 11 * windowWeightEight j) *
          (ENNReal.ofReal (windowWeightTwo j) * windowLpNorm p j φ) := by
    let q : ℝ := p + 1
    let μ : Measure ℝ := volume.restrict (window j)
    have hqpos : 0 < q := by dsimp [q]; linarith
    have hweight (x : ℝ) (hx : x ∈ window j) :
        jp x ^ (-10 : ℝ) ≤ 2 ^ 10 * (jp (j : ℝ)) ^ (-10 : ℝ) := by
      have h := inv_pow_ten_le_of_mem_window j hx
      simpa [Real.rpow_neg (le_of_lt (jp_pos _)), Real.rpow_natCast, inv_pow] using h
    have hpoint (x : ℝ) (hx : x ∈ window j) :
        ENNReal.ofReal (jp x ^ (-10 : ℝ)) * ‖φ x‖ₑ ≤
          ENNReal.ofReal (2 ^ 10 * (jp (j : ℝ)) ^ (-10 : ℝ)) * ‖φ x‖ₑ := by
      gcongr
      exact hweight x hx
    have hL1 : (∫⁻ x in window j, ‖φ x‖ₑ) ≤ 2 * windowLpNorm p j φ := by
      simpa [μ, q] using lintegral_norm_window_le_two_mul p hp φ j
    calc
      (∫⁻ x in window j, ENNReal.ofReal (jp x ^ (-10 : ℝ)) * ‖φ x‖ₑ) ≤
          ∫⁻ x in window j,
            ENNReal.ofReal (2 ^ 10 * (jp (j : ℝ)) ^ (-10 : ℝ)) * ‖φ x‖ₑ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact hpoint x hx
      _ = ENNReal.ofReal (2 ^ 10 * (jp (j : ℝ)) ^ (-10 : ℝ)) *
          ∫⁻ x in window j, ‖φ x‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 ^ 10 * (jp (j : ℝ)) ^ (-10 : ℝ)) *
          (2 * windowLpNorm p j φ) :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = ENNReal.ofReal (2 ^ 11 * windowWeightEight j) *
          (ENNReal.ofReal (windowWeightTwo j) * windowLpNorm p j φ) := by
        have hcoeff :
            ENNReal.ofReal (2 ^ 10 * (jp (j : ℝ)) ^ (-10 : ℝ)) * 2 =
              ENNReal.ofReal (2 ^ 11 * windowWeightEight j) *
                ENNReal.ofReal (windowWeightTwo j) := by
          calc
            ENNReal.ofReal (2 ^ 10 * (jp (j : ℝ)) ^ (-10 : ℝ)) * 2 =
                ENNReal.ofReal (2 ^ 10 * (jp (j : ℝ)) ^ (-10 : ℝ)) * ENNReal.ofReal 2 := by norm_num
            _ = ENNReal.ofReal ((2 ^ 10 * (jp (j : ℝ)) ^ (-10 : ℝ)) * 2) :=
              (ENNReal.ofReal_mul (by positivity [jp_pos (j : ℝ)] :
                0 ≤ 2 ^ 10 * (jp (j : ℝ)) ^ (-10 : ℝ))).symm
            _ = ENNReal.ofReal (2 ^ 11 * windowWeightEight j * windowWeightTwo j) := by
              congr 1
              dsimp [windowWeightTwo, windowWeightEight]
              have hpow10 : (jp (j : ℝ)) ^ (-10 : ℝ) = (jp (j : ℝ))⁻¹ ^ 10 := by
                calc
                  (jp (j : ℝ)) ^ (-10 : ℝ) =
                      ((jp (j : ℝ)) ^ (10 : ℝ))⁻¹ :=
                    Real.rpow_neg (le_of_lt (jp_pos (j : ℝ))) 10
                  _ = ((jp (j : ℝ)) ^ (10 : ℕ))⁻¹ := by
                    congr 1
                    exact Real.rpow_natCast (jp (j : ℝ)) 10
                  _ = (jp (j : ℝ))⁻¹ ^ 10 := (inv_pow _ _).symm
              rw [hpow10]
              ring
            _ = ENNReal.ofReal (2 ^ 11 * windowWeightEight j) *
                  ENNReal.ofReal (windowWeightTwo j) := by
              rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (hA_nonneg j))]
        calc
          ENNReal.ofReal (2 ^ 10 * (jp (j : ℝ)) ^ (-10 : ℝ)) *
              (2 * windowLpNorm p j φ) =
              (ENNReal.ofReal (2 ^ 10 * (jp (j : ℝ)) ^ (-10 : ℝ)) * 2) *
                windowLpNorm p j φ := by ac_rfl
          _ = (ENNReal.ofReal (2 ^ 11 * windowWeightEight j) *
                ENNReal.ofReal (windowWeightTwo j)) * windowLpNorm p j φ := by rw [hcoeff]
          _ = ENNReal.ofReal (2 ^ 11 * windowWeightEight j) *
                (ENNReal.ofReal (windowWeightTwo j) * windowLpNorm p j φ) := by ac_rfl
  have hsum_local :
      (∑' j : ℤ,
        ENNReal.ofReal (2 ^ 11 * windowWeightEight j) *
          (ENNReal.ofReal (windowWeightTwo j) * windowLpNorm p j φ)) ≤
        ENNReal.ofReal (2 ^ 11 * A) * weightedWindowSup p φ := by
    calc
      ∑' j : ℤ,
          ENNReal.ofReal (2 ^ 11 * windowWeightEight j) *
            (ENNReal.ofReal (windowWeightTwo j) * windowLpNorm p j φ) ≤
        ∑' j : ℤ, ENNReal.ofReal (2 ^ 11 * windowWeightEight j) * weightedWindowSup p φ :=
          tsum_le_tsum (fun j => by
            gcongr
            exact le_iSup (fun j : ℤ =>
              ENNReal.ofReal (windowWeightTwo j) * windowLpNorm p j φ) j)
      _ = ENNReal.ofReal (2 ^ 11 * A) * weightedWindowSup p φ := by
        rw [ENNReal.tsum_mul_right]
        congr 1
        calc
          (∑' j : ℤ, ENNReal.ofReal (2 ^ 11 * windowWeightEight j)) =
              ∑' j : ℤ, ENNReal.ofReal (2 ^ 11) * ENNReal.ofReal (windowWeightEight j) := by
            congr 1
            funext j
            exact ENNReal.ofReal_mul (by positivity : 0 ≤ (2 ^ 11 : ℝ))
          _ = ENNReal.ofReal (2 ^ 11) * ∑' j : ℤ, ENNReal.ofReal (windowWeightEight j) :=
            ENNReal.tsum_mul_left
          _ = ENNReal.ofReal (2 ^ 11) * ENNReal.ofReal (∑' j : ℤ, windowWeightEight j) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg hA_nonneg hA]
          _ = ENNReal.ofReal (2 ^ 11 * A) := by
            dsimp [A]
            exact (ENNReal.ofReal_mul (by positivity : 0 ≤ (2 ^ 11 : ℝ))).symm
  calc
        weightedL1 10 (⇑φ) =
        ∫⁻ x in ⋃ j : ℤ, window j, ENNReal.ofReal (jp x ^ (-10 : ℝ)) * ‖φ x‖ₑ := by
          rw [weightedL1, hcover]
          simp
    _ ≤ ∑' j : ℤ, ∫⁻ x in window j, ENNReal.ofReal (jp x ^ (-10 : ℝ)) * ‖φ x‖ₑ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℤ,
          ENNReal.ofReal (2 ^ 11 * windowWeightEight j) *
            (ENNReal.ofReal (windowWeightTwo j) * windowLpNorm p j φ) :=
      tsum_le_tsum hlocal
    _ ≤ ENNReal.ofReal (2 ^ 11 * A) * weightedWindowSup p φ := hsum_local
    _ = ENNReal.ofReal (2 ^ 11 * (∑' j : ℤ, windowWeightEight j)) * weightedWindowSup p φ := by
      rfl

/-- The weighted global `L¹` norm has an exponential Gibbs tail, uniformly for `L ≥ 10`.
This is `measure:cor-crude`, using a countable union over unit windows. -/
theorem gibbs_weightedL1_tail (p : ℝ) (hp : 1 < p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℝ, 10 ≤ L → ∀ t : ℝ, 0 < t →
      gibbs p L {φ | ENNReal.ofReal (C * t ^ (1 / (p + 1))) < weightedL1 10 φ} ≤
        ENNReal.ofReal (C * Real.exp (-c * t)) := by
  obtain ⟨β, Cw, hβ, hCw, hwindow⟩ := gibbs_window_tail p hp
  let q : ℝ := p + 1
  let b : ℝ := β ^ (-1 / q)
  let A : ℝ := ∑' j : ℤ, windowWeightEight j
  let K : ℝ := 2 ^ 11 * A
  let S : ℝ := ∑' j : ℤ, Real.exp (-|(j : ℝ)|)
  let C : ℝ := K * b + Cw * S + 2
  have hq : 1 < q := by dsimp [q]; linarith
  have hqpos : 0 < q := by linarith
  have hβpow : 0 < b := by dsimp [b]; positivity
  have hA_summable : Summable (fun j : ℤ => windowWeightEight j) :=
    summable_windowWeightEight
  have hA_terms : ∀ j : ℤ, 0 ≤ windowWeightEight j := by
    intro j
    unfold windowWeightEight
    positivity
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact tsum_nonneg hA_terms
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  have hS_summable : Summable (fun j : ℤ => Real.exp (-|(j : ℝ)|)) :=
    summable_exp_neg_abs_int
  have hS_terms : ∀ j : ℤ, 0 ≤ Real.exp (-|(j : ℝ)|) := by
    intro j
    positivity
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact tsum_nonneg hS_terms
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hClarge : K * b ≤ C := by
    dsimp [C]
    have hrest : 0 ≤ Cw * S + 2 := by positivity
    linarith
  have hCsum : Cw * S ≤ C := by
    dsimp [C]
    have hrest : 0 ≤ K * b + 2 := by positivity
    linarith
  have hCtwo : 2 ≤ C := by
    dsimp [C]
    have hrest : 0 ≤ K * b + Cw * S := by positivity
    linarith
  refine ⟨C, 1 / 2, hCpos, by norm_num, ?_⟩
  intro L hL t ht
  let E : ℤ → Set C(ℝ, ℂ) := fun j =>
    {φ | b * (t * jp (j : ℝ) ^ (2 * q)) ^ (1 / q) ≤ windowRealNorm p j φ}
  have hthreshold (j : ℤ) :
      b * (t * jp (j : ℝ) ^ (2 * q)) ^ (1 / q) =
        b * t ^ (1 / q) * jp (j : ℝ) ^ 2 := by
    have hpow : (jp (j : ℝ) ^ (2 * q)) ^ (1 / q) = jp (j : ℝ) ^ 2 := by
      calc
        (jp (j : ℝ) ^ (2 * q)) ^ (1 / q) =
            jp (j : ℝ) ^ ((2 * q) * (1 / q)) :=
          (Real.rpow_mul (le_of_lt (jp_pos _)) (2 * q) (1 / q)).symm
        _ = jp (j : ℝ) ^ (2 : ℝ) := by
          congr 1
          field_simp [ne_of_gt hqpos]
        _ = jp (j : ℝ) ^ 2 := Real.rpow_natCast _ 2
    calc
      b * (t * jp (j : ℝ) ^ (2 * q)) ^ (1 / q) =
          b * (t ^ (1 / q) * (jp (j : ℝ) ^ (2 * q)) ^ (1 / q)) := by
        rw [Real.mul_rpow (le_of_lt ht)
          (Real.rpow_nonneg (le_of_lt (jp_pos _)) _)]
      _ = b * t ^ (1 / q) * jp (j : ℝ) ^ 2 := by rw [hpow]; ring
  have hCthreshold : K * (b * t ^ (1 / q)) ≤ C * t ^ (1 / q) := by
    calc
      K * (b * t ^ (1 / q)) = (K * b) * t ^ (1 / q) := by ring
      _ ≤ C * t ^ (1 / q) :=
        mul_le_mul_of_nonneg_right hClarge (Real.rpow_nonneg ht.le _)
  have hwindow_eq (j : ℤ) (φ : C(ℝ, ℂ)) :
      windowLpNorm p j φ = ENNReal.ofReal (windowRealNorm p j φ) := by
    unfold windowLpNorm windowRealNorm window
    rw [eLpNorm_window_eq (p + 1) (by linarith) (⇑φ) φ.continuous
      ((j : ℝ) - 1) ((j : ℝ) + 1) (by linarith)]
  have hnoevent_bound (φ : C(ℝ, ℂ)) (hφ : ∀ j : ℤ, φ ∉ E j) :
      weightedWindowSup p φ ≤ ENNReal.ofReal (b * t ^ (1 / q)) := by
    apply iSup_le
    intro j
    have hnorm : windowRealNorm p j φ < b * t ^ (1 / q) * jp (j : ℝ) ^ 2 := by
      have hnot : ¬ b * (t * jp (j : ℝ) ^ (2 * q)) ^ (1 / q) ≤
          windowRealNorm p j φ := hφ j
      apply lt_of_not_ge
      intro h
      apply hnot
      rw [hthreshold j]
      nlinarith [h]
    have hreal : windowWeightTwo j * windowRealNorm p j φ < b * t ^ (1 / q) := by
      calc
        windowWeightTwo j * windowRealNorm p j φ <
            windowWeightTwo j * (b * t ^ (1 / q) * jp (j : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_left hnorm (by
            unfold windowWeightTwo
            positivity [jp_pos (j : ℝ)])
        _ = b * t ^ (1 / q) := by
          unfold windowWeightTwo
          field_simp [ne_of_gt (jp_pos (j : ℝ))]
    rw [hwindow_eq j φ]
    calc
      ENNReal.ofReal (windowWeightTwo j) *
          ENNReal.ofReal (windowRealNorm p j φ) =
        ENNReal.ofReal (windowWeightTwo j * windowRealNorm p j φ) :=
          (ENNReal.ofReal_mul (by unfold windowWeightTwo; positivity)).symm
      _ ≤ ENNReal.ofReal (b * t ^ (1 / q)) :=
        ENNReal.ofReal_le_ofReal hreal.le
  have hdet (φ : C(ℝ, ℂ)) (hφ : ∀ j : ℤ, φ ∉ E j) :
      weightedL1 10 (⇑φ) ≤ ENNReal.ofReal (C * t ^ (1 / q)) := by
    have hwindowSup := hnoevent_bound φ hφ
    have hweighted := weightedL1_le_weightedWindowSup p hp φ
    have hweighted' : weightedL1 10 (⇑φ) ≤ ENNReal.ofReal K * weightedWindowSup p φ := by
      simpa [K, A] using hweighted
    have hglobal : weightedL1 10 (⇑φ) ≤ ENNReal.ofReal (K * (b * t ^ (1 / q))) := by
      calc
        weightedL1 10 (⇑φ) ≤ ENNReal.ofReal K * weightedWindowSup p φ := hweighted'
        _ ≤ ENNReal.ofReal K * ENNReal.ofReal (b * t ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hwindowSup (by positivity)
        _ = ENNReal.ofReal (K * (b * t ^ (1 / q))) :=
          (ENNReal.ofReal_mul hK_nonneg).symm
    exact hglobal.trans (ENNReal.ofReal_le_ofReal hCthreshold)
  have hsubset :
      {φ : C(ℝ, ℂ) | ENNReal.ofReal (C * t ^ (1 / q)) < weightedL1 10 φ} ⊆
        ⋃ j : ℤ, E j := by
    intro φ hφ
    by_contra hnot
    have hnot' : ∀ j : ℤ, φ ∉ E j := by
      simpa only [Set.mem_iUnion, not_exists] using hnot
    have hbound := hdet φ hnot'
    exact (not_lt_of_ge hbound) hφ
  have hLpos : 0 < L := by linarith
  rcases gibbs_characterization p L hp hLpos with ⟨hprob, _⟩
  let : IsProbabilityMeasure (gibbs p L) := hprob
  by_cases ht1 : 1 ≤ t
  · have hpow_ge (j : ℤ) :
        1 + |(j : ℝ)| ≤ jp (j : ℝ) ^ (2 * q) := by
      have hjp1 : 1 ≤ jp (j : ℝ) := by
        have hsq := jp_sq (j : ℝ)
        have hjp_nonneg : 0 ≤ jp (j : ℝ) := le_of_lt (jp_pos _)
        exact (one_le_sq_iff₀ hjp_nonneg).1 (by rw [hsq]; linarith only [sq_nonneg (j : ℝ)])
      have hjabs : |(j : ℝ)| ≤ (j : ℝ) ^ 2 := by
        by_cases hj : j = 0
        · simp [hj]
        · have hj1 : 1 ≤ |(j : ℝ)| := by
            have hcast : (1 : ℤ) ≤ |j| := Int.one_le_abs hj
            exact_mod_cast hcast
          exact (le_self_pow₀ hj1 two_ne_zero).trans_eq (sq_abs _)
      have hexp : (2 : ℝ) ≤ 2 * q := by linarith only [hq]
      calc
        1 + |(j : ℝ)| ≤ 1 + (j : ℝ) ^ 2 := by linarith
        _ = jp (j : ℝ) ^ 2 := (jp_sq _).symm
        _ = jp (j : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ ≤ jp (j : ℝ) ^ (2 * q) :=
          Real.rpow_le_rpow_of_exponent_le hjp1 hexp
    have hexponent (j : ℤ) :
        t + |(j : ℝ)| ≤ t * jp (j : ℝ) ^ (2 * q) := by
      have hfactor : t + |(j : ℝ)| ≤ t * (1 + |(j : ℝ)|) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (abs_nonneg (j : ℝ))]
      calc
        t + |(j : ℝ)| ≤ t * (1 + |(j : ℝ)|) := hfactor
        _ ≤ t * jp (j : ℝ) ^ (2 * q) :=
          mul_le_mul_of_nonneg_left (hpow_ge j) ht.le
    have htail (j : ℤ) :
        gibbs p L (E j) ≤ ENNReal.ofReal (Cw * Real.exp (-t) * Real.exp (-|(j : ℝ)|)) := by
      have hs : 0 ≤ t * jp (j : ℝ) ^ (2 * q) := by
        positivity [jp_pos (j : ℝ)]
      have h := hwindow L hL (j : ℝ) (t * jp (j : ℝ) ^ (2 * q)) hs
      have hexp : Real.exp (-(t * jp (j : ℝ) ^ (2 * q))) ≤
          Real.exp (-t) * Real.exp (-|(j : ℝ)|) := by
        calc
          Real.exp (-(t * jp (j : ℝ) ^ (2 * q))) ≤
              Real.exp (-(t + |(j : ℝ)|)) :=
            Real.exp_le_exp.mpr (by linarith [hexponent j])
          _ = Real.exp (-t) * Real.exp (-|(j : ℝ)|) := by
            rw [← Real.exp_add]
            congr 1
            ring
      have hset : E j =
          {φ | β ^ (-1 / (p + 1)) * (t * jp (j : ℝ) ^ (2 * q)) ^
            (1 / (p + 1)) ≤
              (∫ x in ((j : ℝ) - 1)..((j : ℝ) + 1), ‖φ x‖ ^ (p + 1)) ^
                (1 / (p + 1))} := by
        ext φ
        simp [E, b, q, windowRealNorm]
      rw [hset]
      calc
        gibbs p L {φ | β ^ (-1 / (p + 1)) *
            (t * jp (j : ℝ) ^ (2 * q)) ^ (1 / (p + 1)) ≤
              (∫ x in ((j : ℝ) - 1)..((j : ℝ) + 1), ‖φ x‖ ^ (p + 1)) ^
                (1 / (p + 1))} ≤
          ENNReal.ofReal (Cw * Real.exp (-(t * jp (j : ℝ) ^ (2 * q)))) := by
            simpa [q] using h
        _ ≤ ENNReal.ofReal (Cw * Real.exp (-t) * Real.exp (-|(j : ℝ)|)) := by
          apply ENNReal.ofReal_le_ofReal
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hexp (le_of_lt hCw)
    have hscaled_summable :
        Summable (fun j : ℤ => (Cw * Real.exp (-t)) * Real.exp (-|(j : ℝ)|)) :=
      hS_summable.mul_left (Cw * Real.exp (-t))
    have hscaled_nonneg : ∀ j : ℤ,
        0 ≤ (Cw * Real.exp (-t)) * Real.exp (-|(j : ℝ)|) := by
      intro j
      positivity
    have hsum :
        (∑' j : ℤ,
          ENNReal.ofReal ((Cw * Real.exp (-t)) * Real.exp (-|(j : ℝ)|))) =
          ENNReal.ofReal (Cw * Real.exp (-t) * S) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hscaled_nonneg hscaled_summable]
      rw [tsum_mul_left]
    have htail_union :
        gibbs p L (⋃ j : ℤ, E j) ≤ ENNReal.ofReal (Cw * Real.exp (-t) * S) := by
      calc
        gibbs p L (⋃ j : ℤ, E j) ≤ ∑' j : ℤ, gibbs p L (E j) := measure_iUnion_le _
        _ ≤ ∑' j : ℤ,
            ENNReal.ofReal ((Cw * Real.exp (-t)) * Real.exp (-|(j : ℝ)|)) :=
          tsum_le_tsum (fun j => htail j)
        _ = ENNReal.ofReal (Cw * Real.exp (-t) * S) := hsum
    have hcoeff : Cw * Real.exp (-t) * S ≤ C * Real.exp (- (1 / 2 : ℝ) * t) := by
      calc
        Cw * Real.exp (-t) * S = (Cw * S) * Real.exp (-t) := by ring
        _ ≤ C * Real.exp (-t) := mul_le_mul_of_nonneg_right hCsum (Real.exp_nonneg _)
        _ ≤ C * Real.exp (- (1 / 2 : ℝ) * t) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hCpos)
          apply Real.exp_le_exp.mpr
          nlinarith [ht]
    calc
      gibbs p L {φ | ENNReal.ofReal (C * t ^ (1 / q)) < weightedL1 10 φ} ≤
          gibbs p L (⋃ j : ℤ, E j) := measure_mono hsubset
      _ ≤ ENNReal.ofReal (Cw * Real.exp (-t) * S) := htail_union
      _ ≤ ENNReal.ofReal (C * Real.exp (- (1 / 2 : ℝ) * t)) :=
        ENNReal.ofReal_le_ofReal hcoeff
  · have hprob_le :
        gibbs p L {φ | ENNReal.ofReal (C * t ^ (1 / q)) < weightedL1 10 φ} ≤ 1 := by
      calc
        gibbs p L {φ | ENNReal.ofReal (C * t ^ (1 / q)) < weightedL1 10 φ} ≤
            gibbs p L Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have htle : t ≤ 1 := le_of_not_ge ht1
    have hexplower : (1 / 2 : ℝ) ≤ Real.exp (- (1 / 2 : ℝ) * t) := by
      calc
        (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * t := by nlinarith
        _ ≤ Real.exp (- (1 / 2 : ℝ) * t) := by
          linarith [Real.add_one_le_exp (- (1 / 2 : ℝ) * t)]
    have hRHS : 1 ≤ ENNReal.ofReal (C * Real.exp (- (1 / 2 : ℝ) * t)) := by
      have hprod : (2 : ℝ) * (1 / 2 : ℝ) ≤
          C * Real.exp (- (1 / 2 : ℝ) * t) :=
        mul_le_mul hCtwo hexplower (by norm_num) (by positivity)
      calc
        (1 : ℝ≥0∞) = ENNReal.ofReal (1 : ℝ) := by norm_num
        _ ≤ ENNReal.ofReal (C * Real.exp (- (1 / 2 : ℝ) * t)) :=
          ENNReal.ofReal_le_ofReal (by simpa using hprod)
    exact hprob_le.trans hRHS

end InfiniteVolume

end
