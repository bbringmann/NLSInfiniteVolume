module

public import InfiniteVolume.LittlewoodPaley.Weighted
public import InfiniteVolume.Difference.MassEstimate

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated weighted-mass estimate

The weighted-mass estimate is iterated over short time intervals while the radius is squared at
each backward step. The time grid runs from zero to the target time, so it handles both signs.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private lemma nat_sub_succ_eq (J j : ℕ) (h : j < J) :
    J - j = J - (j + 1) + 1 := by
  omega

private lemma radius_succ_sq (R : ℝ) (J j : ℕ) (hj : j < J) :
    R ^ (2 ^ (J - j)) = (R ^ (2 ^ (J - (j + 1)))) ^ 2 := by
  rw [nat_sub_succ_eq J j hj, pow_succ, ← pow_mul]

private lemma rpow_square_inv_sqrt {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(1 / 2 : ℝ)) = r ^ (-1 : ℝ) := by
  calc
    (r ^ 2) ^ (-(1 / 2 : ℝ)) = r ^ (2 * (-(1 / 2 : ℝ))) :=
      (Real.rpow_natCast_mul hr.le 2 (-(1 / 2 : ℝ))).symm
    _ = r ^ (-1 : ℝ) := by congr 1; ring_nf

private lemma rpow_mul_add {r a b : ℝ} (hr : 0 < r) :
    r ^ a * r ^ b = r ^ (a + b) := (Real.rpow_add hr a b).symm

private lemma iterated_jp_one_le (x : ℝ) : 1 ≤ jp x := by
  have hsquare : jp x ^ 2 = 1 + x ^ 2 := by
    rw [jp, Real.sq_sqrt]
    positivity
  have hnonneg : 0 ≤ jp x := by
    unfold jp
    positivity
  nlinarith [sq_nonneg x]

private lemma weightedMass_crude_of_goodEvent (p δ A₀ γ Cgood Cnorm T R : ℝ)
    (hA₀ : 1 ≤ A₀) (hγ : 0 ≤ γ) (hγeq : γ = 2 / (p + 3))
    (hCgood : 1 ≤ Cgood)
    (h2γ : 2 * γ ≤ 1) (hCnorm : 0 < Cnorm) (hT : 1 ≤ T)
    (hR : 10 ≤ R) (uL uM : C(ℝ × ℝ, ℂ)) (hgood : goodEvent p δ A₀ T R uL uM)
    (t : ℝ) (ht : t ∈ Set.Icc (-T) T)
    (hlow : ∀ x, ‖lowPass R (fun y ↦ uL (t, y) - uM (t, y)) x‖ ≤
      Cgood * Real.log (T + R + jp x) ^ γ)
    (hlogBound : ∀ S : ℝ, 10 ≤ S → ∀ r : ℝ, 10 ≤ r → ∀ B : ℝ, 0 ≤ B →
      ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume →
        (∀ x, ‖f x‖ ≤ B * Real.log (S + r + jp x) ^ γ) →
          sigmaL2 r f ≤
            ENNReal.ofReal (Cnorm * B * r ^ (1 / 2 : ℝ) * Real.log (S + r) ^ γ)) :
    weightedMass R (fun y ↦ uL (t, y) - uM (t, y)) ≤
      ENNReal.ofReal ((Cnorm * Cgood) ^ 2 * R * (T + 2 * R)) := by
  let f : ℝ → ℂ := fun y ↦ uL (t, y) - uM (t, y)
  have hfcont : Continuous f := by
    dsimp [f]
    exact (uL.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (uM.continuous.comp (continuous_const.prodMk continuous_id))
  have hf : AEStronglyMeasurable f volume := hfcont.aestronglyMeasurable
  have hS : 10 ≤ T + R := by linarith
  have hSpos : 0 < T + 2 * R := by positivity
  have hlog : 1 ≤ Real.log (T + 2 * R) := by
    have hx : Real.exp 1 ≤ T + 2 * R := by
      have hExp : Real.exp 1 < 3 := Real.exp_one_lt_three
      linarith
    calc
      1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log (T + 2 * R) := Real.log_le_log (Real.exp_pos _) hx
  let q := 2 / (p + 3)
  have hq : q = γ := by dsimp [q]; exact hγeq.symm
  have hraw : ∀ x, ‖f x‖ ≤ (2 * A₀) * Real.log (T + R + jp x) ^ q := by
    intro x
    rcases hgood with ⟨hL, hM⟩
    have hLx := hL.1 t ht x
    have hMx := hM.1 t ht x
    calc
      ‖f x‖ ≤ ‖uL (t, x)‖ + ‖uM (t, x)‖ := norm_sub_le _ _
      _ ≤ A₀ * Real.log (T + R + jp x) ^ q +
            A₀ * Real.log (T + R + jp x) ^ q := by
        simpa [q] using add_le_add hLx hMx
      _ = _ := by ring_nf
  obtain ⟨_, _, hW⟩ := weightedL1_le_of_norm_le_log 2 γ (by norm_num) hγ
  have hraw' : ∀ x, ‖f x‖ ≤ (2 * A₀) * Real.log (T + R + jp x) ^ γ := by
    simpa [hq] using hraw
  have hWfin : weightedL1 2 f < ⊤ := by
    have hWbound := hW (T + R) hS (2 * A₀) (by linarith) f hraw'
    exact lt_of_le_of_lt hWbound ENNReal.ofReal_lt_top
  have hRpos : 0 < R := by linarith
  have hlowD : Continuous (lowPassD 0 R f) :=
    continuous_lowPassD 0 R hRpos 2 f hf hWfin
  have hlowEq : lowPassD 0 R f = lowPass R f := by
    funext x
    exact lowPassD_zero R f x
  have hlowCont : Continuous (lowPass R f) := by
    rw [← hlowEq]
    exact hlowD
  have hlowAEM : AEStronglyMeasurable (lowPass R f) volume :=
    hlowCont.aestronglyMeasurable
  have hpoint : ∀ x, ‖lowPass R f x‖ ≤ Cgood * Real.log (T + 2 * R + jp x) ^ γ := by
    intro x
    have harg : T + R + jp x ≤ T + 2 * R + jp x := by linarith
    have hlogle : Real.log (T + R + jp x) ≤ Real.log (T + 2 * R + jp x) :=
      Real.log_le_log (by linarith [iterated_jp_one_le x]) harg
    have hlognonneg : 0 ≤ Real.log (T + R + jp x) :=
      Real.log_nonneg (by linarith [iterated_jp_one_le x])
    have hpow := Real.rpow_le_rpow hlognonneg hlogle hγ
    calc
      ‖lowPass R f x‖ ≤ Cgood * Real.log (T + R + jp x) ^ γ := hlow x
      _ ≤ Cgood * Real.log (T + 2 * R + jp x) ^ γ :=
        mul_le_mul_of_nonneg_left hpow (by linarith)
  have hpoint' : ∀ x, ‖lowPass R f x‖ ≤
      Cgood * Real.log ((T + R) + R + jp x) ^ γ := by
    intro x
    have harg : (T + R) + R + jp x = T + 2 * R + jp x := by ring_nf
    simpa [harg] using hpoint x
  have hsigma := hlogBound (T + R) hS R hR Cgood (by linarith)
    (lowPass R f) hlowAEM hpoint'
  let X := Cnorm * Cgood * R ^ (1 / 2 : ℝ) * Real.log (T + 2 * R) ^ γ
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hmassEq := weightedMass_eq_sigmaL2_sq R f hf
  have hsigma' : sigmaL2 R (lowPass R f) ≤ ENNReal.ofReal X := by
    have harg : T + R + R = T + 2 * R := by ring_nf
    simpa [X, harg] using hsigma
  have hmass : weightedMass R f ≤ ENNReal.ofReal (X ^ 2) := by
    rw [hmassEq]
    calc
      sigmaL2 R (lowPass R f) ^ 2 ≤ (ENNReal.ofReal X) ^ 2 := by gcongr
      _ = ENNReal.ofReal (X ^ 2) := (ENNReal.ofReal_pow hX 2).symm
  have hsqrt : (R ^ (1 / 2 : ℝ)) ^ 2 = R := by
    calc
      (R ^ (1 / 2 : ℝ)) ^ 2 = (R ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      _ = R ^ ((1 / 2 : ℝ) * 2) :=
        (Real.rpow_mul (by linarith : 0 ≤ R) (1 / 2 : ℝ) 2).symm
      _ = R := by norm_num
  have hlogtop : Real.log (T + 2 * R) ≤ T + 2 * R := by
    have h := Real.log_le_sub_one_of_pos hSpos
    linarith
  have hlogpow : Real.log (T + 2 * R) ^ (2 * γ) ≤ T + 2 * R := by
    have hpow : Real.log (T + 2 * R) ^ (2 * γ) ≤
        Real.log (T + 2 * R) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog h2γ
    have hpow' : Real.log (T + 2 * R) ^ (1 : ℝ) ≤ T + 2 * R := by
      simpa only [Real.rpow_one] using hlogtop
    exact hpow.trans hpow'
  have hXsq : X ^ 2 ≤ (Cnorm * Cgood) ^ 2 * R * (T + 2 * R) := by
    dsimp [X]
    rw [mul_pow, mul_pow, hsqrt]
    have hLpow : (Real.log (T + 2 * R) ^ γ) ^ 2 =
        Real.log (T + 2 * R) ^ (2 * γ) := by
      calc
        (Real.log (T + 2 * R) ^ γ) ^ 2 =
            Real.log (T + 2 * R) ^ (γ * 2) :=
          calc
            (Real.log (T + 2 * R) ^ γ) ^ 2 =
                (Real.log (T + 2 * R) ^ γ) ^ (2 : ℝ) :=
              (Real.rpow_natCast _ 2).symm
            _ = Real.log (T + 2 * R) ^ (γ * 2) :=
              (Real.rpow_mul (by linarith : 0 ≤ Real.log (T + 2 * R)) γ 2).symm
        _ = Real.log (T + 2 * R) ^ (2 * γ) := by congr 1; ring_nf
    rw [hLpow]
    gcongr
  calc
    weightedMass R f ≤ ENNReal.ofReal (X ^ 2) := hmass
    _ ≤ ENNReal.ofReal ((Cnorm * Cgood) ^ 2 * R * (T + 2 * R)) :=
      ENNReal.ofReal_le_ofReal hXsq

private lemma one_le_pow_real {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : 1 ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        1 = 1 * 1 := by ring_nf
        _ ≤ x ^ n * x := mul_le_mul ih hx (by norm_num) (by linarith)

private lemma log_le_inv_mul_rpow {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) :
    Real.log x ≤ ε⁻¹ * x ^ ε := by
  have hxpos : 0 < x := by linarith
  calc
    Real.log x = ε⁻¹ * (ε * Real.log x) := by field_simp [hε.ne']
    _ = ε⁻¹ * Real.log (x ^ ε) := by rw [Real.log_rpow hxpos]
    _ ≤ ε⁻¹ * (x ^ ε - 1) := by
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos ε))
        (inv_nonneg.mpr hε.le)
    _ ≤ ε⁻¹ * x ^ ε := by
      gcongr
      linarith

private lemma log_rpow_le {p δ x : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hx : 1 ≤ x) :
    Real.log x ^ p ≤ (p / δ) ^ p * x ^ δ := by
  have hxpos : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  let ε : ℝ := δ / p
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hpoint := log_le_inv_mul_rpow hε hx
  have hpow : Real.log x ^ p ≤ (ε⁻¹ * x ^ ε) ^ p :=
    Real.rpow_le_rpow hlog hpoint (by linarith)
  have hexp : ε * p = δ := by dsimp [ε]; field_simp
  calc
    Real.log x ^ p ≤ (ε⁻¹ * x ^ ε) ^ p := hpow
    _ = (p / δ) ^ p * x ^ δ := by
      rw [Real.mul_rpow (inv_nonneg.mpr hε.le) (Real.rpow_nonneg hxpos.le _)]
      rw [← Real.rpow_mul hxpos.le]
      rw [show ε⁻¹ = p / δ by dsimp [ε]; field_simp]
      rw [hexp]

private lemma ennreal_add_sq_le (a b : ℝ≥0∞) :
    (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  have hsum : a + b ≤ 2 * max a b := by
    calc
      a + b ≤ max a b + max a b := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max a b := by norm_num [two_mul]
  have hmax : (max a b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    by_cases hab : a ≤ b
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (by positivity)
    · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
      rw [max_eq_left hba]
      exact le_add_of_nonneg_right (by positivity)
  calc
    (a + b) ^ 2 ≤ (2 * max a b) ^ 2 := by gcongr
    _ = 4 * (max a b) ^ 2 := by norm_num [mul_pow]
    _ ≤ 4 * (a ^ 2 + b ^ 2) := by gcongr

private lemma weightedMass_scale_transfer (r C E M : ℝ) (f : ℝ → ℂ)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hf : AEStronglyMeasurable f volume)
    (hcompare : sigmaL2 r (lowPass r f) ≤
      ENNReal.ofReal C *
        (sigmaL2 (r ^ 2) (lowPass (r ^ 2) f) + ENNReal.ofReal E))
    (hbig : weightedMass (r ^ 2) f ≤ ENNReal.ofReal M) :
    weightedMass r f ≤ ENNReal.ofReal (4 * C ^ 2 * (M + E ^ 2)) := by
  have hbig' : sigmaL2 (r ^ 2) (lowPass (r ^ 2) f) ^ 2 ≤ ENNReal.ofReal M := by
    rw [← weightedMass_eq_sigmaL2_sq (r ^ 2) f hf]
    exact hbig
  have hcompare' :
      (sigmaL2 r (lowPass r f)) ^ 2 ≤
        (ENNReal.ofReal C *
          (sigmaL2 (r ^ 2) (lowPass (r ^ 2) f) + ENNReal.ofReal E)) ^ 2 := by
    gcongr
  have hparts :
      sigmaL2 (r ^ 2) (lowPass (r ^ 2) f) ^ 2 + (ENNReal.ofReal E) ^ 2 ≤
        ENNReal.ofReal (M + E ^ 2) := by
    calc
      sigmaL2 (r ^ 2) (lowPass (r ^ 2) f) ^ 2 + (ENNReal.ofReal E) ^ 2 ≤
          ENNReal.ofReal M + ENNReal.ofReal (E ^ 2) := add_le_add hbig' <| by
        rw [ENNReal.ofReal_pow hE 2]
      _ = ENNReal.ofReal (M + E ^ 2) :=
        (ENNReal.ofReal_add hM (sq_nonneg E)).symm
  calc
    weightedMass r f = sigmaL2 r (lowPass r f) ^ 2 :=
      weightedMass_eq_sigmaL2_sq r f hf
    _ ≤ (ENNReal.ofReal C) ^ 2 *
          (sigmaL2 (r ^ 2) (lowPass (r ^ 2) f) + ENNReal.ofReal E) ^ 2 := by
      calc
        sigmaL2 r (lowPass r f) ^ 2 ≤
            (ENNReal.ofReal C *
              (sigmaL2 (r ^ 2) (lowPass (r ^ 2) f) + ENNReal.ofReal E)) ^ 2 :=
          hcompare'
        _ = _ := by rw [mul_pow]
    _ ≤ (ENNReal.ofReal C) ^ 2 *
          (4 * (sigmaL2 (r ^ 2) (lowPass (r ^ 2) f) ^ 2 + (ENNReal.ofReal E) ^ 2)) := by
      gcongr
      exact ennreal_add_sq_le _ _
    _ ≤ (ENNReal.ofReal C) ^ 2 *
          (4 * ENNReal.ofReal (M + E ^ 2)) := by gcongr
    _ = ENNReal.ofReal (4 * C ^ 2 * (M + E ^ 2)) := by
      rw [← ENNReal.ofReal_pow hC 2]
      symm
      calc
        ENNReal.ofReal ((4 * C ^ 2) * (M + E ^ 2)) =
            ENNReal.ofReal (4 * C ^ 2) * ENNReal.ofReal (M + E ^ 2) :=
          ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (C ^ 2) * (4 * ENNReal.ofReal (M + E ^ 2)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num [mul_assoc, mul_left_comm, mul_comm]

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow_real (by norm_num) n
      rw [Nat.cast_succ, pow_succ]
      nlinarith

private lemma timeGrid_mem (T t : ℝ) (J j : ℕ) (hJ : 0 < J) (hj : j ≤ J)
    (ht : t ∈ Set.Icc (-T) T) :
    (j : ℝ) * t / (J : ℝ) ∈ Set.Icc (-T) T := by
  have hJpos : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hjnonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hjle : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj
  have hθ0 : 0 ≤ (j : ℝ) / (J : ℝ) := div_nonneg hjnonneg hJpos.le
  have hθ1 : (j : ℝ) / (J : ℝ) ≤ 1 := (div_le_one hJpos).2 hjle
  have htabs : |t| ≤ T := abs_le.mpr ht
  have hprod : |((j : ℝ) / (J : ℝ)) * t| ≤ T := by
    rw [abs_mul, abs_of_nonneg hθ0]
    calc
      (j : ℝ) / (J : ℝ) * |t| ≤ 1 * T :=
        mul_le_mul hθ1 htabs (abs_nonneg t) (by linarith)
      _ = T := by ring_nf
  have hident : (j : ℝ) * t / (J : ℝ) = ((j : ℝ) / (J : ℝ)) * t := by
    field_simp [hJpos.ne']
  rw [hident]
  exact abs_le.mp hprod

private lemma timeGrid_step_le (T t : ℝ) (J j : ℕ) (hJ : 0 < J)
    (ht : t ∈ Set.Icc (-T) T) :
    |((j + 1 : ℕ) : ℝ) * t / (J : ℝ) - (j : ℝ) * t / (J : ℝ)| ≤ T / (J : ℝ) := by
  have hJpos : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have htabs : |t| ≤ T := abs_le.mpr ht
  have hident :
      ((j + 1 : ℕ) : ℝ) * t / (J : ℝ) - (j : ℝ) * t / (J : ℝ) =
        t / (J : ℝ) := by
    push_cast
    field_simp [hJpos.ne']
    ring_nf
  rw [hident, abs_div, abs_of_pos hJpos]
  exact div_le_div_of_nonneg_right htabs hJpos.le

private lemma pow_succ_add_two (x : ℝ) (n : ℕ) : x ^ (n + 3) = x ^ (n + 2) * x := by
  rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]

/-- Iterating the scale-doubling estimate over the signed time grid. -/
theorem weightedMass_iterated_le (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 20) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ A₃ τ₀ : ℝ, 1 ≤ A₃ ∧ 0 < τ₀ ∧ ∀ L : ℝ, 0 < L →
      ∀ T : ℝ, 1 ≤ T →
      ∀ R : ℝ, 10 ≤ R → ∀ J : ℕ, 0 < J → T / (J : ℝ) ≤ τ₀ →
        ∀ (uL uM : C(ℝ × ℝ, ℂ)) (φL φM : C(ℝ, ℂ)),
          IsPeriodicNLSSolution p L φL uL →
          IsPeriodicNLSSolution p (L / 2) φM uM → goodEvent p δ A₀ T R uL uM →
            weightedMass (R ^ (2 ^ J : ℕ)) (fun y ↦ uL (0, y) - uM (0, y)) ≤
              ENNReal.ofReal (A₃ * (R ^ (2 ^ J : ℕ)) ^ (-(1 / 2 : ℝ))) →
              ∀ t ∈ Set.Icc (-T) T,
                weightedMass R (fun y ↦ uL (t, y) - uM (t, y)) ≤
                  ENNReal.ofReal (A₃ ^ (J + 2) * R ^ (-(1 / 2 : ℝ))) := by
  let γ : ℝ := 2 / (p + 3)
  let κ : ℝ := 2 * (p - 1) / (p + 3)
  let Dlog : ℝ := (p / δ) ^ p * 2 ^ δ
  obtain ⟨A₂, hA₂, hmass⟩ :=
    weightedMass_le_of_goodEvent p hp3 δ hδ0 (by linarith) A₀ hA₀
  obtain ⟨Cσ, hCσ, hσ⟩ := sigmaL2_lowPass_le_of_le 2 (by norm_num)
  obtain ⟨Cw, hCw, hW⟩ := weightedL1_le_of_norm_le_log 2 γ (by norm_num) (by
    dsimp [γ]
    positivity)
  obtain ⟨Cnorm, hCnorm, hσLog⟩ := sigmaL2_le_of_norm_le_log γ (by
    dsimp [γ]
    positivity)
  obtain ⟨Cgood, hCgood, hgoodLow⟩ :=
    good_lowPass_diff_le p hp3 δ hδ0 (by linarith) A₀ hA₀
  let E₀ : ℝ := 2 * A₀ * Cw * Dlog
  let Ktrans : ℝ := 8 * Cσ ^ 2
  let Kcrude : ℝ := 3 * (Cnorm * Cgood) ^ 2
  let B : ℝ := max (E₀ ^ 2)
    (max Ktrans (max (4 * Ktrans) (max (4 * A₂ * Dlog) Kcrude)))
  let A₃ : ℝ := max 8 (max A₂ B)
  let τ₀ : ℝ := 1 / (40 * A₂)
  have hγ0 : 0 ≤ γ := by dsimp [γ]; positivity
  have hγeq : γ = 2 / (p + 3) := rfl
  have hγle1 : γ ≤ 1 := by
    dsimp [γ]
    apply (div_le_one (by linarith : 0 < p + 3)).2
    linarith
  have hγlep : γ ≤ p := hγle1.trans (by linarith)
  have h2γ : 2 * γ ≤ 1 := by
    dsimp [γ]
    have hden : 0 < p + 3 := by linarith
    have hdiv : 4 / (p + 3) ≤ 1 := (div_le_one hden).2 (by linarith)
    calc
      2 * (2 / (p + 3)) = 4 / (p + 3) := by ring_nf
      _ ≤ 1 := hdiv
  have hκ0 : 0 ≤ κ := by
    dsimp [κ]
    have hpminus : 0 ≤ p - 1 := by linarith
    have hden : 0 < p + 3 := by linarith
    positivity
  have hκle1 : κ ≤ 1 := by
    dsimp [κ]
    apply (div_le_one (by linarith : 0 < p + 3)).2
    nlinarith
  have hDlog : 0 < Dlog := by dsimp [Dlog]; positivity
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hA₃one : 1 ≤ A₃ := by
    dsimp [A₃]
    norm_num
  have hA₃nonneg : 0 ≤ A₃ := by linarith
  have hA₂pos : 0 < A₂ := by linarith
  have hτ₀pos : 0 < τ₀ := by dsimp [τ₀]; positivity
  have hτ₀le1 : τ₀ ≤ 1 := by
    dsimp [τ₀]
    apply (div_le_one (by positivity : 0 < 40 * A₂)).2
    nlinarith
  have hB_le_A₃ : B ≤ A₃ := by
    change B ≤ max 8 (max A₂ B)
    exact (le_max_right A₂ B).trans (le_max_right 8 (max A₂ B))
  have hBbound {x : ℝ} (hx : x ≤ B) : x ≤ A₃ := hx.trans hB_le_A₃
  have hA₃E : E₀ ^ 2 ≤ A₃ := by
    apply hBbound
    dsimp [B]
    exact le_max_left _ _
  have hA₃Ktrans : Ktrans ≤ A₃ := by
    apply hBbound
    dsimp [B]
    exact le_trans (le_max_left Ktrans _) (le_max_right (E₀ ^ 2) _)
  have hA₃fourKtrans : 4 * Ktrans ≤ A₃ := by
    apply hBbound
    dsimp [B]
    exact le_trans (le_max_left (4 * Ktrans) _) (le_trans
      (le_max_right Ktrans _) (le_max_right (E₀ ^ 2) _))
  have hA₃fourSource : 4 * A₂ * Dlog ≤ A₃ := by
    apply hBbound
    dsimp [B]
    exact le_trans (le_max_left (4 * A₂ * Dlog) Kcrude) (le_trans
      (le_max_right (4 * Ktrans) _) (le_trans (le_max_right Ktrans _)
        (le_max_right (E₀ ^ 2) _)))
  have hA₃Kcrude : Kcrude ≤ A₃ := by
    apply hBbound
    dsimp [B]
    exact le_trans (le_max_right (4 * A₂ * Dlog) Kcrude) (le_trans
      (le_max_right (4 * Ktrans) _) (le_trans (le_max_right Ktrans _)
        (le_max_right (E₀ ^ 2) _)))
  have hA₃eight : 8 ≤ A₃ := by
    change 8 ≤ max 8 (max A₂ B)
    exact le_max_left _ _
  have hδLt : δ < 1 / 4 := by linarith
  have hlogBound : ∀ S : ℝ, 10 ≤ S → ∀ r : ℝ, 10 ≤ r →
      ∀ B₀ : ℝ, 0 ≤ B₀ →
      ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume →
        (∀ x, ‖f x‖ ≤ B₀ * Real.log (S + r + jp x) ^ γ) →
          sigmaL2 r f ≤
            ENNReal.ofReal (Cnorm * B₀ * r ^ (1 / 2 : ℝ) * Real.log (S + r) ^ γ) := by
    intro S hS r hr B₀ hB₀ f hf hbound
    exact (hσLog S hS r hr B₀ hB₀ f hf hbound).1
  refine ⟨A₃, τ₀, hA₃one, hτ₀pos, ?_⟩
  intro L hL T hT R hR J hJ htime uL uM φL φM hsolL hsolM hgood hinit t ht
  have hJpos : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  by_cases hTR : T ≤ R
  · let r : ℕ → ℝ := fun j ↦ R ^ (2 ^ (J - j))
    let s : ℕ → ℝ := fun j ↦ (j : ℝ) * t / (J : ℝ)
    have hrge (j : ℕ) (hj : j ≤ J) : R ≤ r j := by
      dsimp [r]
      let N : ℕ := 2 ^ (J - j)
      have hN : 1 ≤ N := by
        have hpos : 0 < (2 : ℕ) ^ (J - j) := by positivity
        dsimp [N]
        omega
      have hsplit : N - 1 + 1 = N := by omega
      have hpow : 1 ≤ R ^ (N - 1) := one_le_pow_real (by linarith) (N - 1)
      calc
        R = 1 * R := by ring_nf
        _ ≤ R ^ (N - 1) * R := mul_le_mul_of_nonneg_right hpow (by linarith)
        _ = R ^ N := by rw [← pow_succ, hsplit]
    have hsgrid (j : ℕ) (hj : j ≤ J) : s j ∈ Set.Icc (-T) T := by
      simpa [s] using timeGrid_mem T t J j hJ hj ht
    have hstate : ∀ j : ℕ, j ≤ J →
        weightedMass (r j) (fun y ↦ uL (s j, y) - uM (s j, y)) ≤
          ENNReal.ofReal (A₃ ^ (j + 2) * (r j) ^ (-(1 / 2 : ℝ))) := by
      intro j
      induction j with
      | zero =>
          intro hj
          have hbase : weightedMass (r 0) (fun y ↦ uL (s 0, y) - uM (s 0, y)) ≤
              ENNReal.ofReal (A₃ * (r 0) ^ (-(1 / 2 : ℝ))) := by
            simpa [r, s] using hinit
          have hpow : A₃ ≤ A₃ ^ 2 := by
            calc
              A₃ = A₃ * 1 := by ring_nf
              _ ≤ A₃ * A₃ := mul_le_mul_of_nonneg_left hA₃one hA₃nonneg
              _ = A₃ ^ 2 := by rw [pow_two]
          calc
            weightedMass (r 0) (fun y ↦ uL (s 0, y) - uM (s 0, y)) ≤
                ENNReal.ofReal (A₃ * (r 0) ^ (-(1 / 2 : ℝ))) := hbase
            _ ≤ ENNReal.ofReal (A₃ ^ 2 * (r 0) ^ (-(1 / 2 : ℝ))) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow
                (Real.rpow_nonneg (by positivity) _))
      | succ j ih =>
          intro hj
          have hjlt : j < J := by omega
          have hprev := ih (by omega)
          have hscale : r j = (r (j + 1)) ^ 2 := by
            change R ^ (2 ^ (J - j)) = (R ^ (2 ^ (J - (j + 1)))) ^ 2
            exact radius_succ_sq R J j hjlt
          have hqge := hrge (j + 1) (by omega)
          have hq10 : 10 ≤ r (j + 1) := le_trans hR hqge
          have hqpos : 0 < r (j + 1) := by linarith
          have hqone : 1 ≤ r (j + 1) := by linarith
          have htprev := hsgrid j (by omega)
          have htnext := hsgrid (j + 1) (by omega)
          let fprev : ℝ → ℂ := fun y ↦ uL (s j, y) - uM (s j, y)
          let fnext : ℝ → ℂ := fun y ↦ uL (s (j + 1), y) - uM (s (j + 1), y)
          have hfprevcont : Continuous fprev := by
            dsimp [fprev]
            exact (uL.continuous.comp (continuous_const.prodMk continuous_id)).sub
              (uM.continuous.comp (continuous_const.prodMk continuous_id))
          have hfprev : AEStronglyMeasurable fprev volume :=
            hfprevcont.aestronglyMeasurable
          have hlarge : weightedMass ((r (j + 1)) ^ 2) fprev ≤
              ENNReal.ofReal (A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ)) := by
            have h := hprev
            rw [hscale, rpow_square_inv_sqrt hqpos] at h
            exact h
          have hgoodq : goodEvent p δ A₀ T (r (j + 1)) uL uM :=
            goodEvent_mono hp3 (by linarith) hT hqge hgood
          have hraw : ∀ x, ‖fprev x‖ ≤ (2 * A₀) *
              Real.log (T + R + jp x) ^ γ := by
            intro x
            have hLx := hgood.1.1 (s j) htprev x
            have hMx := hgood.2.1 (s j) htprev x
            calc
              ‖fprev x‖ ≤ ‖uL (s j, x)‖ + ‖uM (s j, x)‖ := norm_sub_le _ _
              _ ≤ A₀ * Real.log (T + R + jp x) ^ γ +
                    A₀ * Real.log (T + R + jp x) ^ γ := by
                simpa [γ] using add_le_add hLx hMx
              _ = _ := by ring_nf
          have hS : 10 ≤ T + R := by linarith
          have hWbound := hW (T + R) hS (2 * A₀) (by positivity) fprev hraw
          have hlogSone : 1 ≤ Real.log (T + R) := by
            have hexp : Real.exp 1 ≤ T + R := by
              have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
              linarith
            calc
              1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
              _ ≤ Real.log (T + R) := Real.log_le_log (Real.exp_pos _) hexp
          have hargS : T + R ≤ 2 * r (j + 1) := by
            calc
              T + R ≤ R + R := by linarith
              _ ≤ r (j + 1) + r (j + 1) := add_le_add hqge hqge
              _ = 2 * r (j + 1) := by ring_nf
          have hlogSle : Real.log (T + R) ≤ Real.log (2 * r (j + 1)) :=
            Real.log_le_log (by positivity) hargS
          have hlogγ : Real.log (T + R) ^ γ ≤ Dlog * (r (j + 1)) ^ δ := by
            calc
              Real.log (T + R) ^ γ ≤ Real.log (T + R) ^ p :=
                Real.rpow_le_rpow_of_exponent_le hlogSone hγlep
              _ ≤ Real.log (2 * r (j + 1)) ^ p :=
                Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogSle (by linarith)
              _ ≤ (p / δ) ^ p * (2 * r (j + 1)) ^ δ :=
                log_rpow_le (by linarith) hδ0 (by linarith)
              _ = Dlog * (r (j + 1)) ^ δ := by
                rw [Real.mul_rpow (by norm_num) hqpos.le]
                dsimp [Dlog]
                ring_nf
          let E : ℝ := E₀ * (r (j + 1)) ^ (-2 + δ)
          have hE : 0 ≤ E := by dsimp [E]; positivity
          have hEcmp : (r (j + 1)) ^ (-2 : ℝ) *
              (Cw * (2 * A₀) * Real.log (T + R) ^ γ) ≤ E := by
            calc
              (r (j + 1)) ^ (-2 : ℝ) *
                  (Cw * (2 * A₀) * Real.log (T + R) ^ γ) ≤
                  (r (j + 1)) ^ (-2 : ℝ) *
                    (Cw * (2 * A₀) * (Dlog * (r (j + 1)) ^ δ)) := by
                gcongr
              _ = E := by
                dsimp [E, E₀]
                calc
                  (r (j + 1)) ^ (-2 : ℝ) *
                      (Cw * (2 * A₀) * (Dlog * (r (j + 1)) ^ δ)) =
                      (2 * A₀ * Cw * Dlog) *
                        ((r (j + 1)) ^ (-2 : ℝ) * (r (j + 1)) ^ δ) := by ring_nf
                  _ = (2 * A₀ * Cw * Dlog) * (r (j + 1)) ^ (-2 + δ) := by
                    rw [rpow_mul_add hqpos]
                  _ = _ := by rfl
          have herror : ENNReal.ofReal ((r (j + 1)) ^ (-2 : ℝ)) * weightedL1 2 fprev ≤
              ENNReal.ofReal E := by
            calc
              ENNReal.ofReal ((r (j + 1)) ^ (-2 : ℝ)) * weightedL1 2 fprev ≤
                  ENNReal.ofReal ((r (j + 1)) ^ (-2 : ℝ)) *
                    ENNReal.ofReal (Cw * (2 * A₀) * Real.log (T + R) ^ γ) :=
                mul_le_mul_of_nonneg_left hWbound (by positivity)
              _ = ENNReal.ofReal ((r (j + 1)) ^ (-2 : ℝ) *
                    (Cw * (2 * A₀) * Real.log (T + R) ^ γ)) := by
                exact (ENNReal.ofReal_mul (by positivity)).symm
              _ ≤ ENNReal.ofReal E := ENNReal.ofReal_le_ofReal hEcmp
          have h4r : 4 * r (j + 1) ≤ (r (j + 1)) ^ 2 := by
            have h4 := mul_le_mul_of_nonneg_right
              (show (4 : ℝ) ≤ r (j + 1) by linarith only [hq10]) hqpos.le
            linarith only [h4]
          have hcompare0 := hσ (r (j + 1)) ((r (j + 1)) ^ 2) hq10 h4r fprev hfprev
          have hcompare : sigmaL2 (r (j + 1)) (lowPass (r (j + 1)) fprev) ≤
              ENNReal.ofReal Cσ *
                (sigmaL2 ((r (j + 1)) ^ 2)
                  (lowPass ((r (j + 1)) ^ 2) fprev) + ENNReal.ofReal E) := by
            calc
              sigmaL2 (r (j + 1)) (lowPass (r (j + 1)) fprev) ≤
                  ENNReal.ofReal Cσ *
                    (sigmaL2 ((r (j + 1)) ^ 2)
                      (lowPass ((r (j + 1)) ^ 2) fprev) +
                        ENNReal.ofReal ((r (j + 1)) ^ (-2 : ℝ)) * weightedL1 2 fprev) :=
                hcompare0
              _ ≤ _ := by gcongr
          let M : ℝ := A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ)
          have hM : 0 ≤ M := by dsimp [M]; positivity
          have hcoeffE : E₀ ^ 2 ≤ A₃ ^ (j + 2) := by
            have hpow : 1 ≤ A₃ ^ (j + 1) := one_le_pow_real hA₃one (j + 1)
            have hstep : A₃ ^ (j + 2) = A₃ ^ (j + 1) * A₃ := by
              rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
            calc
              E₀ ^ 2 ≤ A₃ := hA₃E
              _ ≤ A₃ ^ (j + 1) * A₃ := by
                calc
                  A₃ = 1 * A₃ := by ring_nf
                  _ ≤ A₃ ^ (j + 1) * A₃ := mul_le_mul_of_nonneg_right hpow hA₃nonneg
              _ = A₃ ^ (j + 2) := hstep.symm
          have hEsqeq : E ^ 2 = E₀ ^ 2 * (r (j + 1)) ^ (-4 + 2 * δ) := by
            dsimp [E]
            rw [mul_pow]
            congr 1
            calc
              ((r (j + 1)) ^ (-2 + δ)) ^ 2 =
                  (r (j + 1) ^ (-2 + δ)) ^ (2 : ℝ) :=
                (Real.rpow_natCast _ 2).symm
              _ = (r (j + 1)) ^ ((-2 + δ) * 2) :=
                (Real.rpow_mul hqpos.le (-2 + δ) 2).symm
              _ = (r (j + 1)) ^ (-4 + 2 * δ) := by congr 1; ring_nf
          have hexpE : -4 + 2 * δ ≤ -1 := by linarith
          have hpowE : (r (j + 1)) ^ (-4 + 2 * δ) ≤
              (r (j + 1)) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hqone hexpE
          have hEsq : E ^ 2 ≤ A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ) := by
            rw [hEsqeq]
            exact mul_le_mul hcoeffE hpowE (by positivity) (by positivity)
          have hparts : M + E ^ 2 ≤ 2 * A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ) := by
            calc
              M + E ^ 2 ≤ A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ) +
                  A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ) := add_le_add (by rfl) hEsq
              _ = 2 * A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ) := by ring_nf
          have hscaled := weightedMass_scale_transfer (r (j + 1)) Cσ E M fprev
            (by positivity) hE hM hfprev hcompare hlarge
          have htrans : weightedMass (r (j + 1)) fprev ≤
              ENNReal.ofReal (Ktrans * A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ)) := by
            calc
              weightedMass (r (j + 1)) fprev ≤
                  ENNReal.ofReal (4 * Cσ ^ 2 * (M + E ^ 2)) := hscaled
              _ ≤ ENNReal.ofReal
                  (Ktrans * A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ)) :=
                ENNReal.ofReal_le_ofReal (by
                  calc
                    4 * Cσ ^ 2 * (M + E ^ 2) ≤
                        4 * Cσ ^ 2 *
                          (2 * A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ)) :=
                      mul_le_mul_of_nonneg_left hparts (by positivity)
                    _ = Ktrans * A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ) := by
                      dsimp [Ktrans]
                      ring_nf)
          have hgoodsmall : goodEvent p δ A₀ T (r (j + 1)) uL uM := hgoodq
          have hflow := hmass L hL T hT (r (j + 1)) hq10
            uL uM φL φM hsolL hsolM hgoodsmall (s (j + 1)) htnext (s j) htprev
          have hargq : 1 ≤ T + r (j + 1) := by linarith
          have hargqle : T + r (j + 1) ≤ 2 * r (j + 1) := by linarith
          have hlogqone : 1 ≤ Real.log (T + r (j + 1)) := by
            have hexp : Real.exp 1 ≤ T + r (j + 1) := by
              have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
              linarith
            calc
              1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
              _ ≤ Real.log (T + r (j + 1)) := Real.log_le_log (Real.exp_pos _) hexp
          have hlogP : Real.log (T + r (j + 1)) ^ p ≤
              Dlog * (r (j + 1)) ^ δ := by
            calc
              Real.log (T + r (j + 1)) ^ p ≤
                  (p / δ) ^ p * (T + r (j + 1)) ^ δ :=
                log_rpow_le (by linarith) hδ0 hargq
              _ ≤ (p / δ) ^ p * (2 * r (j + 1)) ^ δ :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by linarith) hargqle hδ0.le)
                  (by positivity)
              _ = Dlog * (r (j + 1)) ^ δ := by
                rw [Real.mul_rpow (by norm_num) hqpos.le]
                dsimp [Dlog]
                ring_nf
          let Src : ℝ := A₂ * (r (j + 1)) ^ (-1 + 8 * δ) *
            Real.log (T + r (j + 1)) ^ p
          let M₀ : ℝ := Ktrans * A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ)
          have hSrc : 0 ≤ Src := by dsimp [Src]; positivity
          have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
          have hSrcle : Src ≤ A₂ * Dlog * (r (j + 1)) ^ (-1 + 9 * δ) := by
            calc
              Src ≤ A₂ * (r (j + 1)) ^ (-1 + 8 * δ) *
                  (Dlog * (r (j + 1)) ^ δ) := by
                dsimp [Src]
                gcongr
              _ = A₂ * Dlog * (r (j + 1)) ^ (-1 + 9 * δ) := by
                calc
                  A₂ * (r (j + 1)) ^ (-1 + 8 * δ) *
                      (Dlog * (r (j + 1)) ^ δ) =
                      A₂ * Dlog *
                        ((r (j + 1)) ^ (-1 + 8 * δ) * (r (j + 1)) ^ δ) := by ring_nf
                  _ = A₂ * Dlog * (r (j + 1)) ^ (-1 + 8 * δ + δ) := by
                    rw [rpow_mul_add hqpos]
                  _ = A₂ * Dlog * (r (j + 1)) ^ (-1 + 9 * δ) := by
                    congr 1
                    ring_nf
          have hdt : |s (j + 1) - s j| ≤ τ₀ := by
            have hdt' : |s (j + 1) - s j| ≤ T / (J : ℝ) := by
              simpa [s] using timeGrid_step_le T t J j hJ ht
            exact hdt'.trans htime
          have hExpBound :
              Real.exp (A₂ * Real.log (T + r (j + 1)) ^ κ *
                |s (j + 1) - s j|) ≤ 2 * (r (j + 1)) ^ (1 / 40 : ℝ) := by
            have hlogκ : Real.log (T + r (j + 1)) ^ κ ≤ Real.log (T + r (j + 1)) := by
              simpa only [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le hlogqone hκle1
            have hlogle :
                A₂ * Real.log (T + r (j + 1)) ^ κ *
                    |s (j + 1) - s j| ≤ (1 / 40 : ℝ) * Real.log (2 * r (j + 1)) := by
              calc
                A₂ * Real.log (T + r (j + 1)) ^ κ *
                    |s (j + 1) - s j| ≤
                    A₂ * Real.log (T + r (j + 1)) *
                      |s (j + 1) - s j| := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hlogκ hA₂pos.le) (abs_nonneg _)
                _ ≤ A₂ * Real.log (T + r (j + 1)) * τ₀ :=
                  mul_le_mul_of_nonneg_left hdt (by positivity)
                _ ≤ A₂ * Real.log (2 * r (j + 1)) * τ₀ := by gcongr
                _ = (1 / 40 : ℝ) * Real.log (2 * r (j + 1)) := by
                  dsimp [τ₀]
                  field_simp [hA₂pos.ne']
            have h2qpos : 0 < 2 * r (j + 1) := by positivity
            have hfactor : (2 * r (j + 1)) ^ (1 / 40 : ℝ) ≤
                2 * (r (j + 1)) ^ (1 / 40 : ℝ) := by
              have htwo : (2 : ℝ) ^ (1 / 40 : ℝ) ≤ 2 := by
                calc
                  (2 : ℝ) ^ (1 / 40 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := by rw [Real.rpow_one]
              calc
                (2 * r (j + 1)) ^ (1 / 40 : ℝ) =
                    (2 : ℝ) ^ (1 / 40 : ℝ) * (r (j + 1)) ^ (1 / 40 : ℝ) :=
                  Real.mul_rpow (by norm_num) hqpos.le
                _ ≤ 2 * (r (j + 1)) ^ (1 / 40 : ℝ) := by
                  exact mul_le_mul_of_nonneg_right
                    htwo
                    (Real.rpow_nonneg hqpos.le _)
            calc
              Real.exp (A₂ * Real.log (T + r (j + 1)) ^ κ *
                  |s (j + 1) - s j|) ≤
                  Real.exp ((1 / 40 : ℝ) * Real.log (2 * r (j + 1))) :=
                Real.exp_le_exp.mpr hlogle
              _ = (2 * r (j + 1)) ^ (1 / 40 : ℝ) := by
                rw [Real.rpow_def_of_pos h2qpos]
                congr 1
                ring_nf
              _ ≤ 2 * (r (j + 1)) ^ (1 / 40 : ℝ) := hfactor
          have hpow1 : (r (j + 1)) ^ (-39 / 40 : ℝ) ≤
              (r (j + 1)) ^ (-(1 / 2 : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le hqone
            norm_num
          have hexpSrc : -1 + 9 * δ + 1 / 40 ≤ -(1 / 2 : ℝ) := by linarith
          have hpow2 : (r (j + 1)) ^ (-1 + 9 * δ + 1 / 40) ≤
              (r (j + 1)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hqone hexpSrc
          have hcoeff1 : 2 * Ktrans * A₃ ^ (j + 2) ≤ A₃ ^ (j + 3) / 2 := by
            have hsmallcoef : 2 * Ktrans ≤ A₃ / 2 := by
              calc
                2 * Ktrans = (4 * Ktrans) / 2 := by ring_nf
                _ ≤ A₃ / 2 := by gcongr
            have hstep : A₃ ^ (j + 3) = A₃ ^ (j + 2) * A₃ :=
              pow_succ_add_two A₃ j
            calc
              2 * Ktrans * A₃ ^ (j + 2) ≤ (A₃ / 2) * A₃ ^ (j + 2) :=
                mul_le_mul_of_nonneg_right hsmallcoef (by positivity)
              _ = A₃ ^ (j + 3) / 2 := by rw [hstep]; ring_nf
          have hA₃step : A₃ ≤ A₃ ^ (j + 3) := by
            have hpow : 1 ≤ A₃ ^ (j + 2) := one_le_pow_real hA₃one (j + 2)
            rw [pow_succ_add_two]
            calc
              A₃ = 1 * A₃ := by ring_nf
              _ ≤ A₃ ^ (j + 2) * A₃ := mul_le_mul_of_nonneg_right hpow hA₃nonneg
          have hcoeff2 : 2 * A₂ * Dlog ≤ A₃ ^ (j + 3) / 2 := by
            have hsmallcoef : 2 * A₂ * Dlog ≤ A₃ / 2 := by
              calc
                2 * A₂ * Dlog = (4 * A₂ * Dlog) / 2 := by ring_nf
                _ ≤ A₃ / 2 := by gcongr
            calc
              2 * A₂ * Dlog ≤ A₃ / 2 := hsmallcoef
              _ ≤ A₃ ^ (j + 3) / 2 := by gcongr
          have hterm1 :
              2 * Ktrans * A₃ ^ (j + 2) * (r (j + 1)) ^ (-39 / 40 : ℝ) ≤
                A₃ ^ (j + 3) / 2 * (r (j + 1)) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul hcoeff1 hpow1 (by positivity) (by positivity)
          have hterm2 :
              2 * A₂ * Dlog * (r (j + 1)) ^ (-1 + 9 * δ + 1 / 40) ≤
                A₃ ^ (j + 3) / 2 * (r (j + 1)) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul hcoeff2 hpow2 (by positivity) (by positivity)
          have hprod : 2 * (r (j + 1)) ^ (1 / 40 : ℝ) * (M₀ + Src) ≤
              A₃ ^ (j + 3) * (r (j + 1)) ^ (-(1 / 2 : ℝ)) := by
            calc
              2 * (r (j + 1)) ^ (1 / 40 : ℝ) * (M₀ + Src) =
                  2 * (r (j + 1)) ^ (1 / 40 : ℝ) * M₀ +
                    2 * (r (j + 1)) ^ (1 / 40 : ℝ) * Src := by ring_nf
              _ ≤ 2 * (r (j + 1)) ^ (1 / 40 : ℝ) *
                    (Ktrans * A₃ ^ (j + 2) * (r (j + 1)) ^ (-1 : ℝ)) +
                  2 * (r (j + 1)) ^ (1 / 40 : ℝ) *
                    (A₂ * Dlog * (r (j + 1)) ^ (-1 + 9 * δ)) := by
                dsimp [M₀]
                exact add_le_add (by rfl)
                  (mul_le_mul_of_nonneg_left hSrcle (by positivity))
              _ = 2 * Ktrans * A₃ ^ (j + 2) *
                    (r (j + 1)) ^ (-39 / 40 : ℝ) +
                  2 * A₂ * Dlog *
                    (r (j + 1)) ^ (-1 + 9 * δ + 1 / 40) := by
                calc
                  _ = 2 * Ktrans * A₃ ^ (j + 2) *
                        ((r (j + 1)) ^ (1 / 40 : ℝ) *
                          (r (j + 1)) ^ (-1 : ℝ)) +
                      2 * A₂ * Dlog *
                        ((r (j + 1)) ^ (1 / 40 : ℝ) *
                          (r (j + 1)) ^ (-1 + 9 * δ)) := by ring_nf
                  _ = 2 * Ktrans * A₃ ^ (j + 2) *
                        (r (j + 1)) ^ ((1 / 40 : ℝ) + (-1 : ℝ)) +
                      2 * A₂ * Dlog *
                        (r (j + 1)) ^ ((1 / 40 : ℝ) + (-1 + 9 * δ)) := by
                    rw [rpow_mul_add hqpos, rpow_mul_add hqpos]
                  _ = _ := by
                    rw [show (1 / 40 : ℝ) + (-1 : ℝ) = -39 / 40 by norm_num]
                    rw [show (1 / 40 : ℝ) + (-1 + 9 * δ) =
                      -1 + 9 * δ + 1 / 40 by ring_nf]
              _ ≤ A₃ ^ (j + 3) / 2 * (r (j + 1)) ^ (-(1 / 2 : ℝ)) +
                    A₃ ^ (j + 3) / 2 * (r (j + 1)) ^ (-(1 / 2 : ℝ)) :=
                add_le_add hterm1 hterm2
              _ = A₃ ^ (j + 3) * (r (j + 1)) ^ (-(1 / 2 : ℝ)) := by ring_nf
          have hinner : weightedMass (r (j + 1)) fprev + ENNReal.ofReal Src ≤
              ENNReal.ofReal (M₀ + Src) := by
            calc
              weightedMass (r (j + 1)) fprev + ENNReal.ofReal Src ≤
                  ENNReal.ofReal M₀ + ENNReal.ofReal Src := add_le_add htrans le_rfl
              _ = ENNReal.ofReal (M₀ + Src) :=
                (ENNReal.ofReal_add hM₀ hSrc).symm
          have hfinal : weightedMass (r (j + 1)) fnext ≤
              ENNReal.ofReal
                (A₃ ^ (j + 3) * (r (j + 1)) ^ (-(1 / 2 : ℝ))) := by
            calc
              weightedMass (r (j + 1)) fnext ≤
                  ENNReal.ofReal
                    (Real.exp (A₂ * Real.log (T + r (j + 1)) ^ κ *
                      |s (j + 1) - s j|)) *
                    (weightedMass (r (j + 1)) fprev + ENNReal.ofReal Src) := hflow
              _ ≤ ENNReal.ofReal
                    (Real.exp (A₂ * Real.log (T + r (j + 1)) ^ κ *
                      |s (j + 1) - s j|)) * ENNReal.ofReal (M₀ + Src) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
              _ = ENNReal.ofReal
                    (Real.exp (A₂ * Real.log (T + r (j + 1)) ^ κ *
                      |s (j + 1) - s j|) * (M₀ + Src)) := by
                rw [ENNReal.ofReal_mul (by positivity)]
              _ ≤ ENNReal.ofReal (2 * (r (j + 1)) ^ (1 / 40 : ℝ) * (M₀ + Src)) :=
                ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right hExpBound (by positivity))
              _ ≤ _ := ENNReal.ofReal_le_ofReal hprod
          have hfinal' := hfinal
          rw [show j + 3 = (j + 1) + 2 by omega] at hfinal'
          exact hfinal'
    have hlast := hstate J le_rfl
    have hrJ : r J = R := by
      dsimp [r]
      rw [Nat.sub_self, pow_zero, pow_one]
    have hsJ : s J = t := by
      dsimp [s]
      field_simp [hJpos.ne']
    simpa [hrJ, hsJ] using hlast
  · have hRT : R < T := lt_of_not_ge hTR
    have hTleJ : T ≤ (J : ℝ) := by
      have hratio : T / (J : ℝ) ≤ 1 := htime.trans hτ₀le1
      calc
        T = (T / (J : ℝ)) * (J : ℝ) := by field_simp [hJpos.ne']
        _ ≤ 1 * (J : ℝ) := mul_le_mul_of_nonneg_right hratio hJpos.le
        _ = (J : ℝ) := by ring_nf
    have hlow : ∀ x, ‖lowPass R (fun y ↦ uL (t, y) - uM (t, y)) x‖ ≤
        Cgood * Real.log (T + R + jp x) ^ γ := by
      intro x
      exact hgoodLow T hT R hR uL uM hgood t ht R (by linarith) x
    have hcrude := weightedMass_crude_of_goodEvent p δ A₀ γ Cgood Cnorm T R hA₀
      hγ0 hγeq hCgood h2γ hCnorm hT hR uL uM hgood t ht hlow hlogBound
    have hcrude' : weightedMass R (fun y ↦ uL (t, y) - uM (t, y)) ≤
        ENNReal.ofReal (Kcrude * R * T) := by
      calc
        weightedMass R (fun y ↦ uL (t, y) - uM (t, y)) ≤
            ENNReal.ofReal ((Cnorm * Cgood) ^ 2 * R * (T + 2 * R)) := hcrude
        _ ≤ ENNReal.ofReal (Kcrude * R * T) := ENNReal.ofReal_le_ofReal (by
          have hsum : T + 2 * R ≤ 3 * T := by linarith
          calc
            (Cnorm * Cgood) ^ 2 * R * (T + 2 * R) ≤
                (Cnorm * Cgood) ^ 2 * R * (3 * T) := by gcongr
            _ = Kcrude * R * T := by dsimp [Kcrude]; ring_nf)
    have hRpow : R ^ (3 / 2 : ℝ) ≤ T ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hRT.le (by norm_num)
    have hTpow : T ^ (3 / 2 : ℝ) ≤ T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hcube : R ^ (3 / 2 : ℝ) * T ≤ (J : ℝ) ^ 3 := by
      calc
        R ^ (3 / 2 : ℝ) * T ≤ T ^ (3 / 2 : ℝ) * T :=
          mul_le_mul_of_nonneg_right hRpow (by linarith)
        _ ≤ T ^ (2 : ℝ) * T := mul_le_mul_of_nonneg_right hTpow (by linarith)
        _ = T ^ (2 : ℕ) * T := congrArg (fun x : ℝ ↦ x * T) (Real.rpow_natCast T 2)
        _ = T ^ 3 := by ring_nf
        _ ≤ (J : ℝ) ^ 3 := by gcongr
    have hJcube : (J : ℝ) ^ 3 ≤ 8 ^ J := by
      have hnat : (J : ℝ) ≤ (2 : ℝ) ^ J := nat_le_two_pow J
      calc
        (J : ℝ) ^ 3 ≤ ((2 : ℝ) ^ J) ^ 3 := by gcongr
        _ = 8 ^ J := by
          calc
            ((2 : ℝ) ^ J) ^ 3 = (2 : ℝ) ^ (J * 3) := by rw [← pow_mul]
            _ = (2 : ℝ) ^ (3 * J) := by rw [Nat.mul_comm]
            _ = ((2 : ℝ) ^ 3) ^ J := by rw [pow_mul]
            _ = 8 ^ J := by norm_num
    have hA₃pow : (8 : ℝ) ^ J ≤ A₃ ^ J := by
      gcongr
    have hcoeff : Kcrude * R ^ (3 / 2 : ℝ) * T ≤ A₃ ^ (J + 2) := by
      have hA₃sq : A₃ ≤ A₃ ^ 2 := by
        calc
          A₃ = A₃ * 1 := by ring_nf
          _ ≤ A₃ * A₃ := mul_le_mul_of_nonneg_left hA₃one hA₃nonneg
          _ = A₃ ^ 2 := by rw [pow_two]
      calc
        Kcrude * R ^ (3 / 2 : ℝ) * T =
            Kcrude * (R ^ (3 / 2 : ℝ) * T) := by ring_nf
        _ ≤ A₃ * (R ^ (3 / 2 : ℝ) * T) :=
          mul_le_mul_of_nonneg_right hA₃Kcrude (by positivity)
        _ ≤ A₃ * (J : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hcube hA₃nonneg
        _ ≤ A₃ * 8 ^ J := by gcongr
        _ ≤ A₃ * A₃ ^ J := by gcongr
        _ ≤ A₃ ^ 2 * A₃ ^ J := by gcongr
        _ = A₃ ^ (J + 2) := by rw [pow_add, pow_two]; ring_nf
    have hcrudeBound : Kcrude * R * T ≤
        A₃ ^ (J + 2) * R ^ (-(1 / 2 : ℝ)) := by
      have hpow : R ^ (3 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) = R := by
        rw [rpow_mul_add (by linarith : 0 < R)]
        norm_num
      calc
        Kcrude * R * T =
            (Kcrude * R ^ (3 / 2 : ℝ) * T) * R ^ (-(1 / 2 : ℝ)) := by
          calc
            Kcrude * R * T = Kcrude *
                (R ^ (3 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))) * T := by rw [hpow]
            _ = (Kcrude * R ^ (3 / 2 : ℝ) * T) * R ^ (-(1 / 2 : ℝ)) := by ring_nf
        _ ≤ A₃ ^ (J + 2) * R ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (by linarith) _)
    exact hcrude'.trans (ENNReal.ofReal_le_ofReal hcrudeBound)

end InfiniteVolume

end
