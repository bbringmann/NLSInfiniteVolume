module

public import InfiniteVolume.LittlewoodPaley.Weighted
public import InfiniteVolume.LittlewoodPaley.Commutator
public import InfiniteVolume.Difference.GoodEvent
public import InfiniteVolume.NLS.Nonlinearity
public import InfiniteVolume.LittlewoodPaley.HolderEstimates

import InfiniteVolume.LittlewoodPaley.Reproducing
import InfiniteVolume.LittlewoodPaley.PRWeight
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The high-frequency nonlinear contribution to the difference estimate

The three-term decomposition in Case 2b, including the nonzero transition-frequency term.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace InfiniteVolume

private theorem jp_ge_one (x : ℝ) : 1 ≤ jp x := by
  have hs : jp x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ jp x := Real.sqrt_nonneg _
  nlinarith only [hs, hn, sq_nonneg x]

private theorem jp_pos (x : ℝ) : 0 < jp x := zero_lt_one.trans_le (jp_ge_one x)

private theorem one_le_log (S : ℝ) (hS : 10 ≤ S) (x : ℝ) :
    1 ≤ Real.log (S + jp x) := by
  apply (Real.le_log_iff_exp_le (by linarith only [hS, jp_pos x])).2
  exact Real.exp_one_lt_three.le.trans (by linarith only [hS, jp_ge_one x])

private theorem lowPassD_zero_fun (N : ℝ) (f : ℝ → ℂ) : lowPassD 0 N f = lowPass N f :=
  funext (lowPassD_zero N f)

private theorem weightedL1_conj (D : ℝ) (f : ℝ → ℂ) :
    weightedL1 D (fun x ↦ starRingEnd ℂ (f x)) = weightedL1 D f := by
  unfold weightedL1
  apply lintegral_congr
  intro x
  congr 1
  exact RCLike.enorm_conj (f x)

private theorem lowPassD_one_conj (N : ℝ) (hN : 0 < N) (D : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 D f < ⊤) (x : ℝ) :
    lowPassD 1 N (fun y ↦ starRingEnd ℂ (f y)) x = starRingEnd ℂ (lowPassD 1 N f x) := by
  have hwc : weightedL1 D (fun y ↦ starRingEnd ℂ (f y)) < ⊤ := by
    rw [weightedL1_conj]
    exact hw
  have hd := hasDerivAt_lowPassD 0 N hN D f hf hw x
  have hc := hasDerivAt_lowPassD 0 N hN D (fun y ↦ starRingEnd ℂ (f y)) hf.star hwc x
  rw [lowPassD_zero_fun] at hd hc
  have heq : lowPass N (fun y ↦ starRingEnd ℂ (f y)) =
      fun y ↦ starRingEnd ℂ (lowPass N f y) := funext (lowPass_conj N f)
  rw [heq] at hc
  exact hc.unique hd.star

private theorem norm_base_coefficient_le (p : ℝ) (hp : 3 ≤ p) (Q : ℂ → ℂ → ℂ)
    (hQ : Q = nlsQplus p ∨ Q = nlsQminus p) (a b : ℂ) :
    ‖Q a b‖ ≤ (p + 1) / 2 * (‖a‖ + ‖b‖) ^ (p - 1) := by
  rcases hQ with rfl | rfl
  · exact norm_nlsQplus_le p hp a b
  · exact (norm_nlsQminus_le p hp a b).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _))

private theorem coefficient_log_bound_scalar (p : ℝ) (hp : 3 ≤ p) (A l : ℝ)
    (hA : 1 ≤ A) (hl : 1 ≤ l) (Q : ℂ → ℂ → ℂ)
    (hQ : Q = nlsQplus p ∨ Q = nlsQminus p) (a b : ℂ)
    (ha : ‖a‖ ≤ A * l ^ (2 / (p + 3))) (hb : ‖b‖ ≤ A * l ^ (2 / (p + 3))) :
    ‖Q a b‖ ≤ ((p + 1) / 2 * (2 * A) ^ (p - 1)) * l ^ (p - 1) := by
  have hpow : l ^ (2 / (p + 3)) ≤ l := by
    calc
      _ ≤ l ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl
        ((div_le_one (by linarith)).mpr (by linarith))
      _ = l := Real.rpow_one _
  have hab : ‖a‖ + ‖b‖ ≤ (2 * A) * l := by
    have he := mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hA)
    linarith only [ha, hb, he]
  calc
    ‖Q a b‖ ≤ (p + 1) / 2 * (‖a‖ + ‖b‖) ^ (p - 1) :=
      norm_base_coefficient_le p hp Q hQ a b
    _ ≤ (p + 1) / 2 * ((2 * A) * l) ^ (p - 1) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact Real.rpow_le_rpow (by positivity) hab (by linarith)
    _ = _ := by
      rw [Real.mul_rpow (by linarith) (zero_le_one.trans hl)]
      ring

private theorem continuous_base_coefficient (p : ℝ) (hp : 3 ≤ p) (Q : ℂ → ℂ → ℂ)
    (hQ : Q = nlsQplus p ∨ Q = nlsQminus p) (uL uM : C(ℝ × ℝ, ℂ)) (t : ℝ) :
    Continuous (fun x ↦ Q (uL (t, x)) (uM (t, x))) := by
  have hL : Continuous (fun x ↦ uL (t, x)) :=
    uL.continuous.comp (continuous_const.prodMk continuous_id)
  have hM : Continuous (fun x ↦ uM (t, x)) :=
    uM.continuous.comp (continuous_const.prodMk continuous_id)
  rcases hQ with rfl | rfl
  · exact (continuous_nlsQplus p hp).comp (f := fun x : ℝ ↦ (uL (t, x), uM (t, x)))
      (hL.prodMk hM)
  · exact (continuous_nlsQminus p hp).comp (f := fun x : ℝ ↦ (uL (t, x), uM (t, x)))
      (hL.prodMk hM)

private theorem coefficient_weightedL1_lt_top (p : ℝ) (hp : 3 ≤ p) (δ A T R : ℝ)
    (hA : 1 ≤ A) (hT : 1 ≤ T) (hR : 10 ≤ R) (uL uM : C(ℝ × ℝ, ℂ))
    (h : goodEvent p δ A T R uL uM) (Q : ℂ → ℂ → ℂ)
    (hQ : Q = nlsQplus p ∨ Q = nlsQminus p) (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
    weightedL1 2 (fun x ↦ Q (uL (t, x)) (uM (t, x))) < ⊤ := by
  obtain ⟨C, _, hC⟩ := weightedL1_le_of_norm_le_log 2 (p - 1) le_rfl (by linarith)
  have hg (x : ℝ) := coefficient_log_bound_scalar p hp A (Real.log (T + R + jp x)) hA
    (one_le_log (T + R) (by linarith) x) Q hQ _ _ (h.1.1 t ht x) (h.2.1 t ht x)
  exact (hC (T + R) (by linarith) ((p + 1) / 2 * (2 * A) ^ (p - 1)) (by positivity)
    _ hg).trans_lt ENNReal.ofReal_lt_top

private theorem good_lowPass_coefficient_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R → ∀ uL uM : C(ℝ × ℝ, ℂ),
      goodEvent p δ A T R uL uM → ∀ Q : ℂ → ℂ → ℂ,
      (Q = nlsQplus p ∨ Q = fun a b ↦ starRingEnd ℂ (nlsQminus p a b)) →
      ∀ t ∈ Set.Icc (-T) T, ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ,
        ‖lowPass N (fun y ↦ Q (uL (t, y)) (uM (t, y))) x‖ ≤
          C * Real.log (T + R + jp x) ^ (2 * (p - 1) / (p + 3)) := by
  obtain ⟨C, hC, hb⟩ := good_lowPass_Q_le p hp δ hδ0 hδ A hA
  refine ⟨C, hC, ?_⟩
  intro T hT R hR uL uM h Q hQ t ht N hN x
  rcases hQ with rfl | rfl
  · exact hb T hT R hR uL uM h _ (Or.inl rfl) t ht N hN x
  · simpa only [lowPass_conj, Complex.norm_conj] using
      hb T hT R hR uL uM h _ (Or.inr rfl) t ht N hN x

private theorem good_highPass_coefficient_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R → ∀ uL uM : C(ℝ × ℝ, ℂ),
      goodEvent p δ A T R uL uM → ∀ Q : ℂ → ℂ → ℂ,
      (Q = nlsQplus p ∨ Q = fun a b ↦ starRingEnd ℂ (nlsQminus p a b)) →
      ∀ t ∈ Set.Icc (-T) T, ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ,
        N ^ (1 / 2 - δ) * ‖Q (uL (t, x)) (uM (t, x)) -
          lowPass N (fun y ↦ Q (uL (t, y)) (uM (t, y))) x‖ ≤
          C * Real.log (T + R + jp x) ^ ((p - 1) / 2) := by
  obtain ⟨C, hC, hb⟩ := good_highPass_Q_le p hp δ hδ0 hδ A hA
  refine ⟨C, hC, ?_⟩
  intro T hT R hR uL uM h Q hQ t ht N hN x
  rcases hQ with rfl | rfl
  · exact hb T hT R hR uL uM h _ (Or.inl rfl) t ht N hN x
  · rw [lowPass_conj, ← map_sub, Complex.norm_conj]
    exact hb T hT R hR uL uM h _ (Or.inr rfl) t ht N hN x

private theorem good_lowPassD_coefficient_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R → ∀ uL uM : C(ℝ × ℝ, ℂ),
      goodEvent p δ A T R uL uM → ∀ Q : ℂ → ℂ → ℂ,
      (Q = nlsQplus p ∨ Q = fun a b ↦ starRingEnd ℂ (nlsQminus p a b)) →
      ∀ t ∈ Set.Icc (-T) T, ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ,
        N ^ (-(1 / 2 : ℝ) - δ) *
          ‖lowPassD 1 N (fun y ↦ Q (uL (t, y)) (uM (t, y))) x‖ ≤
          C * Real.log (T + R + jp x) ^ ((p - 1) / 2) := by
  obtain ⟨C, hC, hb⟩ := good_lowPassD_Q_le p hp δ hδ0 hδ A hA
  refine ⟨C, hC, ?_⟩
  intro T hT R hR uL uM h Q hQ t ht N hN x
  rcases hQ with rfl | rfl
  · exact hb T hT R hR uL uM h _ (Or.inl rfl) t ht N hN x
  · rw [lowPassD_one_conj N (by linarith) 2 _
      (continuous_base_coefficient p hp _ (Or.inr rfl) uL uM t).aestronglyMeasurable
      (coefficient_weightedL1_lt_top p hp δ A T R hA hT hR uL uM h _ (Or.inr rfl) t ht),
      Complex.norm_conj]
    exact hb T hT R hR uL uM h _ (Or.inr rfl) t ht N hN x

private theorem log_weight_scalar (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S : ℝ, 10 ≤ S → ∀ j : ℝ, 1 ≤ j →
      j ^ (-δ) * Real.log (S + j) ^ κ ≤ C * Real.log S ^ κ := by
  let ε := δ / (κ + 1)
  let K := 1 + 2 ^ ε / ε
  have hε : 0 < ε := div_pos hδ (by linarith)
  have hK : 1 ≤ K := by
    exact le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (by norm_num) ε) hε.le)
  have hpower : ε * κ ≤ δ := by
    have heq : ε * (κ + 1) = δ := by dsimp [ε]; field_simp
    nlinarith only [heq, hε.le]
  refine ⟨K ^ κ, Real.one_le_rpow hK hκ, fun S hS j hj ↦ ?_⟩
  have hSpos : 0 < S := by linarith
  have hjpos : 0 < j := zero_lt_one.trans_le hj
  have hlogS : 1 ≤ Real.log S :=
    (Real.le_log_iff_exp_le hSpos).mpr
      (Real.exp_one_lt_three.le.trans (by linarith))
  have harg : S + j ≤ S * (1 + j) := by nlinarith only [hS, hj]
  have hsum := Real.log_le_log (by linarith : 0 < S + j) harg
  rw [Real.log_mul hSpos.ne' (by positivity : 1 + j ≠ 0)] at hsum
  have hlj : Real.log (1 + j) ≤ (2 ^ ε / ε) * j ^ ε := by
    calc
      _ ≤ (1 + j) ^ ε / ε := Real.log_le_rpow_div (by positivity) hε
      _ ≤ (2 * j) ^ ε / ε := by gcongr; linarith only [hj]
      _ = _ := by rw [Real.mul_rpow (by norm_num) hjpos.le]; ring
  have hjε : 1 ≤ j ^ ε := Real.one_le_rpow hj hε.le
  have hlog : Real.log (S + j) ≤ Real.log S * (K * j ^ ε) := by
    have hcoef : 0 ≤ 2 ^ ε / ε := by positivity
    calc
      _ ≤ Real.log S + (2 ^ ε / ε) * j ^ ε := hsum.trans (add_le_add le_rfl hlj)
      _ ≤ Real.log S * j ^ ε + Real.log S * ((2 ^ ε / ε) * j ^ ε) := by
        apply add_le_add
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hjε (by linarith : 0 ≤ Real.log S)
        · simpa only [one_mul] using mul_le_mul_of_nonneg_right hlogS
            (mul_nonneg hcoef (Real.rpow_nonneg hjpos.le ε))
      _ = _ := by dsimp [K]; ring
  have hlogpos : 0 ≤ Real.log (S + j) := Real.log_nonneg (by linarith)
  have hraised := Real.rpow_le_rpow hlogpos hlog hκ
  have heq : (Real.log S * (K * j ^ ε)) ^ κ =
      K ^ κ * Real.log S ^ κ * j ^ (ε * κ) := by
    rw [Real.mul_rpow (by linarith) (by positivity),
      Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hjpos.le]
    ring
  rw [heq] at hraised
  have hp : j ^ (-δ) * j ^ (ε * κ) ≤ 1 := by
    rw [← Real.rpow_add hjpos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hj (by linarith only [hpower])
  calc
    j ^ (-δ) * Real.log (S + j) ^ κ ≤
        j ^ (-δ) * (K ^ κ * Real.log S ^ κ * j ^ (ε * κ)) :=
      mul_le_mul_of_nonneg_left hraised (Real.rpow_nonneg hjpos.le _)
    _ = (K ^ κ * Real.log S ^ κ) * (j ^ (-δ) * j ^ (ε * κ)) := by ring
    _ ≤ K ^ κ * Real.log S ^ κ := by
      exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (mul_one _)

private theorem weightedSup_log_bound (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S : ℝ, 10 ≤ S → ∀ B : ℝ, 0 ≤ B → ∀ f : ℝ → ℂ,
      (∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ κ) →
      weightedSup (fun x ↦ jp x ^ (-δ)) f ≤ ENNReal.ofReal (C * B * Real.log S ^ κ) := by
  obtain ⟨C, hC, hb⟩ := log_weight_scalar δ κ hδ hκ
  refine ⟨C, hC, fun S hS B hB f hf ↦ ?_⟩
  apply iSup_le
  intro x
  change ENNReal.ofReal (jp x ^ (-δ)) * ‖f x‖ₑ ≤ _
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (jp_pos x).le _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    jp x ^ (-δ) * ‖f x‖ ≤ jp x ^ (-δ) * (B * Real.log (S + jp x) ^ κ) :=
      mul_le_mul_of_nonneg_left (hf x) (Real.rpow_nonneg (jp_pos x).le _)
    _ = B * (jp x ^ (-δ) * Real.log (S + jp x) ^ κ) := by ring
    _ ≤ B * (C * Real.log S ^ κ) := mul_le_mul_of_nonneg_left (hb S hS _ (jp_ge_one x)) hB
    _ = _ := by ring

private theorem rpow_mul_le_cancel (R a X Y : ℝ) (hR : 0 < R) (h : R ^ a * X ≤ Y) :
    X ≤ R ^ (-a) * Y := by
  have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hR.le (-a))
  rw [← mul_assoc, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, one_mul] at hh
  exact hh

private theorem weightedL1_log_lt_top (κ S B : ℝ) (hκ : 0 ≤ κ) (hS : 10 ≤ S)
    (hB : 0 ≤ B) (f : ℝ → ℂ) (hf : ∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ κ) :
    weightedL1 2 f < ⊤ := by
  obtain ⟨C, _, hC⟩ := weightedL1_le_of_norm_le_log 2 κ le_rfl hκ
  exact (hC S hS B hB f hf).trans_lt ENNReal.ofReal_lt_top

private theorem continuous_lowPass_of_log_bound (κ S B : ℝ) (hκ : 0 ≤ κ) (hS : 10 ≤ S)
    (hB : 0 ≤ B) (f : ℝ → ℂ) (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ κ) (N : ℝ) (hN : 0 < N) :
    Continuous (lowPass N f) := by
  rw [← lowPassD_zero_fun]
  exact continuous_lowPassD 0 N hN 2 f hf.aestronglyMeasurable
    (weightedL1_log_lt_top κ S B hκ hS hB f hb)

private theorem continuous_coefficient (p : ℝ) (hp : 3 ≤ p) (Q : ℂ → ℂ → ℂ)
    (hQ : Q = nlsQplus p ∨ Q = fun a b ↦ starRingEnd ℂ (nlsQminus p a b))
    (uL uM : C(ℝ × ℝ, ℂ)) (t : ℝ) :
    Continuous (fun x ↦ Q (uL (t, x)) (uM (t, x))) := by
  rcases hQ with rfl | rfl
  · exact continuous_base_coefficient p hp _ (Or.inl rfl) uL uM t
  · exact (continuous_base_coefficient p hp _ (Or.inr rfl) uL uM t).star

private theorem coefficient_weightedL1_conj_lt_top (p : ℝ) (hp : 3 ≤ p) (δ A T R : ℝ)
    (hA : 1 ≤ A) (hT : 1 ≤ T) (hR : 10 ≤ R) (uL uM : C(ℝ × ℝ, ℂ))
    (h : goodEvent p δ A T R uL uM) (Q : ℂ → ℂ → ℂ)
    (hQ : Q = nlsQplus p ∨ Q = fun a b ↦ starRingEnd ℂ (nlsQminus p a b))
    (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
    weightedL1 2 (fun x ↦ Q (uL (t, x)) (uM (t, x))) < ⊤ := by
  rcases hQ with rfl | rfl
  · exact coefficient_weightedL1_lt_top p hp δ A T R hA hT hR uL uM h _ (Or.inl rfl) t ht
  · rw [weightedL1_conj]
    exact coefficient_weightedL1_lt_top p hp δ A T R hA hT hR uL uM h _ (Or.inr rfl) t ht

private theorem commutator_scale_identity (R l p δ C K D A B : ℝ)
    (hR : 0 < R) (hl : 0 < l) :
    (C * R ^ (-(1 / 2 : ℝ) + 2 * δ)) *
        (K * (A * R ^ (1 / 2 + δ)) * l ^ ((p - 1) / 2)) *
        (D * (B * R ^ (-(1 / 2 : ℝ) + δ)) * l ^ (1 / 2 : ℝ)) =
      (C * K * D * A * B) * R ^ (-(1 / 2 : ℝ) + 4 * δ) * l ^ (p / 2) := by
  calc
    _ = (C * K * D * A * B) *
        ((R ^ (-(1 / 2 : ℝ) + 2 * δ) * R ^ (1 / 2 + δ)) *
          R ^ (-(1 / 2 : ℝ) + δ)) * (l ^ ((p - 1) / 2) * l ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hR, ← Real.rpow_add hR, ← Real.rpow_add hl]
      congr 2 <;> congr 1 <;> ring

private theorem good_commutator_highPass_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R → ∀ uL uM : C(ℝ × ℝ, ℂ),
      goodEvent p δ A T R uL uM → ∀ Q : ℂ → ℂ → ℂ,
      (Q = nlsQplus p ∨ Q = fun a b ↦ starRingEnd ℂ (nlsQminus p a b)) →
      ∀ t ∈ Set.Icc (-T) T,
        sigmaL2 R (fun x ↦
          lowPass R (fun y ↦ lowPass R (fun z ↦ Q (uL (t, z)) (uM (t, z))) y *
            ((uL (t, y) - uM (t, y)) - lowPass R (fun z ↦ uL (t, z) - uM (t, z)) y)) x -
          lowPass R (fun y ↦ Q (uL (t, y)) (uM (t, y))) x *
            lowPass R (fun y ↦ (uL (t, y) - uM (t, y)) -
              lowPass R (fun z ↦ uL (t, z) - uM (t, z)) y) x) ≤
          ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 4 * δ) * Real.log (T + R) ^ (p / 2)) := by
  obtain ⟨Cc, hCc, hc⟩ := sigmaL2_commutator_le δ hδ0
  obtain ⟨Cq, hCq, hq⟩ := good_lowPassD_coefficient_le p hp δ hδ0 hδ A hA
  obtain ⟨Cw, hCw, hw⟩ := good_highPass_diff_le p hp δ hδ0 hδ A hA
  obtain ⟨Kq, hKq, hkq⟩ := weightedSup_log_bound δ ((p - 1) / 2) hδ0 (by linarith)
  obtain ⟨Kw, hKw, hkw⟩ := weightedSup_log_bound δ (1 / 2) hδ0 (by norm_num)
  let C := Cc * Kq * Kw * Cq * Cw
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro T hT R hR uL uM h Q hQ t ht
  have hRpos : 0 < R := by linarith
  have hS : 10 ≤ T + R := by linarith
  have hlogpos : 0 < Real.log (T + R) := Real.log_pos (by linarith)
  let w := fun y ↦ uL (t, y) - uM (t, y)
  let q := fun y ↦ Q (uL (t, y)) (uM (t, y))
  let g := fun y ↦ w y - lowPass R w y
  let ql := lowPass R q
  have hwc : Continuous w :=
    (uL.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (uM.continuous.comp (continuous_const.prodMk continuous_id))
  have hwb (x : ℝ) : ‖w x‖ ≤ (2 * A) * Real.log (T + R + jp x) ^ (2 / (p + 3)) := by
    exact (norm_sub_le _ _).trans (by linarith only [h.1.1 t ht x, h.2.1 t ht x])
  have hwl := continuous_lowPass_of_log_bound (2 / (p + 3)) (T + R) (2 * A)
    (by positivity) hS (by linarith) w hwc hwb R hRpos
  have hgc : Continuous g := hwc.sub hwl
  have hqc := continuous_coefficient p hp Q hQ uL uM t
  have hqw := coefficient_weightedL1_conj_lt_top p hp δ A T R hA hT hR uL uM h Q hQ t ht
  have hqd (x : ℝ) : HasDerivAt ql (lowPassD 1 R q x) x := by
    have hh := hasDerivAt_lowPassD 0 R hRpos 2 q hqc.aestronglyMeasurable hqw x
    rw [lowPassD_zero_fun] at hh
    exact hh
  have hQdiff : Differentiable ℝ ql := fun x ↦ (hqd x).differentiableAt
  have hbq (x : ℝ) : ‖deriv ql x‖ ≤
      (Cq * R ^ (1 / 2 + δ)) * Real.log (T + R + jp x) ^ ((p - 1) / 2) := by
    rw [(hqd x).deriv]
    have hh := rpow_mul_le_cancel R (-(1 / 2 : ℝ) - δ) _ _ hRpos
      (hq T hT R hR uL uM h Q hQ t ht R (by linarith) x)
    rw [show -(-(1 / 2 : ℝ) - δ) = 1 / 2 + δ by ring] at hh
    simpa only [mul_left_comm, mul_assoc] using hh
  have hbg (x : ℝ) : ‖g x‖ ≤ (Cw * R ^ (-(1 / 2 : ℝ) + δ)) *
      Real.log (T + R + jp x) ^ (1 / 2 : ℝ) := by
    have hh := rpow_mul_le_cancel R (1 / 2 - δ) _ _ hRpos
      (hw T hT R hR uL uM h t ht R (by linarith) x)
    rw [show -(1 / 2 - δ) = -(1 / 2 : ℝ) + δ by ring] at hh
    simpa only [mul_left_comm, mul_assoc] using hh
  have hWq := hkq (T + R) hS (Cq * R ^ (1 / 2 + δ)) (by positivity) (deriv ql) hbq
  have hWg := hkw (T + R) hS (Cw * R ^ (-(1 / 2 : ℝ) + δ)) (by positivity) g hbg
  have hb := hc R hR g ql hgc.aestronglyMeasurable hQdiff
  refine hb.trans ?_
  calc
    _ ≤ ENNReal.ofReal (Cc * R ^ (-(1 / 2 : ℝ) + 2 * δ)) *
        ENNReal.ofReal (Kq * (Cq * R ^ (1 / 2 + δ)) * Real.log (T + R) ^ ((p - 1) / 2)) *
        ENNReal.ofReal (Kw * (Cw * R ^ (-(1 / 2 : ℝ) + δ)) * Real.log (T + R) ^ (1 / 2 : ℝ)) := by
      gcongr
    _ = ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 4 * δ) * Real.log (T + R) ^ (p / 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        commutator_scale_identity R (Real.log (T + R)) p δ Cc Kq Kw Cq Cw hRpos
          (Real.log_pos (by linarith))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hRpos.le _))
      (Real.rpow_nonneg hlogpos.le _))

private theorem norm_lowPass_log_bound (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 10 ≤ S → ∀ N : ℝ, 1 ≤ N → ∀ B : ℝ, 0 ≤ B →
      ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume →
      (∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ κ) → ∀ x,
        ‖lowPass N f x‖ ≤ C * B * Real.log (S + jp x) ^ κ := by
  obtain ⟨C, hC, hb⟩ := weightedSup_log_lowPass_le κ hκ
  refine ⟨C, hC, fun S hS N hN B hB f hf hfb x ↦ ?_⟩
  let w := fun x ↦ Real.log (S + jp x) ^ (-κ)
  have hl (y : ℝ) : 0 < Real.log (S + jp y) := zero_lt_one.trans_le (one_le_log S hS y)
  have hwpos (y : ℝ) : 0 < w y := Real.rpow_pos_of_pos (hl y) _
  have hcancel (y : ℝ) : w y * Real.log (S + jp y) ^ κ = 1 := by
    dsimp [w]
    rw [← Real.rpow_add (hl y), neg_add_cancel, Real.rpow_zero]
  have hW : weightedSup w f ≤ ENNReal.ofReal B := by
    apply iSup_le
    intro y
    change ENNReal.ofReal (w y) * ‖f y‖ₑ ≤ _
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (hwpos y).le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ w y * (B * Real.log (S + jp y) ^ κ) :=
        mul_le_mul_of_nonneg_left (hfb y) (hwpos y).le
      _ = B := by rw [mul_left_comm, hcancel, mul_one]
  have hbound : weightedSup w (lowPass N f) ≤ ENNReal.ofReal (C * B) := by
    calc
      _ ≤ ENNReal.ofReal C * weightedSup w f := hb S hS N hN f hf
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal B := mul_le_mul le_rfl hW zero_le zero_le
      _ = _ := (ENNReal.ofReal_mul hC.le).symm
  have hp : ENNReal.ofReal (w x) * ‖lowPass N f x‖ₑ ≤ ENNReal.ofReal (C * B) :=
    (le_iSup (fun y ↦ ENNReal.ofReal (w y) * ‖lowPass N f y‖ₑ) x).trans hbound
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hwpos x).le,
    ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg hC.le hB)] at hr
  have hh := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (hl x).le κ)
  calc
    ‖lowPass N f x‖ = (w x * ‖lowPass N f x‖) * Real.log (S + jp x) ^ κ := by
      rw [mul_right_comm, hcancel, one_mul]
    _ ≤ _ := hh

private theorem high_product_scale_identity (R l p δ A B : ℝ)
    (hR : 0 < R) (hl : 0 < l) :
    (A * R ^ (-(1 / 2 : ℝ) + δ) * l ^ ((p - 1) / 2)) *
      (B * R ^ (-(1 / 2 : ℝ) + δ) * l ^ (1 / 2 : ℝ)) =
        (A * B * R ^ (-1 + 2 * δ)) * l ^ (p / 2) := by
  calc
    _ = (A * B) * (R ^ (-(1 / 2 : ℝ) + δ) * R ^ (-(1 / 2 : ℝ) + δ)) *
        (l ^ ((p - 1) / 2) * l ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hR, ← Real.rpow_add hl]
      congr 2 <;> congr 1 <;> ring

private theorem doubled_log_rpow_le (T R κ : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R) (hκ : 0 ≤ κ) :
    Real.log (T + R + R) ^ κ ≤ 2 ^ κ * Real.log (T + R) ^ κ := by
  have hp : 0 < T + R := by linarith
  have hlog : Real.log (T + R + R) ≤ 2 * Real.log (T + R) := by
    have hh := Real.log_le_log (by linarith : 0 < T + R + R)
      (show T + R + R ≤ (T + R) ^ 2 by nlinarith)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  calc
    _ ≤ (2 * Real.log (T + R)) ^ κ :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog hκ
    _ = _ := Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith))

private theorem good_high_product_bound (p : ℝ) (hp : 3 ≤ p) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R → ∀ uL uM : C(ℝ × ℝ, ℂ),
      goodEvent p δ A T R uL uM → ∀ Q : ℂ → ℂ → ℂ,
      (Q = nlsQplus p ∨ Q = fun a b ↦ starRingEnd ℂ (nlsQminus p a b)) →
      ∀ t ∈ Set.Icc (-T) T,
        sigmaL2 R (lowPass R (fun y ↦
          (Q (uL (t, y)) (uM (t, y)) - lowPass R (fun z ↦ Q (uL (t, z)) (uM (t, z))) y) *
          ((uL (t, y) - uM (t, y)) - lowPass R (fun z ↦ uL (t, z) - uM (t, z)) y))) ≤
          ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 4 * δ) * Real.log (T + R) ^ (p / 2)) := by
  obtain ⟨Cq, hCq, hq⟩ := good_highPass_coefficient_le p hp δ hδ0 hδ A hA
  obtain ⟨Cw, hCw, hw⟩ := good_highPass_diff_le p hp δ hδ0 hδ A hA
  obtain ⟨Cl, hCl, hl⟩ := norm_lowPass_log_bound (p / 2) (by linarith)
  obtain ⟨Cs, hCs, hs⟩ := sigmaL2_le_of_norm_le_log (p / 2) (by linarith)
  let C := Cs * Cl * Cq * Cw * 2 ^ (p / 2)
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro T hT R hR uL uM h Q hQ t ht
  have hRpos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hS : 10 ≤ T + R := by linarith
  have hlogpos : 0 < Real.log (T + R) := Real.log_pos (by linarith)
  let q := fun y ↦ Q (uL (t, y)) (uM (t, y))
  let w := fun y ↦ uL (t, y) - uM (t, y)
  let qh := fun y ↦ q y - lowPass R q y
  let g := fun y ↦ w y - lowPass R w y
  have hqc := continuous_coefficient p hp Q hQ uL uM t
  have hqw := coefficient_weightedL1_conj_lt_top p hp δ A T R hA hT hR uL uM h Q hQ t ht
  have hqlc : Continuous (lowPass R q) := by
    rw [← lowPassD_zero_fun]
    exact continuous_lowPassD 0 R hRpos 2 q hqc.aestronglyMeasurable hqw
  have hwc : Continuous w :=
    (uL.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (uM.continuous.comp (continuous_const.prodMk continuous_id))
  have hwb (x : ℝ) : ‖w x‖ ≤ (2 * A) * Real.log (T + R + jp x) ^ (2 / (p + 3)) :=
    (norm_sub_le _ _).trans (by linarith only [h.1.1 t ht x, h.2.1 t ht x])
  have hwlc := continuous_lowPass_of_log_bound (2 / (p + 3)) (T + R) (2 * A)
    (by positivity) hS (by linarith) w hwc hwb R hRpos
  have hFcont : Continuous (fun y ↦ qh y * g y) := (hqc.sub hqlc).mul (hwc.sub hwlc)
  have hqb (x : ℝ) : ‖qh x‖ ≤ Cq * R ^ (-(1 / 2 : ℝ) + δ) *
      Real.log (T + R + jp x) ^ ((p - 1) / 2) := by
    have hh := rpow_mul_le_cancel R (1 / 2 - δ) _ _ hRpos
      (hq T hT R hR uL uM h Q hQ t ht R hR1 x)
    rw [show -(1 / 2 - δ) = -(1 / 2 : ℝ) + δ by ring] at hh
    simpa only [mul_left_comm, mul_assoc] using hh
  have hgb (x : ℝ) : ‖g x‖ ≤ Cw * R ^ (-(1 / 2 : ℝ) + δ) *
      Real.log (T + R + jp x) ^ (1 / 2 : ℝ) := by
    have hh := rpow_mul_le_cancel R (1 / 2 - δ) _ _ hRpos
      (hw T hT R hR uL uM h t ht R hR1 x)
    rw [show -(1 / 2 - δ) = -(1 / 2 : ℝ) + δ by ring] at hh
    simpa only [mul_left_comm, mul_assoc] using hh
  have hprod (x : ℝ) : ‖qh x * g x‖ ≤ (Cq * Cw * R ^ (-1 + 2 * δ)) *
      Real.log (T + R + jp x) ^ (p / 2) := by
    have hxlog : 0 < Real.log (T + R + jp x) :=
      zero_lt_one.trans_le (one_le_log (T + R) hS x)
    rw [norm_mul]
    exact (mul_le_mul (hqb x) (hgb x) (norm_nonneg _) (by positivity)).trans_eq
      (high_product_scale_identity R _ p δ Cq Cw hRpos
        (zero_lt_one.trans_le (one_le_log (T + R) hS x)))
  have hout := hl (T + R) hS R hR1 (Cq * Cw * R ^ (-1 + 2 * δ)) (by positivity)
    _ hFcont.aestronglyMeasurable hprod
  have houtc := continuous_lowPass_of_log_bound (p / 2) (T + R)
    (Cq * Cw * R ^ (-1 + 2 * δ)) (by linarith) hS (by positivity) _ hFcont hprod R hRpos
  have hbigger (x : ℝ) : ‖lowPass R (fun y ↦ qh y * g y) x‖ ≤
      (Cl * (Cq * Cw * R ^ (-1 + 2 * δ))) *
        Real.log (T + R + R + jp x) ^ (p / 2) := by
    apply (hout x).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow (by linarith only [one_le_log (T + R) hS x])
      (Real.log_le_log (by linarith only [hS, jp_pos x]) (by linarith)) (by linarith)
  have hbound := (hs (T + R) hS R hR _ (by positivity) _
    houtc.aestronglyMeasurable hbigger).1
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ Cs * (Cl * (Cq * Cw * R ^ (-1 + 2 * δ))) * R ^ (1 / 2 : ℝ) *
        (2 ^ (p / 2) * Real.log (T + R) ^ (p / 2)) := by
      exact mul_le_mul_of_nonneg_left (doubled_log_rpow_le T R (p / 2) hT hR (by linarith))
        (by positivity)
    _ = C * R ^ (-(1 / 2 : ℝ) + 2 * δ) * Real.log (T + R) ^ (p / 2) := by
      have he : R ^ (-1 + 2 * δ) * R ^ (1 / 2 : ℝ) = R ^ (-(1 / 2 : ℝ) + 2 * δ) := by
        rw [← Real.rpow_add hRpos]
        congr 1
        ring
      dsimp [C]
      linear_combination (norm := ring_nf) Cs * Cl * Cq * Cw * 2 ^ (p / 2) *
        Real.log (T + R) ^ (p / 2) * he
    _ ≤ max C 1 * R ^ (-(1 / 2 : ℝ) + 4 * δ) * Real.log (T + R) ^ (p / 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlogpos.le _)
      exact mul_le_mul (le_max_left C 1)
        (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith only [hδ0]))
        (Real.rpow_nonneg hRpos.le _) (by positivity)

private theorem sigma_meas {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) (R : ℝ) :
    AEStronglyMeasurable f (volume.withDensity (fun x ↦ ENNReal.ofReal (sigmaWeight R x))) :=
  hf.mono_ac (withDensity_absolutelyContinuous _ _)

private theorem sigma_add (R : ℝ) (f g : ℝ → ℂ) :
    sigmaL2 R (fun x ↦ f x + g x) ≤ sigmaL2 R f + sigmaL2 R g :=
  eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private theorem sigma_sub (R : ℝ) (f g : ℝ → ℂ) :
    sigmaL2 R (fun x ↦ f x - g x) ≤ sigmaL2 R f + sigmaL2 R g :=
  eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private theorem sigma_mono_mul (R B : ℝ) (hB : 0 ≤ B) (f g : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hb : ∀ x, ‖f x‖ ≤ B * ‖g x‖) :
    sigmaL2 R f ≤ ENNReal.ofReal B * sigmaL2 R g := by
  have hh := eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) (sigma_meas hf R)
    (Eventually.of_forall fun x ↦ show ‖f x‖ ≤ ‖B • g x‖ from by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB] using hb x)
  change eLpNorm f 2 _ ≤ eLpNorm (B • g) 2 _ at hh
  simpa only [sigmaL2, eLpNorm_const_smul, Real.enorm_eq_ofReal hB] using hh

private theorem sigma_split_mul (R B : ℝ) (hB : 0 ≤ B) (a g : ℝ → ℂ)
    (ha : Continuous a) (hg : Continuous g)
    (hb : ∀ x ∈ Set.Icc (-R ^ 2) (R ^ 2), ‖a x‖ ≤ B) :
    sigmaL2 R (fun x ↦ a x * g x) ≤ ENNReal.ofReal B * sigmaL2 R g +
      sigmaL2 R ((Set.Icc (-R ^ 2) (R ^ 2))ᶜ.indicator (fun x ↦ a x * g x)) := by
  let E := Set.Icc (-R ^ 2) (R ^ 2)
  have heq : (fun x ↦ a x * g x) = E.indicator (fun x ↦ a x * g x) +
      Eᶜ.indicator (fun x ↦ a x * g x) := by
    funext x
    by_cases hx : x ∈ E <;> simp only [Pi.add_apply, Set.indicator_of_mem, hx,
      Set.indicator_of_notMem, Set.mem_compl_iff, not_true_eq_false, not_false_eq_true,
      add_zero, zero_add]
  conv_lhs => rw [heq]
  refine (sigma_add R _ _).trans (add_le_add ?_ le_rfl)
  apply sigma_mono_mul R B hB _ g ((ha.mul hg).aestronglyMeasurable.indicator measurableSet_Icc)
  intro x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
    change ‖a x * g x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    positivity

private theorem log_on_inner (S R κ : ℝ) (hS : 10 ≤ S) (hR : 0 ≤ R) (hRS : R ≤ S)
    (hκ : 0 ≤ κ) (x : ℝ) (hx : x ∈ Set.Icc (-R ^ 2) (R ^ 2)) :
    Real.log (S + jp x) ^ κ ≤ 3 ^ κ * Real.log S ^ κ := by
  have hjp : jp x ≤ 1 + |x| := by
    change Real.sqrt (1 + x ^ 2) ≤ 1 + |x|
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith only [sq_abs x, abs_nonneg x]⟩
  have hxs : |x| ≤ R ^ 2 := abs_le.mpr hx
  have harg : S + jp x ≤ S ^ 3 := by
    have hR2 : R ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hR hRS 2
    have hS2 : 100 ≤ S ^ 2 := by nlinarith only [hS]
    nlinarith only [hjp, hxs, hR2, hS, hS2]
  have hl := Real.log_le_log (by linarith only [hS, jp_pos x]) harg
  rw [Real.log_pow] at hl
  calc
    _ ≤ (3 * Real.log S) ^ κ := Real.rpow_le_rpow
      (by linarith only [one_le_log S hS x]) (by exact_mod_cast hl) hκ
    _ = _ := Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith))

private theorem exp_tail_le_rpow (R δ : ℝ) (hR : 10 ≤ R) (hδ : 0 < δ) :
    Real.exp (-R / 4) ≤ 4 * R ^ (-(1 / 2 : ℝ) + 4 * δ) := by
  have hRp : 0 < R := by linarith
  have he : R / 4 ≤ Real.exp (R / 4) := by
    linarith only [Real.add_one_le_exp (R / 4)]
  have hi := one_div_le_one_div_of_le (by positivity : 0 < R / 4) he
  have hexp : Real.exp (-R / 4) ≤ 4 * R ^ (-1 : ℝ) := by
    calc
      _ = 1 / Real.exp (R / 4) := by
        rw [one_div, ← Real.exp_neg]
        congr 1
        ring
      _ ≤ 1 / (R / 4) := hi
      _ = _ := by rw [Real.rpow_neg_one]; field_simp
  exact hexp.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hδ])) (by norm_num))

private theorem exponent_error_bounds (p δ : ℝ) (hp : 3 ≤ p) (hδ : 0 < δ) :
    0 ≤ 2 * p / (p + 3) ∧ 2 * p / (p + 3) ≤ p / 2 ∧
      -(10 : ℝ) ≤ -(1 / 2 : ℝ) + 4 * δ := by
  refine ⟨div_nonneg (by linarith) (by linarith), ?_, by linarith⟩
  apply (div_le_iff₀ (by linarith : 0 < p + 3)).mpr
  nlinarith only [hp]

private theorem weighted_norm_integrable (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hw : weightedL1 2 f < ⊤) : Integrable (fun y ↦ jp y ^ (-2 : ℝ) * ‖f y‖) := by
  have hc : Continuous (fun y ↦ jp y ^ (-2 : ℝ)) := by
    apply Continuous.rpow_const (by fun_prop [jp])
    exact fun y ↦ Or.inl (jp_pos y).ne'
  refine ⟨hc.aestronglyMeasurable.mul hf.norm, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  convert hw using 1
  apply lintegral_congr
  intro y
  rw [enorm_mul, ← ofReal_norm, ← ofReal_norm,
    Real.norm_of_nonneg (Real.rpow_nonneg (jp_pos y).le _), Real.norm_of_nonneg (norm_nonneg _),
    ofReal_norm]

private theorem kernel_mul_integrable (R : ℝ) (hR : 0 < R) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 2 f < ⊤) (x : ℝ) :
    Integrable (fun y ↦ lpKernel R (x - y) * f y) := by
  obtain ⟨C, hC, hK⟩ := lpKernelD_weighted_bound 0 R 2 hR
  have hkc : Continuous (fun y ↦ lpKernel R (x - y)) := by
    unfold lpKernel
    fun_prop
  apply ((weighted_norm_integrable f hf hw).const_mul (C * (2 * jp x ^ 2))).mono'
    (hkc.aestronglyMeasurable.mul hf)
  exact Eventually.of_forall fun y ↦ by
    have hp := jp_rpow_le_peetre 2 (by norm_num) x y
    have hj : jp (y - x) = jp (x - y) := by unfold jp; congr 2; ring
    simp only [Real.rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, hj] at hp
    have hr : (jp (x - y) ^ 2)⁻¹ ≤ (2 * jp x ^ 2) * (jp y ^ 2)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv]
      exact (div_le_div_iff₀ (sq_pos_of_pos (jp_pos (x - y)))
        (sq_pos_of_pos (jp_pos y))).mpr (by linarith only [hp])
    have hk := hK (x - y)
    rw [lpKernelD_zero, Real.rpow_neg (jp_pos _).le, Real.rpow_two] at hk
    have hb : ‖lpKernel R (x - y)‖ ≤ C * (2 * jp x ^ 2) * jp y ^ (-2 : ℝ) := by
      apply hk.trans
      rw [Real.rpow_neg (jp_pos _).le, Real.rpow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left hr hC.le
    change ‖lpKernel R (x - y) * f y‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)

private theorem lowPass_add_of_weighted (R : ℝ) (hR : 0 < R) (f g : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hwf : weightedL1 2 f < ⊤) (hwg : weightedL1 2 g < ⊤) (x : ℝ) :
    lowPass R (fun y ↦ f y + g y) x = lowPass R f x + lowPass R g x := by
  unfold lowPass
  simp_rw [mul_add]
  exact integral_add (kernel_mul_integrable R hR f hf hwf x)
    (kernel_mul_integrable R hR g hg hwg x)

private theorem lowPass_sub_of_weighted (R : ℝ) (hR : 0 < R) (f g : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hwf : weightedL1 2 f < ⊤) (hwg : weightedL1 2 g < ⊤) (x : ℝ) :
    lowPass R (fun y ↦ f y - g y) x = lowPass R f x - lowPass R g x := by
  unfold lowPass
  simp_rw [mul_sub]
  exact integral_sub (kernel_mul_integrable R hR f hf hwf x)
    (kernel_mul_integrable R hR g hg hwg x)

private theorem good_transition_bound (p : ℝ) (hp : 3 ≤ p) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R → ∀ uL uM : C(ℝ × ℝ, ℂ),
      goodEvent p δ A T R uL uM → ∀ Q : ℂ → ℂ → ℂ,
      (Q = nlsQplus p ∨ Q = fun a b ↦ starRingEnd ℂ (nlsQminus p a b)) →
      ∀ t ∈ Set.Icc (-T) T,
        sigmaL2 R (fun x ↦ lowPass R (fun y ↦ Q (uL (t, y)) (uM (t, y))) x *
          (lowPass R (fun y ↦ uL (t, y) - uM (t, y)) x -
            lowPass R (lowPass R (fun y ↦ uL (t, y) - uM (t, y))) x)) ≤
          ENNReal.ofReal (C * Real.log (T + R) ^ (2 * (p - 1) / (p + 3))) *
            sigmaL2 R (lowPass R (fun y ↦ uL (t, y) - uM (t, y))) +
          ENNReal.ofReal (C * Real.log (T + R) ^ (p / 2) * R ^ (-(1 / 2 : ℝ) + 4 * δ)) := by
  let a := 2 / (p + 3)
  let q := 2 * (p - 1) / (p + 3)
  let v := a + q
  have ha : 0 ≤ a := by dsimp [a]; exact div_nonneg (by norm_num) (by linarith)
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by linarith)
  have hv : 0 ≤ v := add_nonneg ha hq
  have hveq : v = 2 * p / (p + 3) := by dsimp [v, a, q]; ring
  obtain ⟨Cf, hCf, hfb⟩ := good_lowPass_diff_le p hp δ hδ0 hδ A hA
  obtain ⟨Cq, hCq, hqb⟩ := good_lowPass_coefficient_le p hp δ hδ0 hδ A hA
  obtain ⟨Cl, hCl, hl⟩ := norm_lowPass_log_bound a ha
  obtain ⟨Cw, hCw, hw⟩ := weightedL1_le_of_norm_le_log 10 a (by norm_num) ha
  obtain ⟨Cp, hCp, hpr⟩ := sigmaL2_lowPass_le 10 (by norm_num)
  obtain ⟨Cs, hCs, hs⟩ := sigmaL2_le_of_norm_le_log v hv
  let M := Cq * 3 ^ q * (1 + Cp)
  let E := Cq * 3 ^ q * Cp * Cw * Cf + 4 * Cs * (Cq * (Cf + Cl * Cf)) * 2 ^ v
  let C := 1 + M + E
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; linarith
  have hMC : M ≤ C := by dsimp [C]; linarith
  have hEC : E ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC1, ?_⟩
  intro T hT R hR uL uM h Q hQ t ht
  have hRp : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hS : 10 ≤ T + R := by linarith
  let l := Real.log (T + R)
  have hl1 : 1 ≤ l := (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  have hlpos : 0 < l := zero_lt_one.trans_le hl1
  have hl2 : 0 < Real.log (T + R + R) := Real.log_pos (by linarith)
  let w := fun y ↦ uL (t, y) - uM (t, y)
  let f := lowPass R w
  let ql := lowPass R (fun y ↦ Q (uL (t, y)) (uM (t, y)))
  let z := fun x ↦ f x - lowPass R f x
  have hwc : Continuous w :=
    (uL.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (uM.continuous.comp (continuous_const.prodMk continuous_id))
  have hwb (x : ℝ) : ‖w x‖ ≤ (2 * A) * Real.log (T + R + jp x) ^ a :=
    (norm_sub_le _ _).trans (by linarith only [h.1.1 t ht x, h.2.1 t ht x])
  have hfc : Continuous f := continuous_lowPass_of_log_bound a (T + R) (2 * A) ha hS
    (by linarith) w hwc hwb R hRp
  have hf (x : ℝ) : ‖f x‖ ≤ Cf * Real.log (T + R + jp x) ^ a :=
    hfb T hT R hR uL uM h t ht R hR1 x
  have hpf (x : ℝ) : ‖lowPass R f x‖ ≤ Cl * Cf * Real.log (T + R + jp x) ^ a :=
    hl (T + R) hS R hR1 Cf (by linarith) f hfc.aestronglyMeasurable hf x
  have hpfc := continuous_lowPass_of_log_bound a (T + R) Cf ha hS (by linarith) f hfc hf R hRp
  have hzc : Continuous z := hfc.sub hpfc
  have hqraw := continuous_coefficient p hp Q hQ uL uM t
  have hqweighted := coefficient_weightedL1_conj_lt_top p hp δ A T R hA hT hR uL uM h Q hQ t ht
  have hqlc : Continuous ql := by
    change Continuous (lowPass R (fun y ↦ Q (uL (t, y)) (uM (t, y))))
    rw [← lowPassD_zero_fun]
    exact continuous_lowPassD 0 R hRp 2 _ hqraw.aestronglyMeasurable hqweighted
  have hql (x : ℝ) : ‖ql x‖ ≤ Cq * Real.log (T + R + jp x) ^ q :=
    hqb T hT R hR uL uM h Q hQ t ht R hR1 x
  have hzi (x : ℝ) : ‖z x‖ ≤ (Cf + Cl * Cf) * Real.log (T + R + jp x) ^ a :=
    (norm_sub_le _ _).trans (by linarith only [hf x, hpf x])
  have hprod (x : ℝ) : ‖ql x * z x‖ ≤
      (Cq * (Cf + Cl * Cf)) * Real.log (T + R + jp x) ^ v := by
    have hxlog : 0 < Real.log (T + R + jp x) :=
      zero_lt_one.trans_le (one_le_log (T + R) hS x)
    rw [norm_mul]
    calc
      _ ≤ (Cq * Real.log (T + R + jp x) ^ q) *
          ((Cf + Cl * Cf) * Real.log (T + R + jp x) ^ a) :=
        mul_le_mul (hql x) (hzi x) (norm_nonneg _) (by positivity)
      _ = _ := by
        dsimp only [v]
        rw [Real.rpow_add (zero_lt_one.trans_le
          (one_le_log (T + R) hS x))]
        ring
  have hprodBig (x : ℝ) : ‖ql x * z x‖ ≤ (Cq * (Cf + Cl * Cf)) *
      Real.log (T + R + R + jp x) ^ v := by
    apply (hprod x).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow (by linarith only [one_le_log (T + R) hS x])
      (Real.log_le_log (by linarith only [hS, jp_pos x]) (by linarith)) hv
  have htail := (hs (T + R) hS R hR _ (by positivity) _
    (hqlc.mul hzc).aestronglyMeasurable hprodBig).2
  have hinner (x : ℝ) (hx : x ∈ Set.Icc (-R ^ 2) (R ^ 2)) :
      ‖ql x‖ ≤ Cq * 3 ^ q * l ^ q := by
    exact (hql x).trans ((mul_le_mul_of_nonneg_left
      (log_on_inner (T + R) R q hS hRp.le (by linarith) hq x hx) (by linarith)).trans_eq
      (by ring))
  have hsplit := sigma_split_mul R (Cq * 3 ^ q * l ^ q) (by positivity) ql z hqlc hzc hinner
  have hweighted := hw (T + R) hS Cf (by linarith) f hf
  have hprf := (hpr R hR f hfc.aestronglyMeasurable).trans
    (mul_le_mul le_rfl
      (add_le_add le_rfl (mul_le_mul le_rfl hweighted zero_le zero_le)) zero_le zero_le)
  have hz := (sigma_sub R f (lowPass R f)).trans (add_le_add le_rfl hprf)
  have hbound := hsplit.trans (add_le_add
    (mul_le_mul le_rfl hz zero_le zero_le) htail)
  have htailReal : Cs * (Cq * (Cf + Cl * Cf)) * Real.exp (-R / 4) *
      Real.log (T + R + R) ^ v ≤
      (4 * Cs * (Cq * (Cf + Cl * Cf)) * 2 ^ v) * l ^ (p / 2) *
        R ^ (-(1 / 2 : ℝ) + 4 * δ) := by
    calc
      _ ≤ Cs * (Cq * (Cf + Cl * Cf)) *
          (4 * R ^ (-(1 / 2 : ℝ) + 4 * δ)) * (2 ^ v * l ^ v) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (exp_tail_le_rpow R δ hR hδ0) (by positivity)
        · exact doubled_log_rpow_le T R v hT hR hv
        · positivity
        · positivity
      _ ≤ _ := by
        have hvp : v ≤ p / 2 := by rw [hveq]; exact (exponent_error_bounds p δ hp hδ0).2.1
        have hpow := Real.rpow_le_rpow_of_exponent_le hl1 hvp
        convert mul_le_mul_of_nonneg_left hpow
          (show 0 ≤ 4 * Cs * (Cq * (Cf + Cl * Cf)) * 2 ^ v *
            R ^ (-(1 / 2 : ℝ) + 4 * δ) from by positivity) using 1 <;> ring
  have hsmallReal : (Cq * 3 ^ q * l ^ q) * Cp * R ^ (-10 : ℝ) * (Cw * Cf * l ^ a) ≤
      (Cq * 3 ^ q * Cp * Cw * Cf) * l ^ (p / 2) * R ^ (-(1 / 2 : ℝ) + 4 * δ) := by
    have hvp : v ≤ p / 2 := by rw [hveq]; exact (exponent_error_bounds p δ hp hδ0).2.1
    have hr := Real.rpow_le_rpow_of_exponent_le hR1 (exponent_error_bounds p δ hp hδ0).2.2
    have hlv := Real.rpow_le_rpow_of_exponent_le hl1 hvp
    have he : (Cq * 3 ^ q * l ^ q) * Cp * R ^ (-10 : ℝ) * (Cw * Cf * l ^ a) =
        (Cq * 3 ^ q * Cp * Cw * Cf) * l ^ v * R ^ (-10 : ℝ) := by
      dsimp only [v]
      rw [Real.rpow_add hlpos]
      ring
    rw [he]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlv (by positivity)) hr
      (by positivity) (by positivity)
  have hne (α β : ℝ) (hα : 0 ≤ α) : ENNReal.ofReal α * ENNReal.ofReal β =
      ENNReal.ofReal (α * β) := (ENNReal.ofReal_mul hα).symm
  have hnorm : ENNReal.ofReal (Cq * 3 ^ q * l ^ q) *
      (sigmaL2 R f + ENNReal.ofReal Cp * (sigmaL2 R f + ENNReal.ofReal (R ^ (-10 : ℝ)) *
        ENNReal.ofReal (Cw * Cf * l ^ a))) +
      ENNReal.ofReal (Cs * (Cq * (Cf + Cl * Cf)) * Real.exp (-R / 4) *
        Real.log (T + R + R) ^ v) ≤
      ENNReal.ofReal (C * l ^ q) * sigmaL2 R f +
        ENNReal.ofReal (C * l ^ (p / 2) * R ^ (-(1 / 2 : ℝ) + 4 * δ)) := by
    rw [show ENNReal.ofReal (Cq * 3 ^ q * l ^ q) *
        (sigmaL2 R f + ENNReal.ofReal Cp * (sigmaL2 R f + ENNReal.ofReal (R ^ (-10 : ℝ)) *
          ENNReal.ofReal (Cw * Cf * l ^ a))) =
        (ENNReal.ofReal (Cq * 3 ^ q * l ^ q) +
          ENNReal.ofReal (Cq * 3 ^ q * l ^ q) * ENNReal.ofReal Cp) * sigmaL2 R f +
        ENNReal.ofReal (Cq * 3 ^ q * l ^ q) * ENNReal.ofReal Cp *
          ENNReal.ofReal (R ^ (-10 : ℝ)) * ENNReal.ofReal (Cw * Cf * l ^ a) by ring]
    rw [hne _ _ (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      hne _ _ (by positivity), hne _ _ (by positivity)]
    have hmain : Cq * 3 ^ q * l ^ q + Cq * 3 ^ q * l ^ q * Cp ≤ C * l ^ q := by
      have hh := mul_le_mul_of_nonneg_right hMC (Real.rpow_nonneg hlpos.le q)
      dsimp [M] at hh
      nlinarith only [hh]
    have herr := add_le_add hsmallReal htailReal
    have hfinal : (Cq * 3 ^ q * l ^ q) * Cp * R ^ (-10 : ℝ) * (Cw * Cf * l ^ a) +
        Cs * (Cq * (Cf + Cl * Cf)) * Real.exp (-R / 4) * Real.log (T + R + R) ^ v ≤
        C * l ^ (p / 2) * R ^ (-(1 / 2 : ℝ) + 4 * δ) := by
      apply herr.trans
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hEC (Real.rpow_nonneg hlpos.le (p / 2)))
        (Real.rpow_nonneg hRp.le (-(1 / 2 : ℝ) + 4 * δ))
      dsimp [E] at hh
      nlinarith only [hh]
    rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (mul_le_mul (ENNReal.ofReal_le_ofReal hmain) le_rfl zero_le zero_le)
      (ENNReal.ofReal_le_ofReal hfinal)
  exact hbound.trans hnorm

private theorem weightedL1_product_log_lt_top (α β S B D : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hS : 10 ≤ S) (hB : 0 ≤ B) (hD : 0 ≤ D) (f g : ℝ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ α)
    (hg : ∀ x, ‖g x‖ ≤ D * Real.log (S + jp x) ^ β) :
    weightedL1 2 (fun x ↦ f x * g x) < ⊤ := by
  apply weightedL1_log_lt_top (α + β) S (B * D) (add_nonneg hα hβ) hS (mul_nonneg hB hD)
  intro x
  rw [norm_mul]
  have hx : 0 < Real.log (S + jp x) := zero_lt_one.trans_le (one_le_log S hS x)
  calc
    _ ≤ (B * Real.log (S + jp x) ^ α) * (D * Real.log (S + jp x) ^ β) :=
      mul_le_mul (hf x) (hg x) (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.rpow_add hx]; ring

private theorem mass_sqrt_eq_sigma (R : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) :
    weightedMass R f ^ (1 / 2 : ℝ) = sigmaL2 R (lowPass R f) := by
  rw [weightedMass_eq_sigmaL2_sq R f hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The high-frequency nonlinear contribution, including the transition-frequency term. -/
theorem sigmaL2_lowPass_mul_highPass_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R → ∀ uL uM : C(ℝ × ℝ, ℂ),
      goodEvent p δ A₀ T R uL uM →
      ∀ Q : ℂ → ℂ → ℂ, (Q = nlsQplus p ∨ Q = fun a b ↦ starRingEnd ℂ (nlsQminus p a b)) →
      ∀ t ∈ Set.Icc (-T) T,
        sigmaL2 R (lowPass R fun y ↦ Q (uL (t, y)) (uM (t, y)) *
            ((uL (t, y) - uM (t, y)) - lowPass R (fun z ↦ uL (t, z) - uM (t, z)) y)) ≤
          ENNReal.ofReal (C * Real.log (T + R) ^ (2 * (p - 1) / (p + 3))) *
              weightedMass R (fun z ↦ uL (t, z) - uM (t, z)) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal (C * Real.log (T + R) ^ (p / 2) * R ^ (-(1 / 2 : ℝ) + 4 * δ)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := good_high_product_bound p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨C₂, hC₂, h₂⟩ := good_commutator_highPass_le p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨C₃, hC₃, h₃⟩ := good_transition_bound p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨Cq, hCq, hq⟩ := good_lowPass_coefficient_le p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨Cqh, hCqh, hqh⟩ := good_highPass_coefficient_le p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨Cg, hCg, hg⟩ := good_highPass_diff_le p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨Cf, hCf, hf⟩ := good_lowPass_diff_le p hp δ hδ0 hδ A₀ hA₀
  let C := C₁ + C₂ + C₃
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hC₃C : C₃ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro T hT R hR uL uM h Q hQ t ht
  have hRp : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hS : 10 ≤ T + R := by linarith
  have hlpos : 0 < Real.log (T + R) := Real.log_pos (by linarith)
  let a := 2 / (p + 3)
  let qexp := 2 * (p - 1) / (p + 3)
  let w := fun y ↦ uL (t, y) - uM (t, y)
  let f := lowPass R w
  let g := fun y ↦ w y - f y
  let q := fun y ↦ Q (uL (t, y)) (uM (t, y))
  let ql := lowPass R q
  let qh := fun y ↦ q y - ql y
  have hwc : Continuous w :=
    (uL.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (uM.continuous.comp (continuous_const.prodMk continuous_id))
  have hwb (x : ℝ) : ‖w x‖ ≤ (2 * A₀) * Real.log (T + R + jp x) ^ a :=
    (norm_sub_le _ _).trans (by linarith only [h.1.1 t ht x, h.2.1 t ht x])
  have ha : 0 ≤ a := by dsimp [a]; exact div_nonneg (by norm_num) (by linarith)
  have hqexp : 0 ≤ qexp := by dsimp [qexp]; exact div_nonneg (by linarith) (by linarith)
  have hfc := continuous_lowPass_of_log_bound a (T + R) (2 * A₀) ha hS
    (by linarith) w hwc hwb R hRp
  have hgc : Continuous g := hwc.sub hfc
  have hqc := continuous_coefficient p hp Q hQ uL uM t
  have hqw := coefficient_weightedL1_conj_lt_top p hp δ A₀ T R hA₀ hT hR uL uM h Q hQ t ht
  have hqlc : Continuous ql := by
    change Continuous (lowPass R q)
    rw [← lowPassD_zero_fun]
    exact continuous_lowPassD 0 R hRp 2 q hqc.aestronglyMeasurable hqw
  have hqhc : Continuous qh := hqc.sub hqlc
  have hfb (x : ℝ) : ‖f x‖ ≤ Cf * Real.log (T + R + jp x) ^ a :=
    hf T hT R hR uL uM h t ht R hR1 x
  have hgb (x : ℝ) : ‖g x‖ ≤ (Cg * R ^ (-(1 / 2 : ℝ) + δ)) *
      Real.log (T + R + jp x) ^ (1 / 2 : ℝ) := by
    have hh := rpow_mul_le_cancel R (1 / 2 - δ) _ _ hRp
      (hg T hT R hR uL uM h t ht R hR1 x)
    rw [show -(1 / 2 - δ) = -(1 / 2 : ℝ) + δ by ring] at hh
    simpa only [mul_assoc, mul_left_comm] using hh
  have hqlb (x : ℝ) : ‖ql x‖ ≤ Cq * Real.log (T + R + jp x) ^ qexp :=
    hq T hT R hR uL uM h Q hQ t ht R hR1 x
  have hqhb (x : ℝ) : ‖qh x‖ ≤ (Cqh * R ^ (-(1 / 2 : ℝ) + δ)) *
      Real.log (T + R + jp x) ^ ((p - 1) / 2) := by
    have hh := rpow_mul_le_cancel R (1 / 2 - δ) _ _ hRp
      (hqh T hT R hR uL uM h Q hQ t ht R hR1 x)
    rw [show -(1 / 2 - δ) = -(1 / 2 : ℝ) + δ by ring] at hh
    simpa only [mul_assoc, mul_left_comm] using hh
  have hhiw := weightedL1_product_log_lt_top ((p - 1) / 2) (1 / 2) (T + R)
    (Cqh * R ^ (-(1 / 2 : ℝ) + δ)) (Cg * R ^ (-(1 / 2 : ℝ) + δ))
    (by linarith) (by norm_num) hS (by positivity) (by positivity) qh g hqhb hgb
  have hloww := weightedL1_product_log_lt_top qexp (1 / 2) (T + R)
    Cq (Cg * R ^ (-(1 / 2 : ℝ) + δ)) hqexp (by norm_num) hS (by linarith)
    (by positivity) ql g hqlb hgb
  have hww := weightedL1_log_lt_top a (T + R) (2 * A₀) ha hS (by linarith) w hwb
  have hfw := weightedL1_log_lt_top a (T + R) Cf ha hS (by linarith) f hfb
  have hpg (x : ℝ) : lowPass R g x = f x - lowPass R f x :=
    lowPass_sub_of_weighted R hRp w f hwc.aestronglyMeasurable hfc.aestronglyMeasurable hww hfw x
  let E₁ := lowPass R (fun y ↦ qh y * g y)
  let E₂ := fun x ↦ lowPass R (fun y ↦ ql y * g y) x - ql x * lowPass R g x
  let E₃ := fun x ↦ ql x * lowPass R g x
  have hsplit : lowPass R (fun y ↦ q y * g y) = fun x ↦ (E₁ x + E₂ x) + E₃ x := by
    have heq : (fun y ↦ q y * g y) = fun y ↦ qh y * g y + ql y * g y := by
      funext y
      dsimp only [qh]
      ring
    funext x
    rw [heq, lowPass_add_of_weighted R hRp (fun y ↦ qh y * g y) (fun y ↦ ql y * g y)
      (hqhc.mul hgc).aestronglyMeasurable
      (hqlc.mul hgc).aestronglyMeasurable hhiw hloww]
    dsimp only [E₁, E₂, E₃]
    ring
  have he₁ := h₁ T hT R hR uL uM h Q hQ t ht
  have he₂ := h₂ T hT R hR uL uM h Q hQ t ht
  have he₃ := h₃ T hT R hR uL uM h Q hQ t ht
  have he₃' : sigmaL2 R E₃ ≤
      ENNReal.ofReal (C₃ * Real.log (T + R) ^ qexp) * sigmaL2 R f +
        ENNReal.ofReal (C₃ * Real.log (T + R) ^ (p / 2) * R ^ (-(1 / 2 : ℝ) + 4 * δ)) := by
    have heq : E₃ = fun x ↦ ql x * (f x - lowPass R f x) := by
      funext x
      exact congrArg (fun z ↦ ql x * z) (hpg x)
    rw [heq]
    exact he₃
  change sigmaL2 R (lowPass R (fun y ↦ q y * g y)) ≤ _
  rw [hsplit, mass_sqrt_eq_sigma R w hwc.aestronglyMeasurable]
  have hnorm := ((sigma_add R (fun x ↦ E₁ x + E₂ x) E₃).trans
    (add_le_add (sigma_add R E₁ E₂) le_rfl)).trans (add_le_add (add_le_add he₁ he₂) he₃')
  refine hnorm.trans ?_
  have herror : ENNReal.ofReal (C₁ * R ^ (-(1 / 2 : ℝ) + 4 * δ) * Real.log (T + R) ^ (p / 2)) +
      ENNReal.ofReal (C₂ * R ^ (-(1 / 2 : ℝ) + 4 * δ) * Real.log (T + R) ^ (p / 2)) +
      ENNReal.ofReal (C₃ * Real.log (T + R) ^ (p / 2) * R ^ (-(1 / 2 : ℝ) + 4 * δ)) =
      ENNReal.ofReal (C * Real.log (T + R) ^ (p / 2) * R ^ (-(1 / 2 : ℝ) + 4 * δ)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [C]
    ring
  calc
    _ = ENNReal.ofReal (C₃ * Real.log (T + R) ^ qexp) * sigmaL2 R f +
        (ENNReal.ofReal (C₁ * R ^ (-(1 / 2 : ℝ) + 4 * δ) * Real.log (T + R) ^ (p / 2)) +
        ENNReal.ofReal (C₂ * R ^ (-(1 / 2 : ℝ) + 4 * δ) * Real.log (T + R) ^ (p / 2)) +
        ENNReal.ofReal (C₃ * Real.log (T + R) ^ (p / 2) * R ^ (-(1 / 2 : ℝ) + 4 * δ))) := by ring
    _ ≤ _ := by
      rw [herror]
      refine add_le_add ?_ le_rfl
      apply mul_le_mul _ le_rfl zero_le zero_le
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₃C
        (Real.rpow_nonneg hlpos.le qexp))

end InfiniteVolume
