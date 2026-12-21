module
public import InfiniteVolume.LittlewoodPaley.Weighted
import InfiniteVolume.LittlewoodPaley.Kernel
import InfiniteVolume.LittlewoodPaley.Operators

/-!
# Commutator estimate

Lemma 2.6 of the manuscript (`prelim:lem-commutator`, `.tex` lines 389–395),
`InfiniteVolume.sigmaL2_commutator_le`, for differentiable `Q` (Deviation 13 in
`docs/ERRATA-AND-DEVIATIONS.md`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace InfiniteVolume

private lemma jp_pos' (x : ℝ) : 0 < jp x := by
  unfold jp
  positivity

private lemma weightedSup_apply_bound (w : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    ENNReal.ofReal (w x) * ‖f x‖ₑ ≤ weightedSup w f := by
  exact le_iSup (fun x : ℝ => ENNReal.ofReal (w x) * ‖f x‖ₑ) x

private lemma weightedSup_pointwise_bound (δ : ℝ) (f : ℝ → ℂ)
    (hW : weightedSup (fun x : ℝ => jp x ^ (-δ)) f ≠ ∞) (x : ℝ) :
    ‖f x‖ ≤ (weightedSup (fun x : ℝ => jp x ^ (-δ)) f).toReal * jp x ^ δ := by
  have hweight : 0 < jp x ^ (-δ) := Real.rpow_pos_of_pos (jp_pos' x) _
  have hle := ENNReal.toReal_mono hW (weightedSup_apply_bound _ _ x)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hweight.le] at hle
  have hnorm : (‖f x‖ₑ).toReal = ‖f x‖ := by
    simp [enorm]
  rw [hnorm] at hle
  have hpow : jp x ^ (-δ) * jp x ^ δ = 1 := by
    rw [← Real.rpow_add (jp_pos' x), neg_add_cancel, Real.rpow_zero]
  calc
    ‖f x‖ = ‖f x‖ * (jp x ^ (-δ) * jp x ^ δ) := by rw [hpow, mul_one]
    _ = (jp x ^ (-δ) * ‖f x‖) * jp x ^ δ := by ring
    _ ≤ (weightedSup (fun x : ℝ => jp x ^ (-δ)) f).toReal * jp x ^ δ :=
      mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (jp_pos' x).le _)

private lemma jp_ge_one' (x : ℝ) : 1 ≤ jp x := by
  unfold jp
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x ^ 2 by nlinarith [sq_nonneg x])
  simpa using h

private lemma jp_le_one_add_abs' (x : ℝ) : jp x ≤ 1 + |x| := by
  unfold jp
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg (1 - |x|), abs_nonneg x, sq_abs x]

private lemma lpKernelOne_weighted_integrable (m : ℕ) :
    Integrable (fun z : ℝ => ‖lpKernelOne z‖ * |z| * jp z ^ m) := by
  have h0 : Integrable (fun z : ℝ => ‖lpKernelOne z‖) := lpKernelOne.integrable.norm
  have hm : Integrable (fun z : ℝ => |z| ^ (m + 1) * ‖lpKernelOne z‖) := by
    simpa only [Real.norm_eq_abs] using lpKernelOne.integrable_pow_mul volume (m + 1)
  have hsum : Integrable
      (fun z : ℝ => ‖lpKernelOne z‖ + |z| ^ (m + 1) * ‖lpKernelOne z‖) :=
    h0.add hm
  have hmajor : Integrable (fun z : ℝ => 2 ^ (m + 1) *
      (‖lpKernelOne z‖ + |z| ^ (m + 1) * ‖lpKernelOne z‖)) := hsum.const_mul _
  have hcont : Continuous (fun z : ℝ => ‖lpKernelOne z‖ * |z| * jp z ^ m) := by
    fun_prop [jp, lpKernelOne]
  apply hmajor.mono' hcont.aestronglyMeasurable
  filter_upwards with z
  have hj : jp z ^ m ≤ (1 + |z|) ^ m := by
    exact pow_le_pow_left₀ (jp_pos' z).le (jp_le_one_add_abs' z) _
  have hz : |z| * (1 + |z|) ^ m ≤ (1 + |z|) ^ (m + 1) := by
    calc
      |z| * (1 + |z|) ^ m ≤ (1 + |z|) * (1 + |z|) ^ m := by
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg z]) (by positivity)
      _ = (1 + |z|) ^ (m + 1) := by rw [pow_succ]; ring
  have hpow := add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg z) (m + 1)
  have hpow' : (1 + |z|) ^ (m + 1) ≤ 2 ^ m * (1 + |z| ^ (m + 1)) := by
    simpa using hpow
  have htwo : (2 : ℝ) ^ m ≤ 2 ^ (m + 1) := by
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
  have hsum' : (1 + |z|) ^ (m + 1) ≤ 2 ^ (m + 1) * (1 + |z| ^ (m + 1)) :=
    calc
      _ ≤ 2 ^ m * (1 + |z| ^ (m + 1)) := hpow'
      _ ≤ 2 ^ (m + 1) * (1 + |z| ^ (m + 1)) :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
  have hnorm : 0 ≤ ‖lpKernelOne z‖ * |z| * jp z ^ m :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (pow_nonneg (jp_pos' z).le _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnorm]
  calc
    ‖lpKernelOne z‖ * |z| * jp z ^ m =
        (‖lpKernelOne z‖ * |z|) * jp z ^ m := by ring
    _ ≤ (‖lpKernelOne z‖ * |z|) * (1 + |z|) ^ m :=
      mul_le_mul_of_nonneg_left hj (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    _ = ‖lpKernelOne z‖ * (|z| * (1 + |z|) ^ m) := by ring
    _ ≤ ‖lpKernelOne z‖ * (1 + |z|) ^ (m + 1) :=
      mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ ≤ ‖lpKernelOne z‖ * (2 ^ (m + 1) * (1 + |z| ^ (m + 1))) :=
      mul_le_mul_of_nonneg_left hsum' (norm_nonneg _)
    _ = 2 ^ (m + 1) * (‖lpKernelOne z‖ + |z| ^ (m + 1) * ‖lpKernelOne z‖) := by ring

end InfiniteVolume

namespace InfiniteVolume

private lemma jp_add_le' (x y : ℝ) : jp (x + y) ≤ Real.sqrt 2 * jp x * jp y := by
  have hsqx : jp x ^ 2 = 1 + x ^ 2 := by
    unfold jp
    rw [Real.sq_sqrt (by positivity)]
  have hsqy : jp y ^ 2 = 1 + y ^ 2 := by
    unfold jp
    rw [Real.sq_sqrt (by positivity)]
  have hsq : 1 + (x + y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x * y - 1)]
  have hright : 0 ≤ Real.sqrt 2 * jp x * jp y :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (jp_pos' x).le) (jp_pos' y).le
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact hright
  · calc
      1 + (x + y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) := hsq
      _ = (Real.sqrt 2 * jp x * jp y) ^ 2 := by
        rw [show (Real.sqrt 2 * jp x * jp y) ^ 2 =
          2 * (1 + x ^ 2) * (1 + y ^ 2) by
            rw [show (Real.sqrt 2 * jp x * jp y) ^ 2 =
                (Real.sqrt 2) ^ 2 * jp x ^ 2 * jp y ^ 2 by ring,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsqx, hsqy]]

private lemma jp_mul_rpow_le' (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    jp (x + y) ^ δ ≤ (Real.sqrt 2) ^ δ * jp x ^ δ * jp y ^ δ := by
  have hbase := jp_add_le' x y
  have hpow := Real.rpow_le_rpow (jp_pos' (x + y)).le hbase hδ.le
  have hsqrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  rw [Real.mul_rpow (mul_nonneg hsqrt2 (jp_pos' x).le) (jp_pos' y).le,
    Real.mul_rpow hsqrt2 (jp_pos' x).le] at hpow
  exact hpow

private lemma deriv_Q_increment_bound (δ : ℝ) (hδ : 0 < δ) (Q : ℝ → ℂ)
    (hQ : Differentiable ℝ Q) (CQ : ℝ) (hCQ : 0 ≤ CQ)
    (hderiv : ∀ x, ‖deriv Q x‖ ≤ CQ * jp x ^ δ) (x y : ℝ) :
    ‖Q y - Q x‖ ≤ (CQ * (Real.sqrt 2) ^ δ) * |y - x| * jp x ^ δ * jp (y - x) ^ δ := by
  let B := CQ * (Real.sqrt 2) ^ δ * jp x ^ δ * jp (y - x) ^ δ
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCQ
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      (Real.rpow_nonneg (jp_pos' x).le _))
      (Real.rpow_nonneg (jp_pos' (y - x)).le _)
  have hbound (t : ℝ) (ht : t ∈ Set.uIcc x y) :
      ‖deriv Q t‖ ≤ B := by
    have hseg : t = x + (t - x) := by ring
    have hdist : |t - x| ≤ |y - x| := by
      rcases le_total x y with hxy | hyx
      · rw [Set.uIcc_of_le hxy] at ht
        calc
          |t - x| = t - x := abs_of_nonneg (sub_nonneg.mpr ht.1)
          _ ≤ y - x := sub_le_sub_right ht.2 x
          _ = |y - x| := (abs_of_nonneg (sub_nonneg.mpr hxy)).symm
      · rw [Set.uIcc_of_ge hyx] at ht
        calc
          |t - x| = x - t := by
            rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
            ring
          _ ≤ x - y := sub_le_sub_left ht.1 x
          _ = |y - x| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
            ring
    have hpeetre := jp_mul_rpow_le' δ hδ x (t - x)
    have hpeetre' : jp t ^ δ ≤ (Real.sqrt 2) ^ δ * jp x ^ δ * jp (t - x) ^ δ := by
      calc
        jp t ^ δ = jp (x + (t - x)) ^ δ := by
          congr 2
        _ ≤ (Real.sqrt 2) ^ δ * jp x ^ δ * jp (t - x) ^ δ := hpeetre
    have hdistjp : jp (t - x) ≤ jp (y - x) := by
      change Real.sqrt (1 + (t - x) ^ 2) ≤ Real.sqrt (1 + (y - x) ^ 2)
      apply Real.sqrt_le_sqrt
      have hsq : (t - x) ^ 2 ≤ (y - x) ^ 2 := by
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg (t - x)) (abs_nonneg (y - x))).2 hdist
      nlinarith [hsq]
    have hpow := Real.rpow_le_rpow (jp_pos' (t - x)).le hdistjp hδ.le
    calc
      ‖deriv Q t‖ ≤ CQ * jp t ^ δ := hderiv t
      _ ≤ CQ * ((Real.sqrt 2) ^ δ * jp x ^ δ * jp (t - x) ^ δ) := by
        exact mul_le_mul_of_nonneg_left hpeetre' hCQ
      _ ≤ B := by
        dsimp [B]
        calc
          CQ * ((Real.sqrt 2) ^ δ * jp x ^ δ * jp (t - x) ^ δ) =
              CQ * (Real.sqrt 2) ^ δ * jp x ^ δ * jp (t - x) ^ δ := by ring
          _ ≤ CQ * (Real.sqrt 2) ^ δ * jp x ^ δ * jp (y - x) ^ δ := by
            exact mul_le_mul_of_nonneg_left hpow
              (mul_nonneg (mul_nonneg hCQ (Real.rpow_nonneg (by positivity) δ))
                (Real.rpow_nonneg (jp_pos' x).le δ))
          _ = B := by ring
  rcases le_total x y with hxy | hyx
  · have hdiff := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := Q) (f' := deriv Q) (a := x) (b := y)
      (fun t ht => (hQ t).hasDerivAt.hasDerivWithinAt)
      (fun t ht => hbound t (by
        rw [Set.uIcc_of_le hxy]
        exact ⟨ht.1, ht.2.le⟩)) y ⟨hxy, le_rfl⟩
    have hlen : |y - x| = y - x := abs_of_nonneg (sub_nonneg.mpr hxy)
    calc
      ‖Q y - Q x‖ ≤ B * |y - x| := by
        calc
          ‖Q y - Q x‖ ≤ B * (y - x) := hdiff
          _ = B * |y - x| := by rw [hlen]
      _ = (CQ * (Real.sqrt 2) ^ δ) * |y - x| * jp x ^ δ * jp (y - x) ^ δ := by
        dsimp [B]
        ring
  · have hdiff := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := Q) (f' := deriv Q) (a := y) (b := x)
      (fun t ht => (hQ t).hasDerivAt.hasDerivWithinAt)
      (fun t ht => hbound t (by
        rw [Set.uIcc_of_ge hyx]
        exact ⟨ht.1, ht.2.le⟩)) x ⟨hyx, le_rfl⟩
    have hlen : x - y = |y - x| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
      ring
    rw [norm_sub_rev] at hdiff
    calc
      ‖Q y - Q x‖ ≤ B * |y - x| := by rw [← hlen]; exact hdiff
      _ = (CQ * (Real.sqrt 2) ^ δ) * |y - x| * jp x ^ δ * jp (y - x) ^ δ := by
        dsimp [B]
        ring

end InfiniteVolume

namespace InfiniteVolume

private lemma jp_sq' (x : ℝ) : jp x ^ 2 = 1 + x ^ 2 := by
  unfold jp
  rw [Real.sq_sqrt (by positivity)]

private lemma jp_abs_le' (x : ℝ) : |x| ≤ jp x := by
  unfold jp
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

private lemma jp_mul_le' {R : ℝ} (hR : 1 ≤ R) (t : ℝ) : jp (R * t) ≤ R * jp t := by
  change Real.sqrt (1 + (R * t) ^ 2) ≤ R * jp t
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact mul_nonneg (by linarith) (jp_pos' t).le
  · calc
      1 + (R * t) ^ 2 ≤ R ^ 2 * (1 + t ^ 2) := by
        have hR2 : 1 ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
        nlinarith [sq_nonneg t]
      _ = (R * jp t) ^ 2 := by rw [mul_pow, jp_sq' t]

private lemma jp_neg' (x : ℝ) : jp (-x) = jp x := by
  simp [jp]

private lemma integrable_jp_rpow_exp_abs (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun x : ℝ => jp x ^ s * Real.exp (-|x|)) := by
  have hExp : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1)
    have h' : IntegrableOn (fun t : ℝ => t ^ (0 : ℝ) * Real.exp (-(1 * t ^ (1 : ℝ))))
        (Set.Ioi 0) := by simpa using h
    refine h'.congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp [Real.rpow_zero, Real.rpow_one]
  have hPow : IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-t)) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (by linarith : (-1 : ℝ) < s) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1)
    have h' : IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-(1 * t ^ (1 : ℝ))))
        (Set.Ioi 0) := by simpa using h
    refine h'.congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp [Real.rpow_one]
  have hmajor : IntegrableOn
      (fun t : ℝ => 2 ^ s * (Real.exp (-t) + t ^ s * Real.exp (-t))) (Set.Ioi 0) := by
    exact (hExp.add hPow).const_mul (2 ^ s)
  have hpos : IntegrableOn (fun t : ℝ => jp t ^ s * Real.exp (-|t|)) (Set.Ioi 0) := by
    apply hmajor.mono'
    · fun_prop [jp]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hj : jp t ≤ 1 + t := by
        simpa [abs_of_pos ht] using jp_le_one_add_abs' t
      have hr := Real.rpow_le_rpow (jp_pos' t).le hj hs
      have hmax : (1 + t) ^ s ≤ 2 ^ s * (1 + t ^ s) := by
        have hbase : 1 + t ≤ 2 * max 1 t := by
          by_cases ht' : t ≤ 1
          · rw [max_eq_left ht']
            linarith
          · rw [max_eq_right (le_of_not_ge ht')]
            linarith
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have hpow := Real.rpow_le_rpow (by linarith) hbase hs
        have hmaxpow : (max 1 t) ^ s ≤ 1 + t ^ s := by
          by_cases ht' : t ≤ 1
          · rw [max_eq_left ht']
            calc
              1 ^ s = 1 := Real.one_rpow _
              _ ≤ 1 + t ^ s := le_add_of_nonneg_right (Real.rpow_nonneg ht0.le s)
          · rw [max_eq_right (le_of_not_ge ht')]
            linarith [Real.rpow_nonneg ht0.le s]
        have hmax0 : 0 ≤ max 1 t := le_max_of_le_left (by norm_num)
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hmax0] at hpow
        calc
          (1 + t) ^ s ≤ 2 ^ s * (max 1 t) ^ s := hpow
          _ ≤ 2 ^ s * (1 + t ^ s) := mul_le_mul_of_nonneg_left hmaxpow (by positivity)
      rw [abs_of_pos ht]
      have htgt : 0 ≤ jp t ^ s * Real.exp (-|t|) :=
        mul_nonneg (Real.rpow_nonneg (jp_pos' t).le _) (Real.exp_nonneg _)
      have htgt' : 0 ≤ jp t ^ s * Real.exp (-t) :=
        mul_nonneg (Real.rpow_nonneg (jp_pos' t).le _) (Real.exp_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg htgt']
      have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      calc
        jp t ^ s * Real.exp (-t) ≤ (1 + t) ^ s * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hr hexp
        _ ≤ 2 ^ s * (1 + t ^ s) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hmax (Real.exp_nonneg _)
        _ = 2 ^ s * (Real.exp (-t) + t ^ s * Real.exp (-t)) := by ring
  have hposIci : IntegrableOn (fun t : ℝ => jp t ^ s * Real.exp (-|t|)) (Set.Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 hpos
  have hposIci' : IntegrableOn (fun t : ℝ => jp t ^ s * Real.exp (-|t|))
      (Set.Ici (-(0 : ℝ))) := by simpa using hposIci
  have hneg' : IntegrableOn
      (fun x : ℝ => jp (-x) ^ s * Real.exp (-|(-x)|)) (Set.Iic (0 : ℝ)) :=
    hposIci'.comp_neg_Iic (f := fun t : ℝ => jp t ^ s * Real.exp (-|t|))
      (μ := volume) (c := (0 : ℝ))
  have hneg : IntegrableOn (fun x : ℝ => jp x ^ s * Real.exp (-|x|)) (Set.Iic 0) := by
    refine hneg'.congr_fun ?_ measurableSet_Iic
    intro x hx
    simp [jp_neg']
  have hsplit : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by
    ext x
    simp
  rw [← integrableOn_univ, ← hsplit, integrableOn_union]
  exact ⟨hneg, hposIci⟩

private lemma integral_sigmaMoment (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      Integrable (fun x : ℝ => jp x ^ (4 * δ) * sigmaWeight R x) ∧
        ∫ x : ℝ, jp x ^ (4 * δ) * sigmaWeight R x ≤ C * R ^ (1 + 4 * δ) := by
  let s : ℝ := 4 * δ
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hJInt := integrable_jp_rpow_exp_abs s hs
  let H : ℝ → ℝ := fun x => jp x ^ s * Real.exp (-|x|)
  let J : ℝ := ∫ x : ℝ, H x
  have hJnonneg : 0 ≤ J := by
    apply integral_nonneg_of_ae
    filter_upwards with x
    exact mul_nonneg (Real.rpow_nonneg (jp_pos' x).le _) (Real.exp_nonneg _)
  refine ⟨J + 1, by linarith, ?_⟩
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  let F : ℝ → ℝ := fun x => jp x ^ s * Real.exp (-|x / R|)
  let G : ℝ → ℝ := fun t => jp (R * t) ^ s * Real.exp (-|t|)
  have hGint : Integrable G := by
    have hmaj : Integrable (fun t : ℝ => R ^ s * H t) := hJInt.const_mul _
    have hcont : Continuous (fun t : ℝ => jp (R * t) ^ s * Real.exp (-|t|)) := by
      fun_prop [jp]
    apply hmaj.mono' hcont.aestronglyMeasurable
    filter_upwards with t
    have hpow : jp (R * t) ^ s ≤ (R * jp t) ^ s :=
      Real.rpow_le_rpow (jp_pos' (R*t)).le (jp_mul_le' hR t) hs
    have hmul : (R * jp t) ^ s = R ^ s * jp t ^ s :=
      Real.mul_rpow hRpos.le (jp_pos' t).le
    rw [hmul] at hpow
    have hn : 0 ≤ G t := mul_nonneg (Real.rpow_nonneg (jp_pos' (R*t)).le _) (Real.exp_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    dsimp [G, H]
    calc
      jp (R * t) ^ s * Real.exp (-|t|) ≤ R ^ s * jp t ^ s * Real.exp (-|t|) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = R ^ s * H t := by ring
  have hFG : (fun t : ℝ => F (R * t)) = G := by
    funext t
    dsimp [F, G]
    have habs : |R * t / R| = |t| := by
      rw [mul_div_cancel_left₀ t hRpos.ne']
    rw [habs]
  have hFint : Integrable F := by
    have h := (integrable_comp_mul_left_iff F hRpos.ne').mp ?_
    · exact h
    · simpa only [hFG] using hGint
  have hscale : ∫ t : ℝ, G t = R⁻¹ * ∫ x : ℝ, F x := by
    calc
      ∫ t : ℝ, G t = ∫ t : ℝ, F (R * t) := by rw [hFG]
      _ = |R⁻¹| • ∫ x : ℝ, F x := MeasureTheory.Measure.integral_comp_mul_left F R
      _ = R⁻¹ * ∫ x : ℝ, F x := by simp [smul_eq_mul, abs_of_pos (inv_pos.mpr hRpos)]
  have hGle : ∫ t : ℝ, G t ≤ R ^ s * J := by
    have hmul : Integrable (fun t : ℝ => R ^ s * H t) := hJInt.const_mul _
    have hpoint : ∀ t : ℝ, G t ≤ R ^ s * H t := by
      intro t
      have hpow : jp (R * t) ^ s ≤ R ^ s * jp t ^ s := by
        have h₁ := Real.rpow_le_rpow (jp_pos' (R*t)).le (jp_mul_le' hR t) hs
        rw [Real.mul_rpow hRpos.le (jp_pos' t).le] at h₁
        exact h₁
      calc
        G t = jp (R * t) ^ s * Real.exp (-|t|) := rfl
        _ ≤ (R ^ s * jp t ^ s) * Real.exp (-|t|) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
        _ = R ^ s * H t := by ring
    have hint := integral_mono hGint hmul hpoint
    simpa [H, J, integral_const_mul] using hint
  have hFscale : ∫ x : ℝ, F x = R * ∫ t : ℝ, G t := by
    calc
      ∫ x : ℝ, F x = R * (R⁻¹ * ∫ x : ℝ, F x) := by field_simp
      _ = R * ∫ t : ℝ, G t := by rw [← hscale]
  have hσcont : Continuous (fun x : ℝ => jp x ^ s * sigmaWeight R x) := by
    fun_prop [jp, sigmaWeight]
  have hσint : Integrable (fun x : ℝ => jp x ^ s * sigmaWeight R x) := by
    apply hFint.mono' hσcont.aestronglyMeasurable
    filter_upwards with x
    have hj : |x / R| ≤ jp (x / R) := jp_abs_le' _
    have hExp : Real.exp (-jp (x / R)) ≤ Real.exp (-|x / R|) :=
      Real.exp_monotone (by linarith)
    have hn : 0 ≤ jp x ^ s := Real.rpow_nonneg (jp_pos' x).le _
    have hnonneg : 0 ≤ jp x ^ s * sigmaWeight R x := by
      exact mul_nonneg hn (Real.exp_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    change jp x ^ s * Real.exp (-jp (x / R)) ≤
      jp x ^ s * Real.exp (-|x / R|)
    exact mul_le_mul_of_nonneg_left hExp hn
  have hσle : ∀ x : ℝ, jp x ^ s * sigmaWeight R x ≤ F x := by
    intro x
    have hj : |x / R| ≤ jp (x / R) := jp_abs_le' _
    have hExp : Real.exp (-jp (x / R)) ≤ Real.exp (-|x / R|) :=
      Real.exp_monotone (by linarith)
    change jp x ^ s * Real.exp (-jp (x / R)) ≤
      jp x ^ s * Real.exp (-|x / R|)
    exact mul_le_mul_of_nonneg_left hExp (Real.rpow_nonneg (jp_pos' x).le _)
  have hσF := integral_mono hσint hFint hσle
  have hFnonneg : 0 ≤ ∫ x : ℝ, F x := by
    apply integral_nonneg_of_ae
    filter_upwards with x
    exact mul_nonneg (Real.rpow_nonneg (jp_pos' x).le _) (Real.exp_nonneg _)
  have hpower : 0 ≤ R ^ s := Real.rpow_nonneg hRpos.le _
  have hfinal : ∫ x : ℝ, jp x ^ s * sigmaWeight R x ≤ (J + 1) * R ^ (1 + s) := by
    calc
      _ ≤ ∫ x : ℝ, F x := hσF
      _ = R * ∫ t : ℝ, G t := hFscale
      _ ≤ R * (R ^ s * J) := by
        exact mul_le_mul_of_nonneg_left hGle hRpos.le
      _ ≤ (J + 1) * R ^ (1 + s) := by
        rw [Real.rpow_add hRpos 1 s, Real.rpow_one]
        nlinarith [hJnonneg, hpower, mul_nonneg hRpos.le hpower]
  constructor
  · simpa [s] using hσint
  · simpa [s] using hfinal

end InfiniteVolume

namespace InfiniteVolume

private lemma jp_div_le' {R : ℝ} (hR : 1 ≤ R) (t : ℝ) : jp (t / R) ≤ jp t := by
  apply Real.sqrt_le_sqrt
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hratio : |t / R| ≤ |t| := by
    rw [abs_div, abs_of_pos hRpos]
    exact div_le_self (abs_nonneg t) (by linarith)
  have hsq : |t / R| ^ 2 ≤ |t| ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hratio
  have hsq' : (t / R) ^ 2 ≤ t ^ 2 := by simpa only [sq_abs] using hsq
  nlinarith [hsq']

private lemma lpKernel_weighted_moment (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      Integrable (fun z : ℝ => ‖lpKernel R z‖ * |z| * jp z ^ D) ∧
        ∫ z : ℝ, ‖lpKernel R z‖ * |z| * jp z ^ D ≤ C * R⁻¹ := by
  obtain ⟨m, hm⟩ := exists_nat_gt D
  have hDm : D ≤ (m : ℝ) := hm.le
  have hDm1 : D ≤ (m + 1 : ℝ) := by linarith
  have hKernelM := lpKernelOne_weighted_integrable m
  have hHcont : Continuous (fun t : ℝ => ‖lpKernelOne t‖ * |t| * jp t ^ D) := by
    fun_prop [jp, lpKernelOne]
  have hHInt : Integrable (fun t : ℝ => ‖lpKernelOne t‖ * |t| * jp t ^ D) := by
    apply hKernelM.mono' hHcont.aestronglyMeasurable
    filter_upwards with t
    have hp : jp t ^ D ≤ jp t ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (jp_ge_one' t) hDm
    have hn : 0 ≤ ‖lpKernelOne t‖ * |t| * jp t ^ D :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))
        (Real.rpow_nonneg (jp_pos' t).le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    calc
      ‖lpKernelOne t‖ * |t| * jp t ^ D =
          (‖lpKernelOne t‖ * |t|) * jp t ^ D := by ring
      _ ≤ (‖lpKernelOne t‖ * |t|) * jp t ^ (m : ℝ) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      _ = ‖lpKernelOne t‖ * |t| * jp t ^ m := by simp [Real.rpow_natCast]
  let H : ℝ → ℝ := fun t => ‖lpKernelOne t‖ * |t| * jp t ^ D
  let M : ℝ := ∫ t : ℝ, H t
  have hMnonneg : 0 ≤ M := by
    apply integral_nonneg_of_ae
    filter_upwards with t
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      (Real.rpow_nonneg (jp_pos' t).le _)
  have hMpos : 0 < M + 1 := by linarith
  refine ⟨M + 1, hMpos, ?_⟩
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  let G : ℝ → ℝ := fun t => ‖lpKernelOne t‖ * |t| * jp (t / R) ^ D
  have hGcont : Continuous (fun t : ℝ =>
      ‖lpKernelOne t‖ * |t| * jp (t / R) ^ D) := by fun_prop [jp, lpKernelOne]
  have hGInt : Integrable G := by
    change Integrable (fun t : ℝ => ‖lpKernelOne t‖ * |t| * jp (t / R) ^ D)
    apply hHInt.mono' hGcont.aestronglyMeasurable
    filter_upwards with t
    have hp := Real.rpow_le_rpow (jp_pos' (t/R)).le (jp_div_le' hR t) hD
    have hn : 0 ≤ G t := mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      (Real.rpow_nonneg (jp_pos' (t/R)).le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    dsimp [G, H]
    exact mul_le_mul_of_nonneg_left hp (mul_nonneg (norm_nonneg _) (abs_nonneg _))
  have hkernel (z : ℝ) :
      ‖lpKernel R z‖ * |z| * jp z ^ D = G (R * z) := by
    have hkernelNorm : ‖lpKernel R z‖ = R * ‖lpKernelOne (R * z)‖ := by
      rw [lpKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
    rw [hkernelNorm]
    have habs : |R * z| = R * |z| := by rw [abs_mul, abs_of_pos hRpos]
    calc
      R * ‖lpKernelOne (R * z)‖ * |z| * jp z ^ D =
          ‖lpKernelOne (R * z)‖ * |R * z| * jp z ^ D := by rw [habs]; ring
      _ = G (R * z) := by
        dsimp [G]
        rw [mul_div_cancel_left₀ z hRpos.ne']
  have hMomentInt : Integrable
      (fun z : ℝ => ‖lpKernel R z‖ * |z| * jp z ^ D) := by
    have hcomp := hGInt.comp_mul_left' hRpos.ne'
    apply hcomp.congr
    filter_upwards with z
    exact (hkernel z).symm
  have hscale :
      ∫ z : ℝ, ‖lpKernel R z‖ * |z| * jp z ^ D = R⁻¹ * ∫ t : ℝ, G t := by
    calc
      ∫ z : ℝ, ‖lpKernel R z‖ * |z| * jp z ^ D = ∫ z : ℝ, G (R * z) := by
        apply integral_congr_ae
        filter_upwards with z
        exact hkernel z
      _ = |R⁻¹| • ∫ t : ℝ, G t := MeasureTheory.Measure.integral_comp_mul_left G R
      _ = R⁻¹ * ∫ t : ℝ, G t := by simp [smul_eq_mul, abs_of_pos (inv_pos.mpr hRpos)]
  have hGle : ∫ t : ℝ, G t ≤ M := by
    have hpoint : ∀ t : ℝ, G t ≤ H t := by
      intro t
      have hp := Real.rpow_le_rpow (jp_pos' (t/R)).le (jp_div_le' hR t) hD
      dsimp [G, H]
      exact mul_le_mul_of_nonneg_left hp (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    simpa [H, M] using integral_mono hGInt hHInt hpoint
  have htarget : ∫ z : ℝ, ‖lpKernel R z‖ * |z| * jp z ^ D ≤ (M + 1) * R⁻¹ := by
    rw [hscale]
    calc
      R⁻¹ * ∫ t : ℝ, G t ≤ R⁻¹ * M :=
        mul_le_mul_of_nonneg_left hGle (inv_nonneg.mpr hRpos.le)
      _ = M * R⁻¹ := by ring
      _ ≤ (M + 1) * R⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hRpos.le)
  exact ⟨hMomentInt, htarget⟩

private lemma lpKernel_weighted_plain_integrable (R D : ℝ) (hR : 1 ≤ R) (hD : 0 ≤ D) :
    Integrable (fun z : ℝ => ‖lpKernel R z‖ * jp z ^ D) := by
  obtain ⟨m, hm⟩ := exists_nat_gt D
  have hDm : D ≤ (m : ℝ) := hm.le
  have hDm1 : D ≤ ((m + 1 : ℕ) : ℝ) := by
    exact le_trans hDm (by exact_mod_cast Nat.le_succ m)
  have hKernelM := lpKernelOne_weighted_integrable (m + 1)
  have h0 : Integrable (fun z : ℝ => ‖lpKernelOne z‖) := lpKernelOne.integrable.norm
  have hH : Integrable (fun z : ℝ => ‖lpKernelOne z‖ * jp z ^ D) := by
    have hsum := h0.add hKernelM
    have hmajor := hsum.const_mul (2 ^ (m + 1))
    have hcont : Continuous (fun z : ℝ => ‖lpKernelOne z‖ * jp z ^ D) := by
      fun_prop [jp, lpKernelOne]
    apply hmajor.mono' hcont.aestronglyMeasurable
    filter_upwards with z
    have hpowR : jp z ^ D ≤ jp z ^ ((m + 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (jp_ge_one' z) hDm1
    have hpow : jp z ^ D ≤ jp z ^ (m + 1) := by
      simpa only [Real.rpow_natCast] using hpowR
    have hn : 0 ≤ ‖lpKernelOne z‖ * jp z ^ D :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (jp_pos' z).le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    by_cases hz : 1 ≤ |z|
    · calc
        ‖lpKernelOne z‖ * jp z ^ D ≤ ‖lpKernelOne z‖ * jp z ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1) := by
          calc
            ‖lpKernelOne z‖ * jp z ^ (m + 1) =
                (‖lpKernelOne z‖ * 1) * jp z ^ (m + 1) := by ring
            _ ≤ (‖lpKernelOne z‖ * |z|) * jp z ^ (m + 1) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
                (pow_nonneg (jp_pos' z).le _)
            _ = ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1) := by ring
        _ ≤ 2 ^ (m + 1) * (‖lpKernelOne z‖ +
            ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1)) := by
          have hunit : 1 ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
          have hnonneg : 0 ≤ ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1) :=
            mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))
              (pow_nonneg (jp_pos' z).le _)
          have hbase : 0 ≤ ‖lpKernelOne z‖ := norm_nonneg _
          have hsum : 0 ≤ ‖lpKernelOne z‖ +
              ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1) := by positivity
          calc
            ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1) ≤
                ‖lpKernelOne z‖ + ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1) := by linarith
            _ ≤ 2 ^ (m + 1) * (‖lpKernelOne z‖ +
                ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1)) := by
              calc
                _ = 1 * (‖lpKernelOne z‖ +
                    ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1)) := by ring
                _ ≤ 2 ^ (m + 1) * (‖lpKernelOne z‖ +
                    ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1)) :=
                  mul_le_mul_of_nonneg_right hunit hsum
    · have hz' : |z| ≤ 1 := le_of_not_ge hz
      have hjp : jp z ≤ Real.sqrt 2 := by
        change Real.sqrt (1 + z ^ 2) ≤ Real.sqrt 2
        apply Real.sqrt_le_sqrt
        have hzsq : |z| ^ 2 ≤ 1 := by
          simpa using (sq_le_sq₀ (abs_nonneg z) (by norm_num : (0 : ℝ) ≤ 1)).2 hz'
        have hsqz : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
        nlinarith [hzsq, hsqz]
      have hbound : jp z ^ D ≤ 2 ^ (m + 1) := by
        have hp := Real.rpow_le_rpow (jp_pos' z).le hjp hD
        have hbase : Real.sqrt 2 ≤ (2 : ℝ) := by
          rw [Real.sqrt_le_iff]
          constructor <;> norm_num
        have hpbase := Real.rpow_le_rpow (Real.sqrt_nonneg _) hbase hD
        have hpow2 : (2 : ℝ) ^ D ≤ 2 ^ ((m + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hDm1
        have hnat : (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) := by
          simp only [Real.rpow_natCast]
        calc
          jp z ^ D ≤ (Real.sqrt 2) ^ D := hp
          _ ≤ 2 ^ D := hpbase
          _ ≤ 2 ^ (m + 1) := by rw [← hnat]; exact hpow2
      calc
        ‖lpKernelOne z‖ * jp z ^ D ≤ ‖lpKernelOne z‖ * 2 ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
        _ ≤ 2 ^ (m + 1) * (‖lpKernelOne z‖ +
            ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1)) := by
          have hunit : 1 ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
          have hnonneg : 0 ≤ ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1) :=
            mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))
              (pow_nonneg (jp_pos' z).le _)
          have hsum : 0 ≤ ‖lpKernelOne z‖ +
              ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1) := by positivity
          calc
            ‖lpKernelOne z‖ * 2 ^ (m + 1) ≤
                2 ^ (m + 1) * ‖lpKernelOne z‖ := by rw [mul_comm]
            _ ≤ 2 ^ (m + 1) * (‖lpKernelOne z‖ +
                ‖lpKernelOne z‖ * |z| * jp z ^ (m + 1)) := by
              exact mul_le_mul_of_nonneg_left
                (le_add_of_nonneg_right hnonneg) (by positivity)
  let G : ℝ → ℝ := fun t => ‖lpKernelOne t‖ * jp (t / R) ^ D
  have hG : Integrable G := by
    have hcont : Continuous (fun t : ℝ => ‖lpKernelOne t‖ * jp (t / R) ^ D) := by
      fun_prop [jp, lpKernelOne]
    apply hH.mono' hcont.aestronglyMeasurable
    filter_upwards with t
    have hp := Real.rpow_le_rpow (jp_pos' (t / R)).le (jp_div_le' hR t) hD
    have hn : 0 ≤ G t := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (jp_pos' (t/R)).le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    dsimp [G]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hcomp : Integrable (fun z : ℝ => R * G (R * z)) :=
    (hG.comp_mul_left' hRpos.ne').const_mul R
  apply hcomp.congr
  filter_upwards with z
  dsimp [G]
  have hnorm : ‖lpKernel R z‖ = R * ‖lpKernelOne (R * z)‖ := by
    rw [lpKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
  rw [hnorm]
  have hdiv : R * z / R = z := by field_simp [hRpos.ne']
  rw [hdiv]
  ring

end InfiniteVolume

namespace InfiniteVolume

private lemma continuous_lpKernel' (R : ℝ) : Continuous (lpKernel R) := by
  change Continuous (fun z : ℝ => (R : ℂ) * lpKernelOne (R * z))
  exact continuous_const.mul
    ((SchwartzMap.continuous lpKernelOne).comp (continuous_const.mul continuous_id))

private lemma lpKernel_shift_weighted_integrable (R x D : ℝ) (hR : 1 ≤ R)
    (hD : 0 < D) :
    Integrable (fun y : ℝ => ‖lpKernel R (x - y)‖ * jp y ^ D) := by
  have hbase := lpKernel_weighted_plain_integrable R D hR hD.le
  let F : ℝ → ℝ := fun z => ‖lpKernel R z‖ * jp (x - z) ^ D
  have hFcont : Continuous F := by
    have hK : Continuous (fun z : ℝ => ‖lpKernel R z‖) := (continuous_lpKernel' R).norm
    have hW : Continuous (fun z : ℝ => jp (x - z) ^ D) := by fun_prop [jp]
    exact hK.mul hW
  have hF : Integrable F := by
    let C : ℝ := (Real.sqrt 2) ^ D * jp x ^ D
    have hC : 0 ≤ C := by
      dsimp [C]
      exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        (Real.rpow_nonneg (jp_pos' x).le _)
    have hmajor : Integrable (fun z : ℝ => C * (‖lpKernel R z‖ * jp z ^ D)) :=
      hbase.const_mul C
    apply hmajor.mono' hFcont.aestronglyMeasurable
    filter_upwards with z
    have hpeetre := jp_mul_rpow_le' D hD x (-z)
    have hneg : jp (-z) = jp z := jp_neg' z
    have hnorm : 0 ≤ ‖lpKernel R z‖ * jp (x - z) ^ D :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (jp_pos' (x - z)).le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnorm]
    dsimp [F, C]
    have hpeetre' : jp (x - z) ^ D ≤
        (Real.sqrt 2) ^ D * jp x ^ D * jp z ^ D := by
      calc
        jp (x - z) ^ D = jp (x + -z) ^ D := by congr 2
        _ ≤ (Real.sqrt 2) ^ D * jp x ^ D * jp (-z) ^ D := hpeetre
        _ = (Real.sqrt 2) ^ D * jp x ^ D * jp z ^ D := by rw [hneg]
    calc
      ‖lpKernel R z‖ * jp (x - z) ^ D ≤
          ‖lpKernel R z‖ * ((Real.sqrt 2) ^ D * jp x ^ D * jp z ^ D) :=
        mul_le_mul_of_nonneg_left hpeetre' (norm_nonneg _)
      _ = (Real.sqrt 2) ^ D * jp x ^ D * (‖lpKernel R z‖ * jp z ^ D) := by ring
  have hcomp := (volume.measurePreserving_sub_left x).integrable_comp
    hF.aestronglyMeasurable
  have hcomp' := hcomp.mpr hF
  apply hcomp'.congr
  filter_upwards with y
  dsimp [F]
  simp [sub_sub_cancel]

end InfiniteVolume

namespace InfiniteVolume

private lemma jp_rpow_mul' (x a b : ℝ) : jp x ^ a * jp x ^ b = jp x ^ (a + b) := by
  rw [← Real.rpow_add (jp_pos' x)]

private lemma integral_shift_kernel_moment (R x D : ℝ) :
    ∫ y : ℝ, ‖lpKernel R (x - y)‖ * |x - y| * jp (x - y) ^ D =
      ∫ z : ℝ, ‖lpKernel R z‖ * |z| * jp z ^ D := by
  let G : ℝ → ℝ := fun z => ‖lpKernel R z‖ * |z| * jp z ^ D
  simpa [G, Homeomorph.toMeasurableEquiv, Homeomorph.coe_subLeft, sub_sub_cancel] using
    (volume.measurePreserving_sub_left x).integral_comp'
      (f := (Homeomorph.subLeft x).toMeasurableEquiv) G

private lemma lowPass_aestronglyMeasurable (R : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (lowPass R f) volume := by
  have hkernel : Continuous (fun p : ℝ × ℝ => lpKernel R (p.1 - p.2)) := by
    exact (continuous_lpKernel' R).comp (continuous_fst.sub continuous_snd)
  have hprod : AEStronglyMeasurable
      (fun p : ℝ × ℝ => lpKernel R (p.1 - p.2) * f p.2) (volume.prod volume) :=
    hkernel.aestronglyMeasurable.mul hf.comp_snd
  exact hprod.integral_prod_right'

end InfiniteVolume

namespace InfiniteVolume

private lemma one_le_jp_rpow' (x s : ℝ) (hs : 0 ≤ s) : 1 ≤ jp x ^ s := by
  have h := Real.rpow_le_rpow_of_exponent_le (jp_ge_one' x) hs
  simpa using h

private lemma Q_growth_bound (δ : ℝ) (hδ : 0 < δ) (Q : ℝ → ℂ)
    (hQ : Differentiable ℝ Q) (Cq : ℝ) (hCq : 0 ≤ Cq)
    (hderiv : ∀ x, ‖deriv Q x‖ ≤ Cq * jp x ^ δ) (y : ℝ) :
    ‖Q y‖ ≤ (‖Q 0‖ + Cq * (Real.sqrt 2) ^ δ) * jp y ^ (δ + 1) := by
  have hinc := deriv_Q_increment_bound δ hδ Q hQ Cq hCq hderiv 0 y
  have hjp0 : jp (0 : ℝ) ^ δ = 1 := by simp [jp]
  have hinc' : ‖Q y - Q 0‖ ≤ Cq * (Real.sqrt 2) ^ δ * |y| * jp y ^ δ := by
    simpa [hjp0] using hinc
  have hyabs : |y| ≤ jp y := jp_abs_le' y
  have hpower : jp y * jp y ^ δ = jp y ^ (δ + 1) := by
    calc
      jp y * jp y ^ δ = jp y ^ 1 * jp y ^ δ := by rw [Real.rpow_one]
      _ = jp y ^ (1 + δ) := jp_rpow_mul' y 1 δ
      _ = jp y ^ (δ + 1) := by congr 1; ring
  have hqnonneg : 0 ≤ Cq * (Real.sqrt 2) ^ δ :=
    mul_nonneg hCq (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hnorm : ‖Q y‖ ≤ ‖Q 0‖ + Cq * (Real.sqrt 2) ^ δ * |y| * jp y ^ δ := by
    calc
      ‖Q y‖ = ‖(Q y - Q 0) + Q 0‖ := by congr 1; abel
      _ ≤ ‖Q y - Q 0‖ + ‖Q 0‖ := norm_add_le _ _
      _ ≤ Cq * (Real.sqrt 2) ^ δ * |y| * jp y ^ δ + ‖Q 0‖ := by nlinarith [hinc']
      _ = ‖Q 0‖ + Cq * (Real.sqrt 2) ^ δ * |y| * jp y ^ δ := by ring
  have hbase : 1 ≤ jp y ^ (δ + 1) := one_le_jp_rpow' y (δ + 1) (by linarith)
  calc
    ‖Q y‖ ≤ ‖Q 0‖ + Cq * (Real.sqrt 2) ^ δ * |y| * jp y ^ δ := hnorm
    _ ≤ ‖Q 0‖ + Cq * (Real.sqrt 2) ^ δ * jp y * jp y ^ δ := by
      have hmul : Cq * (Real.sqrt 2) ^ δ * (|y| * jp y ^ δ) ≤
          Cq * (Real.sqrt 2) ^ δ * (jp y * jp y ^ δ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hyabs (Real.rpow_nonneg (jp_pos' y).le _)) hqnonneg
      nlinarith [hmul]
    _ = ‖Q 0‖ + Cq * (Real.sqrt 2) ^ δ * jp y ^ (δ + 1) := by
      calc
        _ = ‖Q 0‖ + Cq * (Real.sqrt 2) ^ δ * (jp y * jp y ^ δ) := by ring
        _ = ‖Q 0‖ + Cq * (Real.sqrt 2) ^ δ * jp y ^ (δ + 1) := by rw [hpower]
    _ ≤ (‖Q 0‖ + Cq * (Real.sqrt 2) ^ δ) * jp y ^ (δ + 1) := by
      rw [add_mul]
      have hnorm0 := mul_le_mul_of_nonneg_left hbase (norm_nonneg (Q 0))
      have hpnonneg : 0 ≤ jp y ^ (δ + 1) := Real.rpow_nonneg (jp_pos' y).le _
      nlinarith [hnorm0]

private lemma lpKernel_product_integrable (R x D C : ℝ) (hR : 1 ≤ R) (hD : 0 < D)
    (g : ℝ → ℂ) (hg : AEStronglyMeasurable g volume)
    (hgrowth : ∀ y, ‖g y‖ ≤ C * jp y ^ D) :
    Integrable (fun y : ℝ => lpKernel R (x - y) * g y) := by
  have hmajor0 := lpKernel_shift_weighted_integrable R x D hR hD
  have hmajor : Integrable (fun y : ℝ => C * (‖lpKernel R (x - y)‖ * jp y ^ D)) :=
    hmajor0.const_mul C
  have hkernel : AEStronglyMeasurable (fun y : ℝ => lpKernel R (x - y)) volume :=
    ((continuous_lpKernel' R).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hprod := hkernel.mul hg
  apply hmajor.mono' hprod
  filter_upwards with y
  change ‖lpKernel R (x - y) * g y‖ ≤ C * (‖lpKernel R (x - y)‖ * jp y ^ D)
  rw [norm_mul]
  calc
    ‖lpKernel R (x - y)‖ * ‖g y‖ ≤ ‖lpKernel R (x - y)‖ * (C * jp y ^ D) :=
      mul_le_mul_of_nonneg_left (hgrowth y) (norm_nonneg _)
    _ = C * (‖lpKernel R (x - y)‖ * jp y ^ D) := by ring

private lemma sigmaL2_commutator_pointwise_bound (δ : ℝ) (hδ : 0 < δ) (R : ℝ)
    (hR : 1 ≤ R) (Cm : ℝ)
    (hmoment : ∀ R : ℝ, 1 ≤ R →
      Integrable (fun z : ℝ => ‖lpKernel R z‖ * |z| * jp z ^ (2 * δ)) ∧
        ∫ z : ℝ, ‖lpKernel R z‖ * |z| * jp z ^ (2 * δ) ≤ Cm * R⁻¹)
    (f Q : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hQ : Differentiable ℝ Q) (Cq Cf : ℝ) (hCq : 0 ≤ Cq) (hCf : 0 ≤ Cf)
    (hderiv : ∀ x, ‖deriv Q x‖ ≤ Cq * jp x ^ δ)
    (hfbound : ∀ x, ‖f x‖ ≤ Cf * jp x ^ δ) :
    ∀ x : ℝ,
      ‖lowPass R (fun y ↦ Q y * f y) x - Q x * lowPass R f x‖ ≤
        (Cm * ((Real.sqrt 2) ^ δ) ^ 2) * Cq * Cf * jp x ^ (2 * δ) * R⁻¹ := by
  let a : ℝ := (Real.sqrt 2) ^ δ
  let D : ℝ := 2 * (2 * δ + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  let Cgrow : ℝ := ‖Q 0‖ + Cq * a
  have hCgrow : 0 ≤ Cgrow := by dsimp [Cgrow]; positivity
  let Cprod : ℝ := Cgrow * Cf
  have hCprod : 0 ≤ Cprod := by dsimp [Cprod]; positivity
  have hQgrowth (y : ℝ) : ‖Q y‖ ≤ Cgrow * jp y ^ (2 * δ + 1) := by
    have h := Q_growth_bound δ hδ Q hQ Cq hCq hderiv y
    have hpow : jp y ^ (δ + 1) ≤ jp y ^ (2 * δ + 1) :=
      Real.rpow_le_rpow_of_exponent_le (jp_ge_one' y) (by linarith)
    dsimp [Cgrow, a]
    exact h.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hQfbound (y : ℝ) : ‖Q y * f y‖ ≤ Cprod * jp y ^ D := by
    have hq := hQgrowth y
    have hf' := hfbound y
    have hpow1 : jp y ^ (2 * δ + 1) ≤ jp y ^ D :=
      Real.rpow_le_rpow_of_exponent_le (jp_ge_one' y) (by dsimp [D]; linarith)
    have hpow : jp y ^ ((2 * δ + 1) + δ) ≤ jp y ^ D :=
      Real.rpow_le_rpow_of_exponent_le (jp_ge_one' y) (by dsimp [D]; linarith)
    calc
      ‖Q y * f y‖ = ‖Q y‖ * ‖f y‖ := norm_mul _ _
      _ ≤ (Cgrow * jp y ^ (2 * δ + 1)) * (Cf * jp y ^ δ) :=
        mul_le_mul hq hf' (norm_nonneg _) (mul_nonneg hCgrow
          (Real.rpow_nonneg (jp_pos' y).le _))
      _ = Cprod * jp y ^ ((2 * δ + 1) + δ) := by
        dsimp [Cprod]
        rw [← jp_rpow_mul' y (2 * δ + 1) δ]
        ring
      _ ≤ Cprod * jp y ^ D := mul_le_mul_of_nonneg_left hpow hCprod
  have hQfmeas : AEStronglyMeasurable (fun y : ℝ => Q y * f y) volume :=
    hQ.continuous.aestronglyMeasurable.mul hf
  have hQfInt (x : ℝ) :
      Integrable (fun y : ℝ => lpKernel R (x - y) * (Q y * f y)) :=
    lpKernel_product_integrable R x D Cprod hR hD (fun y => Q y * f y) hQfmeas hQfbound
  have hfD (y : ℝ) : ‖f y‖ ≤ Cf * jp y ^ D := by
    have hpow : jp y ^ δ ≤ jp y ^ D :=
      Real.rpow_le_rpow_of_exponent_le (jp_ge_one' y) (by dsimp [D]; linarith)
    exact (hfbound y).trans (mul_le_mul_of_nonneg_left hpow hCf)
  have hfInt (x : ℝ) :
      Integrable (fun y : ℝ => lpKernel R (x - y) * f y) :=
    lpKernel_product_integrable R x D Cf hR hD f hf hfD
  have hMomentX (x : ℝ) :
      Integrable (fun y : ℝ => ‖lpKernel R (x - y)‖ * |x - y| * jp (x-y)^(2*δ)) := by
    have hM := (hmoment R hR).1
    let G : ℝ → ℝ := fun z => ‖lpKernel R z‖ * |z| * jp z ^ (2 * δ)
    have hG : Integrable G := by simpa [G] using hM
    have hcomp := (volume.measurePreserving_sub_left x).integrable_comp hG.aestronglyMeasurable
    have hcomp' := hcomp.mpr hG
    change Integrable (fun y : ℝ => G (x - y))
    exact hcomp'
  intro x
  let H : ℝ → ℂ := fun y =>
    lpKernel R (x - y) * ((Q y - Q x) * f y)
  have hHmeas : AEStronglyMeasurable H volume := by
    have hK : AEStronglyMeasurable (fun y : ℝ => lpKernel R (x-y)) volume :=
      ((continuous_lpKernel' R).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hQsub : AEStronglyMeasurable (fun y : ℝ => Q y - Q x) volume :=
      hQ.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const
    exact hK.mul (hQsub.mul hf)
  have hHbound (y : ℝ) :
      ‖H y‖ ≤ (Cq * Cf * a ^ 2 * jp x ^ (2 * δ)) *
        (‖lpKernel R (x-y)‖ * |x-y| * jp (x-y) ^ (2*δ)) := by
    let z := y - x
    have hz : y = x + z := by dsimp [z]; ring
    have hinc := deriv_Q_increment_bound δ hδ Q hQ Cq hCq hderiv x y
    have hpf := hfbound y
    have hpeetre := jp_mul_rpow_le' δ hδ x z
    have hpeetre' : jp y ^ δ ≤ a * jp x ^ δ * jp z ^ δ := by
      calc
        jp y ^ δ = jp (x + z) ^ δ := by rw [hz]
        _ ≤ a * jp x ^ δ * jp z ^ δ := by simpa [a] using hpeetre
    have hDnonneg : 0 ≤ Cq * a * |z| * jp x ^ δ * jp z ^ δ := by
      dsimp [a]
      have ha : 0 ≤ (Real.sqrt 2) ^ δ := Real.rpow_nonneg (Real.sqrt_nonneg _) _
      have hx : 0 ≤ jp x ^ δ := Real.rpow_nonneg (jp_pos' x).le _
      have hz' : 0 ≤ jp z ^ δ := Real.rpow_nonneg (jp_pos' z).le _
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCq ha) (abs_nonneg z)) hx) hz'
    have hnormprod : ‖Q y - Q x‖ * ‖f y‖ ≤
        (Cq * a * |z| * jp x ^ δ * jp z ^ δ) * (Cf * (a * jp x ^ δ * jp z ^ δ)) := by
      calc
        ‖Q y - Q x‖ * ‖f y‖ ≤
            (Cq * a * |z| * jp x ^ δ * jp z ^ δ) * ‖f y‖ :=
          mul_le_mul_of_nonneg_right (by simpa [a, z] using hinc) (norm_nonneg _)
        _ ≤ (Cq * a * |z| * jp x ^ δ * jp z ^ δ) *
            (Cf * jp y ^ δ) := by
          exact mul_le_mul_of_nonneg_left (hfbound y) hDnonneg
        _ ≤ (Cq * a * |z| * jp x ^ δ * jp z ^ δ) *
            (Cf * (a * jp x ^ δ * jp z ^ δ)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpeetre' hCf) hDnonneg
    have hjpx : jp x ^ δ * jp x ^ δ = jp x ^ (2 * δ) := by
      rw [jp_rpow_mul']
      congr 1
      ring
    have hjpz : jp z ^ δ * jp z ^ δ = jp z ^ (2 * δ) := by
      rw [jp_rpow_mul']
      congr 1
      ring
    have hzabs : |z| = |x-y| := by dsimp [z]; rw [abs_sub_comm]
    calc
      ‖H y‖ = ‖lpKernel R (x-y)‖ * (‖Q y-Q x‖ * ‖f y‖) := by
        simp [H]
      _ ≤ ‖lpKernel R (x-y)‖ *
          ((Cq * a * |z| * jp x ^ δ * jp z ^ δ) *
            (Cf * (a * jp x ^ δ * jp z ^ δ))) :=
        mul_le_mul_of_nonneg_left hnormprod (norm_nonneg _)
      _ = (Cq * Cf * a ^ 2 * jp x ^ (2 * δ)) *
          (‖lpKernel R (x-y)‖ * |x-y| * jp (x-y) ^ (2*δ)) := by
        have hfactor :
            (Cq * a * |z| * jp x ^ δ * jp z ^ δ) *
              (Cf * (a * jp x ^ δ * jp z ^ δ)) =
            Cq * Cf * a ^ 2 * |z| *
              (jp x ^ δ * jp z ^ δ * jp x ^ δ * jp z ^ δ) := by ring
        have hweights : jp x ^ δ * jp z ^ δ * jp x ^ δ * jp z ^ δ =
            jp x ^ (2*δ) * jp z ^ (2*δ) := by
          calc
            jp x ^ δ * jp z ^ δ * jp x ^ δ * jp z ^ δ =
                (jp x ^ δ * jp x ^ δ) * (jp z ^ δ * jp z ^ δ) := by ring
            _ = jp x ^ (2*δ) * jp z ^ (2*δ) := by rw [hjpx, hjpz]
        have hjpabs : jp (x-y) = jp z := by
          dsimp [z]
          have harg : x - y = -(y - x) := by ring
          rw [harg, jp_neg']
        calc
          ‖lpKernel R (x-y)‖ *
              ((Cq * a * |z| * jp x ^ δ * jp z ^ δ) *
                (Cf * (a * jp x ^ δ * jp z ^ δ))) =
              ‖lpKernel R (x-y)‖ * (Cq * Cf * a ^ 2 * |z| *
                (jp x ^ δ * jp z ^ δ * jp x ^ δ * jp z ^ δ)) := by rw [hfactor]
          _ = (Cq * Cf * a ^ 2 * jp x ^ (2 * δ)) *
              (‖lpKernel R (x-y)‖ * |x-y| * jp (x-y) ^ (2*δ)) := by
            rw [hweights, hzabs, hjpabs]
            ring
  have hHInt : Integrable H := by
    let A : ℝ := Cq * Cf * a ^ 2 * jp x ^ (2 * δ)
    have hA : 0 ≤ A := by
      dsimp [A]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCq hCf)
        (sq_nonneg a)) (Real.rpow_nonneg (jp_pos' x).le _)
    have hMajor : Integrable (fun y : ℝ => A *
        (‖lpKernel R (x-y)‖ * |x-y| * jp (x-y) ^ (2*δ))) :=
      (hMomentX x).const_mul A
    apply hMajor.mono' hHmeas
    filter_upwards with y
    exact hHbound y
  have hIdentity :
      lowPass R (fun y ↦ Q y * f y) x - Q x * lowPass R f x = ∫ y, H y := by
    unfold lowPass H
    calc
      (∫ y, lpKernel R (x-y) * (Q y * f y)) -
          Q x * (∫ y, lpKernel R (x-y) * f y) =
          (∫ y, lpKernel R (x-y) * (Q y * f y)) -
            ∫ y, Q x * (lpKernel R (x-y) * f y) := by
              rw [← integral_const_mul (Q x) (fun y => lpKernel R (x-y) * f y)]
      _ = ∫ y, lpKernel R (x-y) * (Q y * f y) - Q x * (lpKernel R (x-y) * f y) := by
        rw [integral_sub (hQfInt x) ((hfInt x).const_mul (Q x))]
      _ = ∫ y, lpKernel R (x-y) * ((Q y - Q x) * f y) := by
        congr 1
        funext y
        ring
  have hpoint :
      ‖lowPass R (fun y ↦ Q y * f y) x - Q x * lowPass R f x‖ ≤
        (Cq * Cf * a ^ 2 * jp x ^ (2*δ)) *
          (∫ y : ℝ, ‖lpKernel R (x-y)‖ * |x-y| * jp (x-y) ^ (2*δ)) := by
    rw [hIdentity]
    calc
      ‖∫ y, H y‖ ≤ ∫ y, ‖H y‖ := norm_integral_le_integral_norm H
      _ ≤ ∫ y, (Cq * Cf * a ^ 2 * jp x ^ (2*δ)) *
            (‖lpKernel R (x-y)‖ * |x-y| * jp (x-y) ^ (2*δ)) :=
        integral_mono (hHInt.norm) ((hMomentX x).const_mul
          (Cq * Cf * a ^ 2 * jp x ^ (2*δ))) (hHbound)
      _ = (Cq * Cf * a ^ 2 * jp x ^ (2*δ)) *
            (∫ y, ‖lpKernel R (x-y)‖ * |x-y| * jp (x-y) ^ (2*δ)) := by
        rw [integral_const_mul]
  have hmomentx := integral_shift_kernel_moment R x (2 * δ)
  have hMbound := (hmoment R hR).2
  have hIbound :
      ∫ y : ℝ, ‖lpKernel R (x-y)‖ * |x-y| * jp (x-y) ^ (2*δ) ≤ Cm * R⁻¹ := by
    rw [hmomentx]
    exact hMbound
  have hAx : 0 ≤ Cq * Cf * a ^ 2 * jp x ^ (2 * δ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCq hCf) (sq_nonneg a))
      (Real.rpow_nonneg (jp_pos' x).le _)
  simpa [a] using (calc
    ‖lowPass R (fun y ↦ Q y * f y) x - Q x * lowPass R f x‖ ≤
        (Cq * Cf * a ^ 2 * jp x ^ (2*δ)) *
          (∫ y : ℝ, ‖lpKernel R (x-y)‖ * |x-y| * jp (x-y) ^ (2*δ)) := hpoint
    _ ≤ (Cq * Cf * a ^ 2 * jp x ^ (2*δ)) * (Cm * R⁻¹) :=
      mul_le_mul_of_nonneg_left hIbound hAx
    _ = (Cm * a ^ 2) * Cq * Cf * jp x ^ (2*δ) * R⁻¹ := by ring)

end InfiniteVolume

namespace InfiniteVolume

private lemma sigmaL2_jp_rpow_le (δ : ℝ) (hδ : 0 < δ) (R : ℝ) (hR : 1 ≤ R)
    (Cσ : ℝ) (hCσ : 0 < Cσ)
    (hMomentInt : Integrable (fun x : ℝ => jp x ^ (4 * δ) * sigmaWeight R x))
    (hMomentBound : ∫ x : ℝ, jp x ^ (4 * δ) * sigmaWeight R x ≤
      Cσ * R ^ (1 + 4 * δ)) :
    eLpNorm (fun x : ℝ => jp x ^ (2 * δ)) 2
        (volume.withDensity fun x ↦ ENNReal.ofReal (sigmaWeight R x)) ≤
      ENNReal.ofReal (Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ)) := by
  let H : ℝ → ℝ := fun x => jp x ^ (2 * δ)
  let μR : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (sigmaWeight R x)
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hHcont : Continuous H := by
    change Continuous (fun x : ℝ => jp x ^ (2 * δ))
    fun_prop [jp]
  have hHmeas : AEStronglyMeasurable H μR := hHcont.aestronglyMeasurable
  have hMomentNonneg : 0 ≤ᵐ[volume] fun x : ℝ => jp x ^ (4 * δ) * sigmaWeight R x := by
    filter_upwards with x
    exact mul_nonneg (Real.rpow_nonneg (jp_pos' x).le _) (Real.exp_nonneg _)
  have hdensity : AEMeasurable (fun x : ℝ => ENNReal.ofReal (sigmaWeight R x)) volume := by
    have hjpcont : Continuous jp := by
      unfold jp
      fun_prop
    have hσcont : Continuous (sigmaWeight R) := by
      unfold sigmaWeight
      exact Real.continuous_exp.comp (continuous_neg.comp
        (hjpcont.comp (continuous_id.div_const R)))
    exact ENNReal.measurable_ofReal.comp hσcont.measurable |>.aemeasurable
  have hIntegrandEq :
      (fun x : ℝ => ‖H x‖ₑ ^ (2 : ℝ)) =
        fun x => ENNReal.ofReal (jp x ^ (4 * δ)) := by
    funext x
    have hj : 0 ≤ jp x ^ (2 * δ) := Real.rpow_nonneg (jp_pos' x).le _
    have hpow : (jp x ^ (2 * δ)) ^ (2 : ℝ) = jp x ^ (4 * δ) := by
      rw [← Real.rpow_mul (jp_pos' x).le]
      congr 1
      ring
    rw [Real.enorm_eq_ofReal hj,
      ENNReal.ofReal_rpow_of_nonneg hj (by norm_num : (0 : ℝ) ≤ 2), hpow]
  have hIntegrand : AEMeasurable (fun x : ℝ => ‖H x‖ₑ ^ (2 : ℝ)) volume := by
    rw [hIntegrandEq]
    exact ENNReal.measurable_ofReal.comp (by fun_prop [jp]) |>.aemeasurable
  have hlinEq :
      (∫⁻ x : ℝ, ‖H x‖ₑ ^ (2 : ℝ) ∂μR) =
        ENNReal.ofReal (∫ x : ℝ, jp x ^ (4 * δ) * sigmaWeight R x) := by
    change (∫⁻ x : ℝ, ‖H x‖ₑ ^ (2 : ℝ) ∂
        volume.withDensity (fun x ↦ ENNReal.ofReal (sigmaWeight R x))) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀ hdensity hIntegrand]
    calc
      (∫⁻ x : ℝ,
          (ENNReal.ofReal (sigmaWeight R x)) * (‖H x‖ₑ ^ (2 : ℝ)) ∂volume) =
          ∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (4 * δ) * sigmaWeight R x) ∂volume := by
            apply lintegral_congr_ae
            filter_upwards with x
            have hs : 0 ≤ sigmaWeight R x := (Real.exp_pos _).le
            rw [congrFun hIntegrandEq x]
            simp [ENNReal.ofReal_mul, hs, mul_comm]
      _ = ENNReal.ofReal (∫ x : ℝ, jp x ^ (4 * δ) * sigmaWeight R x) :=
        (ofReal_integral_eq_lintegral_ofReal hMomentInt hMomentNonneg).symm
  have hlinBound :
      (∫⁻ x : ℝ, ‖H x‖ₑ ^ (2 : ℝ) ∂μR) ≤
        ENNReal.ofReal (Cσ * R ^ (1 + 4 * δ)) := by
    rw [hlinEq]
    exact ENNReal.ofReal_le_ofReal hMomentBound
  have hpowNorm :
      eLpNorm H 2 μR ^ 2 = ∫⁻ x : ℝ, ‖H x‖ₑ ^ (2 : ℝ) ∂μR := by
    have hp : (2 : NNReal) ≠ 0 := by norm_num
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := H) (p := (2 : NNReal)) hp hHmeas)
  have hBsq :
      (Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ)) ^ 2 = Cσ * R ^ (1 + 4 * δ) := by
    have hpow : (R ^ (1 / 2 + 2 * δ)) ^ 2 = R ^ (1 + 4 * δ) := by
      calc
        (R ^ (1 / 2 + 2 * δ)) ^ 2 =
            R ^ (1 / 2 + 2 * δ) * R ^ (1 / 2 + 2 * δ) := by ring
        _ = R ^ ((1 / 2 + 2 * δ) + (1 / 2 + 2 * δ)) := by
          rw [← Real.rpow_add hRpos]
        _ = R ^ (1 + 4 * δ) := by
          rw [show (1 / 2 + 2 * δ) + (1 / 2 + 2 * δ) = 1 + 4 * δ by ring]
    calc
      (Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ)) ^ 2 =
          Cσ * (R ^ (1 / 2 + 2 * δ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hCσ.le]
      _ = Cσ * R ^ (1 + 4 * δ) := by rw [hpow]
  have hboundSq : eLpNorm H 2 μR ^ 2 ≤
      (ENNReal.ofReal (Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ))) ^ 2 := by
    rw [hpowNorm]
    calc
      _ ≤ ENNReal.ofReal (Cσ * R ^ (1 + 4 * δ)) := hlinBound
      _ = (ENNReal.ofReal (Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ))) ^ 2 := by
        rw [← ENNReal.ofReal_pow (by positivity) 2, hBsq]
  have hboundRpow :
      (eLpNorm H 2 μR) ^ (2 : ℝ) ≤
        (ENNReal.ofReal (Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ))) ^ (2 : ℝ) := by
    calc
      (eLpNorm H 2 μR) ^ (2 : ℝ) = eLpNorm H 2 μR ^ 2 := ENNReal.rpow_natCast _ 2
      _ ≤ (ENNReal.ofReal (Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ))) ^ 2 := hboundSq
      _ = (ENNReal.ofReal (Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ))) ^ (2 : ℝ) :=
        (ENNReal.rpow_natCast _ 2).symm
  have hroot := ENNReal.rpow_le_rpow hboundRpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hleft :
      ((eLpNorm H 2 μR) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = eLpNorm H 2 μR := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hright :
      ((ENNReal.ofReal (Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ))) ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ)) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [hleft, hright] at hroot
  simpa [H, μR] using hroot

end InfiniteVolume

namespace InfiniteVolume

private lemma sigmaL2_pointwise_to_bound (δ : ℝ) (hδ : 0 < δ) (R : ℝ)
    (hR : 1 ≤ R) (Cσ : ℝ) (hCσ : 0 < Cσ)
    (hMomentInt : Integrable (fun x : ℝ => jp x ^ (4 * δ) * sigmaWeight R x))
    (hMomentBound : ∫ x : ℝ, jp x ^ (4 * δ) * sigmaWeight R x ≤
      Cσ * R ^ (1 + 4 * δ)) (A : ℝ) (hA : 0 ≤ A) (F : ℝ → ℂ)
    (hFmeas : AEStronglyMeasurable F volume)
    (hFbound : ∀ x : ℝ, ‖F x‖ ≤ A * jp x ^ (2 * δ)) :
    sigmaL2 R F ≤ ENNReal.ofReal (A * Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ)) := by
  let μR : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (sigmaWeight R x)
  let H : ℝ → ℝ := fun x => jp x ^ (2 * δ)
  let G : ℝ → ℝ := fun x => A * H x
  have hFmeasμ : AEStronglyMeasurable F μR :=
    hFmeas.mono_ac (withDensity_absolutelyContinuous volume _)
  have hmono : eLpNorm F 2 μR ≤ eLpNorm G 2 μR := by
    apply eLpNorm_mono_ae_real hFmeasμ
    filter_upwards with x
    exact hFbound x
  have hG_eq : G = A • H := by
    funext x
    simp [G, H, smul_eq_mul]
  have hscale : eLpNorm G 2 μR = ENNReal.ofReal A * eLpNorm H 2 μR := by
    rw [hG_eq, eLpNorm_const_smul, Real.enorm_eq_ofReal hA]
  have hHbound := sigmaL2_jp_rpow_le δ hδ R hR Cσ hCσ hMomentInt hMomentBound
  change eLpNorm F 2 μR ≤ _
  calc
    eLpNorm F 2 μR ≤ eLpNorm G 2 μR := hmono
    _ = ENNReal.ofReal A * eLpNorm H 2 μR := hscale
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ)) :=
      mul_le_mul_of_nonneg_left hHbound (by positivity)
    _ = ENNReal.ofReal (A * Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ)) := by
      rw [(ENNReal.ofReal_mul hA).symm]
      congr 1
      ring

end InfiniteVolume

namespace InfiniteVolume

private lemma commutator_rpow_scalar (δ : ℝ) (R : ℝ)
    (hR : 10 ≤ R) :
    R⁻¹ * R ^ (1 / 2 + 2 * δ) = R ^ (-(1 / 2 : ℝ) + 2 * δ) := by
  have hRpos : 0 < R := by linarith
  rw [← Real.rpow_neg_one R, ← Real.rpow_add hRpos]
  rw [show (-1 : ℝ) + (1 / 2 + 2 * δ) = -(1 / 2 : ℝ) + 2 * δ by ring]

/-- `prelim:lem-commutator` (lines 389–395) for differentiable `Q` (Deviation 13 in
`docs/ERRATA-AND-DEVIATIONS.md`). -/
theorem sigmaL2_commutator_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ f Q : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      Differentiable ℝ Q →
      sigmaL2 R (fun x ↦ lowPass R (fun y ↦ Q y * f y) x - Q x * lowPass R f x) ≤
        ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 2 * δ)) *
          weightedSup (fun x ↦ jp x ^ (-δ)) (deriv Q) *
          weightedSup (fun x ↦ jp x ^ (-δ)) f := by
  obtain ⟨Cσ, hCσ, hSigmaMoment⟩ := integral_sigmaMoment δ hδ
  obtain ⟨Cm, hCm, hKernelMoment⟩ :=
    lpKernel_weighted_moment (2 * δ) (by positivity)
  let K : ℝ := Cm * ((Real.sqrt 2) ^ δ) ^ 2
  let C : ℝ := K * Real.sqrt Cσ
  have hC : 0 < C := by
    dsimp [C, K]
    exact mul_pos (mul_pos hCm (by positivity)) (Real.sqrt_pos.2 hCσ)
  refine ⟨C, hC, ?_⟩
  intro R hR f Q hf hQ
  have hR1 : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  let WQ : ℝ≥0∞ := weightedSup (fun x : ℝ => jp x ^ (-δ)) (deriv Q)
  let Wf : ℝ≥0∞ := weightedSup (fun x : ℝ => jp x ^ (-δ)) f
  let comm : ℝ → ℂ := fun x =>
    lowPass R (fun y ↦ Q y * f y) x - Q x * lowPass R f x
  change sigmaL2 R comm ≤ ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 2 * δ)) * WQ * Wf
  by_cases hWfZero : Wf = 0
  · have hWfTop : Wf ≠ ∞ := by simp [hWfZero]
    have hfzero (x : ℝ) : f x = 0 := by
      have hbound := weightedSup_pointwise_bound δ f hWfTop x
      have hnorm : ‖f x‖ ≤ 0 := by simpa [Wf, hWfZero] using hbound
      exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
    have hcommZero : comm = 0 := by
      funext x
      simp [comm, lowPass, hfzero]
    rw [hcommZero]
    simp [sigmaL2, Wf, hWfZero]
  · by_cases hWQZero : WQ = 0
    · have hWQTop : WQ ≠ ∞ := by simp [hWQZero]
      have hderivZero (x : ℝ) : ‖deriv Q x‖ ≤ 0 := by
        have hbound := weightedSup_pointwise_bound δ (deriv Q) hWQTop x
        simpa [WQ, hWQZero] using hbound
      have hderivBound (x : ℝ) : ‖deriv Q x‖ ≤ 0 * jp x ^ δ := by
        simpa using hderivZero x
      have hQconst (x : ℝ) : Q x = Q 0 := by
        have hinc := deriv_Q_increment_bound δ hδ Q hQ 0 (by norm_num)
          hderivBound 0 x
        have hnorm : ‖Q x - Q 0‖ = 0 := by
          apply le_antisymm
          · simpa using hinc
          · exact norm_nonneg _
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
      have hcommZero : comm = 0 := by
        funext x
        have hQsame (y : ℝ) : Q y = Q x := by rw [hQconst y, hQconst x]
        have hlow : lowPass R (fun y ↦ Q y * f y) x = Q x * lowPass R f x := by
          unfold lowPass
          calc
            (∫ y, lpKernel R (x - y) * (Q y * f y)) =
                ∫ y, Q x * (lpKernel R (x - y) * f y) := by
              apply integral_congr_ae
              filter_upwards with y
              rw [hQsame y]
              ring
            _ = Q x * ∫ y, lpKernel R (x - y) * f y := by
              rw [integral_const_mul]
        simp [comm, hlow]
      rw [hcommZero]
      simp [sigmaL2, hWQZero]
    · have hWfNeZero : Wf ≠ 0 := hWfZero
      have hWQNeZero : WQ ≠ 0 := hWQZero
      have hcoefPos : 0 < ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 2 * δ)) := by
        apply ENNReal.ofReal_pos.mpr
        exact mul_pos hC (Real.rpow_pos_of_pos hRpos _)
      have hcoefNeZero : ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 2 * δ)) ≠ 0 :=
        hcoefPos.ne'
      by_cases hWQTop : WQ = ∞
      · have htop :
            (ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 2 * δ)) * WQ) * Wf = ∞ := by
          rw [hWQTop, ENNReal.mul_top hcoefNeZero, ENNReal.top_mul hWfNeZero]
        rw [htop]
        exact le_top
      · by_cases hWfTop : Wf = ∞
        · have hprodNeZero :
              ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 2 * δ)) * WQ ≠ 0 :=
            mul_ne_zero hcoefNeZero hWQNeZero
          have htop :
              (ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 2 * δ)) * WQ) * Wf = ∞ := by
            rw [hWfTop, ENNReal.mul_top hprodNeZero]
          rw [htop]
          exact le_top
        · let Cq : ℝ := WQ.toReal
          let Cf : ℝ := Wf.toReal
          have hCq : 0 ≤ Cq := ENNReal.toReal_nonneg
          have hCf : 0 ≤ Cf := ENNReal.toReal_nonneg
          have hderiv (x : ℝ) : ‖deriv Q x‖ ≤ Cq * jp x ^ δ := by
            exact weightedSup_pointwise_bound δ (deriv Q) hWQTop x
          have hfbound (x : ℝ) : ‖f x‖ ≤ Cf * jp x ^ δ := by
            exact weightedSup_pointwise_bound δ f hWfTop x
          have hpoint := sigmaL2_commutator_pointwise_bound δ hδ R hR1 Cm
            hKernelMoment f Q hf hQ Cq Cf hCq hCf hderiv hfbound
          let A : ℝ := K * Cq * Cf * R⁻¹
          have hA : 0 ≤ A := by
            dsimp [A]
            have ha : 0 ≤ (Real.sqrt 2) ^ δ :=
              Real.rpow_nonneg (Real.sqrt_nonneg _) _
            have hK : 0 ≤ K := by dsimp [K]; positivity
            exact mul_nonneg (mul_nonneg (mul_nonneg hK hCq) hCf)
              (inv_nonneg.mpr hRpos.le)
          have hpointA (x : ℝ) : ‖comm x‖ ≤ A * jp x ^ (2 * δ) := by
            calc
              ‖comm x‖ ≤ K * Cq * Cf * jp x ^ (2 * δ) * R⁻¹ := by
                simpa [comm, K] using hpoint x
              _ = A * jp x ^ (2 * δ) := by dsimp [A]; ring
          have hQfmeas : AEStronglyMeasurable (fun y : ℝ => Q y * f y) volume :=
            hQ.continuous.aestronglyMeasurable.mul hf
          have hcommMeas : AEStronglyMeasurable comm volume := by
            have hfirst := lowPass_aestronglyMeasurable R (fun y => Q y * f y) hQfmeas
            have hsecond := hQ.continuous.aestronglyMeasurable.mul
              (lowPass_aestronglyMeasurable R f hf)
            exact hfirst.sub hsecond
          have hL2 := sigmaL2_pointwise_to_bound δ hδ R hR1 Cσ hCσ
            (hSigmaMoment R hR1).1 (hSigmaMoment R hR1).2 A hA comm hcommMeas hpointA
          have hscalar := commutator_rpow_scalar δ R hR
          have hreal : A * Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ) =
              C * Cq * Cf * R ^ (-(1 / 2 : ℝ) + 2 * δ) := by
            calc
              A * Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ) =
                  K * Cq * Cf * (R⁻¹ * R ^ (1 / 2 + 2 * δ)) * Real.sqrt Cσ := by
                    dsimp [A]
                    ring
              _ = K * Cq * Cf * R ^ (-(1 / 2 : ℝ) + 2 * δ) * Real.sqrt Cσ := by
                    rw [hscalar]
              _ = C * Cq * Cf * R ^ (-(1 / 2 : ℝ) + 2 * δ) := by
                    dsimp [C]
                    ring
          have hqReal : ENNReal.ofReal Cq = WQ := by
            dsimp [Cq]
            exact ENNReal.ofReal_toReal hWQTop
          have hfReal : ENNReal.ofReal Cf = Wf := by
            dsimp [Cf]
            exact ENNReal.ofReal_toReal hWfTop
          have htarget : ENNReal.ofReal (A * Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ)) =
              (ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 2 * δ)) * WQ) * Wf := by
            rw [hreal]
            calc
              ENNReal.ofReal (C * Cq * Cf * R ^ (-(1 / 2 : ℝ) + 2 * δ)) =
                  ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 2 * δ) * Cq * Cf) := by
                    congr 1
                    ring
              _ = ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 2 * δ)) *
                    ENNReal.ofReal Cq * ENNReal.ofReal Cf := by
                      rw [ENNReal.ofReal_mul (by positivity :
                        0 ≤ C * R ^ (-(1 / 2 : ℝ) + 2 * δ) * Cq)]
                      rw [ENNReal.ofReal_mul (by positivity :
                        0 ≤ C * R ^ (-(1 / 2 : ℝ) + 2 * δ))]
              _ = (ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 2 * δ)) * WQ) * Wf := by
                    rw [hqReal, hfReal]
          calc
            sigmaL2 R comm ≤ ENNReal.ofReal (A * Real.sqrt Cσ * R ^ (1 / 2 + 2 * δ)) := hL2
            _ = (ENNReal.ofReal (C * R ^ (-(1 / 2 : ℝ) + 2 * δ)) * WQ) * Wf := htarget

end InfiniteVolume
