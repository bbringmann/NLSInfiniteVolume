module

public import InfiniteVolume.Periodic.WeakFormulation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# From the periodic coefficient equation to the weak NLS equation

Fourier testing transfers the coefficient ODE to the space-time distributional formulation
(Proposition 10.3 of `docs/notes/periodic-flow-strichartz.md`).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace InfiniteVolume.Periodic

private theorem hasDerivAt_mode_aux (L : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (mode L k) (Complex.I * ((k : ℝ) / L : ℂ) * mode L k x) x := by
  have harg := (((hasDerivAt_id x).const_mul ((k : ℝ) / L)).ofReal_comp).mul_const Complex.I
  have h := harg.cexp.const_mul
    (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  convert h using 1 <;> simp only [mode, ContinuousMap.coe_mk, id_eq, mul_one,
    Complex.ofReal_div, Complex.ofReal_intCast]
  ring

private theorem coeff_derivative_aux (L : ℝ) (hL : 0 < L) (k : ℤ)
    (f f' : ℝ → ℂ) (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x, HasDerivAt f (f' x) x)
    (hp : Function.Periodic f (2 * Real.pi * L)) :
    coeff L k f' = Complex.I * ((k : ℝ) / L : ℂ) * coeff L k f := by
  have hm : ∀ x, HasDerivAt (fun y ↦ starRingEnd ℂ (mode L k y))
      (-Complex.I * ((k : ℝ) / L : ℂ) * starRingEnd ℂ (mode L k x)) x := by
    intro x
    have h := (hasDerivAt_mode_aux L k x).star
    simp only [star_mul, Complex.star_def, map_div₀,
      Complex.conj_I, Complex.conj_ofReal] at h
    convert h using 1
    ring
  have hc : Continuous (fun x ↦ starRingEnd ℂ (mode L k x)) :=
    Complex.continuous_conj.comp (mode L k).continuous
  have hcp : Function.Periodic (fun x ↦ starRingEnd ℂ (mode L k x))
      (2 * Real.pi * L) := fun x ↦ congrArg (starRingEnd ℂ) (periodic_mode L hL k x)
  have hi := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := 2 * Real.pi * L)
    (fun x _ ↦ hd x) (fun x _ ↦ hm x) (hf'.intervalIntegrable _ _)
    ((continuous_const.mul hc).intervalIntegrable _ _)
  have hb : f (2 * Real.pi * L) * starRingEnd ℂ (mode L k (2 * Real.pi * L)) -
      f 0 * starRingEnd ℂ (mode L k 0) = 0 := by
    rw [show f (2 * Real.pi * L) = f 0 by simpa only [zero_add] using hp 0,
      show starRingEnd ℂ (mode L k (2 * Real.pi * L)) =
        starRingEnd ℂ (mode L k 0) by simpa only [zero_add] using hcp 0, sub_self]
  have hfi : IntervalIntegrable (fun x ↦ f' x * starRingEnd ℂ (mode L k x))
      volume 0 (2 * Real.pi * L) := (hf'.mul hc).intervalIntegrable _ _
  have hgi : IntervalIntegrable
      (fun x ↦ f x * (-Complex.I * ((k : ℝ) / L : ℂ) * starRingEnd ℂ (mode L k x)))
      volume 0 (2 * Real.pi * L) :=
    (hf.mul (continuous_const.mul hc)).intervalIntegrable _ _
  rw [hb, intervalIntegral.integral_add hfi hgi] at hi
  have he : (∫ x in (0 : ℝ)..2 * Real.pi * L,
      f x * (-Complex.I * ((k : ℝ) / L : ℂ) * starRingEnd ℂ (mode L k x))) =
      -(Complex.I * ((k : ℝ) / L : ℂ) * coeff L k f) := by
    simp only [coeff, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1
    ext x
    ring
  rw [he] at hi
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg, coeff] using hi)

private theorem hasDerivAt_coeff_integral_aux (L : ℝ) (k : ℤ)
    (F G : ℝ × ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ t x, HasDerivAt (fun s ↦ F (s, x)) (G (t, x)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ coeff L k fun x ↦ F (s, x))
      (coeff L k fun x ↦ G (t, x)) t := by
  let H : ℝ × ℝ → ℂ := fun z ↦ G z * starRingEnd ℂ (mode L k z.2)
  have hH : Continuous H := hG.mul
    (Complex.continuous_conj.comp ((mode L k).continuous.comp continuous_snd))
  have hK := (isCompact_Icc : IsCompact (Set.Icc (t - 1) (t + 1))).prod
    (isCompact_uIcc : IsCompact (Set.uIcc 0 (2 * Real.pi * L)))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  have hc : ∀ s, Continuous (fun x ↦ F (s, x) * starRingEnd ℂ (mode L k x)) :=
    fun s ↦ (hF.comp (continuous_const.prodMk continuous_id)).mul
      (Complex.continuous_conj.comp (mode L k).continuous)
  have hi := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun s x ↦ F (s, x) * starRingEnd ℂ (mode L k x))
    (F' := fun s x ↦ H (s, x)) (bound := fun _ ↦ B)
    (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))
    (Filter.Eventually.of_forall fun s ↦ (hc s).aestronglyMeasurable.restrict)
    ((hc t).intervalIntegrable _ _)
    ((hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.restrict)
    (Filter.Eventually.of_forall fun x hx s hs ↦
      hB (s, x) ⟨hs, Set.uIoc_subset_uIcc hx⟩)
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall fun x _ s _ ↦ (hd s x).mul_const _)
  exact hi.2

private theorem continuous_coeff_spacetime_aux (L : ℝ) (hL : 0 < L) (k : ℤ)
    (F : ℝ × ℝ → ℂ) (hF : Continuous F) :
    Continuous (fun t ↦ coeff L k fun x ↦ F (t, x)) := by
  have hP : 0 ≤ 2 * Real.pi * L := by positivity
  simp only [coeff, intervalIntegral.integral_of_le hP,
    ← integral_Icc_eq_integral_Ioc]
  apply continuous_parametric_integral_of_continuous (μ := volume) _ isCompact_Icc
  exact hF.mul (Complex.continuous_conj.comp ((mode L k).continuous.comp continuous_snd))

private theorem coeff_conj_aux (L : ℝ) (k : ℤ) (f : ℝ → ℂ) :
    starRingEnd ℂ (coeff L k fun x ↦ starRingEnd ℂ (f x)) = coeff L (-k) f := by
  simp only [coeff, ← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [map_mul, RingHomCompTriple.comp_apply]
  congr 1
  simp only [mode, ContinuousMap.coe_mk, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.ofReal_neg, Int.cast_neg, neg_div, neg_mul]
  congr 1
  simp only [RingHom.id_apply, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, neg_neg]

private theorem hasSum_coeff_bilinear_aux (L : ℝ) (hL : 0 < L) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g)
    (hfper : Function.Periodic f (2 * Real.pi * L))
    (hgper : Function.Periodic g (2 * Real.pi * L)) :
    HasSum (fun k ↦ coeff L k f * coeff L (-k) g)
      (∫ x in (0 : ℝ)..2 * Real.pi * L, f x * g x) := by
  have h := hasSum_coeff_mul_conj L hL f (fun x ↦ starRingEnd ℂ (g x)) hf
    (Complex.continuous_conj.comp hg) hfper
    (fun x ↦ congrArg (starRingEnd ℂ) (hgper x))
  simpa only [coeff_conj_aux, starRingEnd_self_apply] using h

private theorem coeff_second_derivative_aux (L : ℝ) (hL : 0 < L) (k : ℤ)
    (f f' f'' : ℝ → ℂ) (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hd : ∀ x, HasDerivAt f (f' x) x) (hd' : ∀ x, HasDerivAt f' (f'' x) x)
    (hp : Function.Periodic f (2 * Real.pi * L))
    (hp' : Function.Periodic f' (2 * Real.pi * L)) :
    coeff L (-k) f'' = -(((((k : ℝ) / L) ^ 2 : ℝ) : ℂ)) * coeff L (-k) f := by
  rw [coeff_derivative_aux L hL (-k) f' f'' hf' hf'' hd' hp',
    coeff_derivative_aux L hL (-k) f f' hf hf' hd hp]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem hasSum_integral_pairing_aux (L : ℝ) (hL : 0 < L) (a b : ℝ)
    (F G : ℝ × ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (hFp : ∀ t, Function.Periodic (fun x ↦ F (t, x)) (2 * Real.pi * L))
    (hGp : ∀ t, Function.Periodic (fun x ↦ G (t, x)) (2 * Real.pi * L)) :
    HasSum (fun k ↦ ∫ t in a..b,
      coeff L k (fun x ↦ F (t, x)) * coeff L (-k) (fun x ↦ G (t, x)))
      (∫ t in a..b, ∫ x in (0 : ℝ)..2 * Real.pi * L, F (t, x) * G (t, x)) := by
  let A := fun k t ↦ coeff L k fun x ↦ F (t, x)
  let B := fun k t ↦ coeff L (-k) fun x ↦ G (t, x)
  let E := fun t ↦ ((∫ x in (0 : ℝ)..2 * Real.pi * L, ‖F (t, x)‖ ^ 2) +
    (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖G (t, x)‖ ^ 2)) / 2
  have hsA : ∀ t, HasSum (fun k ↦ ‖A k t‖ ^ 2)
      (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖F (t, x)‖ ^ 2) := fun t ↦
    hasSum_norm_coeff_sq L hL _ (hF.comp (continuous_const.prodMk continuous_id)) (hFp t)
  have hsB : ∀ t, HasSum (fun k ↦ ‖B k t‖ ^ 2)
      (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖G (t, x)‖ ^ 2) := by
    intro t
    exact (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_norm_coeff_sq L hL _
      (hG.comp (continuous_const.prodMk continuous_id)) (hGp t))
  have hs : ∀ t, HasSum (fun k ↦ (‖A k t‖ ^ 2 + ‖B k t‖ ^ 2) / 2) (E t) :=
    fun t ↦ ((hsA t).add (hsB t)).div_const 2
  have hEc : Continuous E := by
    have hP : 0 ≤ 2 * Real.pi * L := by positivity
    dsimp [E]
    simp only [intervalIntegral.integral_of_le hP, ← integral_Icc_eq_integral_Ioc]
    exact ((continuous_parametric_integral_of_continuous (μ := volume) (hF.norm.pow 2)
      isCompact_Icc).add (continuous_parametric_integral_of_continuous (μ := volume)
      (hG.norm.pow 2) isCompact_Icc)).div_const 2
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (bound := fun k t ↦ (‖A k t‖ ^ 2 + ‖B k t‖ ^ 2) / 2)
  · intro k
    exact ((continuous_coeff_spacetime_aux L hL k F hF).mul
      (continuous_coeff_spacetime_aux L hL (-k) G hG)).aestronglyMeasurable.restrict
  · intro k
    apply Filter.Eventually.of_forall
    intro t _
    rw [norm_mul]
    dsimp [A, B]
    nlinarith only [sq_nonneg (‖coeff L k (fun x ↦ F (t, x))‖ -
      ‖coeff L (-k) (fun x ↦ G (t, x))‖)]
  · exact Filter.Eventually.of_forall fun t _ ↦ (hs t).summable
  · simpa only [funext fun t ↦ (hs t).tsum_eq] using hEc.intervalIntegrable a b
  · exact Filter.Eventually.of_forall fun t _ ↦ hasSum_coeff_bilinear_aux L hL _ _
      (hF.comp (continuous_const.prodMk continuous_id))
      (hG.comp (continuous_const.prodMk continuous_id)) (hFp t) (hGp t)

private theorem weak_rectangle_aux (L : ℝ) (hL : 0 < L) (a b : ℝ)
    (V N F Ft Fx Fxx : ℝ × ℝ → ℂ)
    (hV : Continuous V) (hN : Continuous N) (hF : Continuous F) (hFt : Continuous Ft)
    (hFx : Continuous Fx) (hFxx : Continuous Fxx)
    (hVp : ∀ t, Function.Periodic (fun x ↦ V (t, x)) (2 * Real.pi * L))
    (hNp : ∀ t, Function.Periodic (fun x ↦ N (t, x)) (2 * Real.pi * L))
    (hFp : ∀ t, Function.Periodic (fun x ↦ F (t, x)) (2 * Real.pi * L))
    (hFtp : ∀ t, Function.Periodic (fun x ↦ Ft (t, x)) (2 * Real.pi * L))
    (hFxp : ∀ t, Function.Periodic (fun x ↦ Fx (t, x)) (2 * Real.pi * L))
    (hFxxp : ∀ t, Function.Periodic (fun x ↦ Fxx (t, x)) (2 * Real.pi * L))
    (hdt : ∀ t x, HasDerivAt (fun s ↦ F (s, x)) (Ft (t, x)) t)
    (hdx : ∀ t x, HasDerivAt (fun y ↦ F (t, y)) (Fx (t, x)) x)
    (hdxx : ∀ t x, HasDerivAt (fun y ↦ Fx (t, y)) (Fxx (t, x)) x)
    (ha : ∀ x, F (a, x) = 0) (hb : ∀ x, F (b, x) = 0)
    (hode : ∀ (k : ℤ) (t : ℝ), HasDerivAt (fun s ↦ coeff L k fun x ↦ V (s, x))
      (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * coeff L k (fun x ↦ V (t, x))) -
        Complex.I * coeff L k (fun x ↦ N (t, x))) t) :
    (∫ t in a..b, ∫ x in (0 : ℝ)..2 * Real.pi * L,
      V (t, x) * (-Complex.I * Ft (t, x) + Fxx (t, x))) =
      ∫ t in a..b, ∫ x in (0 : ℝ)..2 * Real.pi * L, N (t, x) * F (t, x) := by
  let R := fun z ↦ -Complex.I * Ft z + Fxx z
  have hR : Continuous R := (continuous_const.mul hFt).add hFxx
  have hRp : ∀ t, Function.Periodic (fun x ↦ R (t, x)) (2 * Real.pi * L) := by
    intro t x
    dsimp [R]
    exact congrArg₂ (fun y z ↦ -Complex.I * y + z) (hFtp t x) (hFxxp t x)
  have hleft := hasSum_integral_pairing_aux L hL a b V R hV hR hVp hRp
  have hright := hasSum_integral_pairing_aux L hL a b N F hN hF hNp hFp
  apply hleft.unique
  apply hright.congr_fun
  intro k
  let A := fun t ↦ coeff L k fun x ↦ V (t, x)
  let C := fun t ↦ coeff L k fun x ↦ N (t, x)
  let B := fun t ↦ coeff L (-k) fun x ↦ F (t, x)
  let D := fun t ↦ coeff L (-k) fun x ↦ Ft (t, x)
  let q : ℂ := ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ)
  have hcA : Continuous A := continuous_coeff_spacetime_aux L hL k V hV
  have hcC : Continuous C := continuous_coeff_spacetime_aux L hL k N hN
  have hcB : Continuous B := continuous_coeff_spacetime_aux L hL (-k) F hF
  have hcD : Continuous D := continuous_coeff_spacetime_aux L hL (-k) Ft hFt
  have hdB : ∀ t, HasDerivAt B (D t) t :=
    hasDerivAt_coeff_integral_aux L (-k) F Ft hF hFt hdt
  have hBa : B a = 0 := by simp only [B, ha, coeff, zero_mul, intervalIntegral.integral_zero]
  have hBb : B b = 0 := by simp only [B, hb, coeff, zero_mul, intervalIntegral.integral_zero]
  have hcA' : Continuous (fun t ↦ -(Complex.I * q * A t) - Complex.I * C t) :=
    ((continuous_const.mul hcA).neg).sub (continuous_const.mul hcC)
  have hi := intervalIntegral.integral_deriv_mul_eq_sub (a := a) (b := b)
    (fun t _ ↦ hode k t) (fun t _ ↦ hdB t)
    (hcA'.intervalIntegrable a b) (hcD.intervalIntegrable a b)
  change (∫ t in a..b, (-(Complex.I * q * A t) - Complex.I * C t) * B t + A t * D t) =
    A b * B b - A a * B a at hi
  rw [hBa, hBb, mul_zero, mul_zero, sub_self] at hi
  have hcoeffR : ∀ t, coeff L (-k) (fun x ↦ R (t, x)) = -Complex.I * D t - q * B t := by
    intro t
    change coeff L (-k) ((fun x ↦ -Complex.I * Ft (t, x)) +
      (fun x ↦ Fxx (t, x))) = _
    rw [coeff_add L (-k) (fun x ↦ -Complex.I * Ft (t, x)) (fun x ↦ Fxx (t, x))
      (continuous_const.mul (hFt.comp (continuous_const.prodMk continuous_id)))
      (hFxx.comp (continuous_const.prodMk continuous_id))]
    rw [show (fun x ↦ -Complex.I * Ft (t, x)) = -Complex.I • (fun x ↦ Ft (t, x)) by rfl,
      coeff_const_smul]
    rw [coeff_second_derivative_aux L hL k
      (fun x ↦ F (t, x)) (fun x ↦ Fx (t, x)) (fun x ↦ Fxx (t, x))
      (hF.comp (continuous_const.prodMk continuous_id))
      (hFx.comp (continuous_const.prodMk continuous_id))
      (hFxx.comp (continuous_const.prodMk continuous_id)) (hdx t) (hdxx t) (hFp t) (hFxp t)]
    change -Complex.I * D t + -q * B t = _
    ring
  have he : (∫ t in a..b, A t * (-Complex.I * D t - q * B t) - C t * B t) = 0 := by
    calc
      _ = -Complex.I * (∫ t in a..b,
          (-(Complex.I * q * A t) - Complex.I * C t) * B t + A t * D t) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        ring_nf
        rw [Complex.I_sq]
        ring
      _ = 0 := by rw [hi, mul_zero]
  have hAi : IntervalIntegrable (fun t ↦ A t * (-Complex.I * D t - q * B t))
      volume a b :=
    (hcA.mul ((continuous_const.mul hcD).sub (continuous_const.mul hcB))).intervalIntegrable a b
  rw [intervalIntegral.integral_sub (f := fun t ↦ A t * (-Complex.I * D t - q * B t))
    (g := fun t ↦ C t * B t) hAi ((hcC.mul hcB).intervalIntegrable a b)] at he
  simp_rw [hcoeffR]
  exact sub_eq_zero.mp he

private theorem summable_translates_aux (L : ℝ) (hL : 0 < L) (f : ℝ × ℝ → ℂ)
    (hf : HasCompactSupport f) (t x : ℝ) :
    Summable (fun m : ℤ ↦ f (t, x + 2 * Real.pi * L * m)) := by
  have hP : 0 < 2 * Real.pi * L := by positivity
  obtain ⟨B, hB⟩ := hf.exists_bound_of_continuousOn continuous_snd.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt ((B + |x|) / (2 * Real.pi * L))
  have hnp : B + |x| < (n : ℝ) * (2 * Real.pi * L) := (div_lt_iff₀ hP).mp hn
  have hs : (Function.support (fun m : ℤ ↦ f (t, x + 2 * Real.pi * L * m))).Finite := by
    apply (Set.finite_Icc (-(n : ℤ)) (n : ℤ)).subset
    intro m hm
    have hb := hB (t, x + 2 * Real.pi * L * m) (subset_tsupport f hm)
    change |x + 2 * Real.pi * L * (m : ℝ)| ≤ B at hb
    have hbm := abs_le.mp hb
    have hmlo : -(n : ℝ) ≤ (m : ℝ) := by
      nlinarith only [hbm.1, hnp, le_abs_self x, hP]
    have hmhi : (m : ℝ) ≤ (n : ℝ) := by
      nlinarith only [hbm.2, hnp, neg_abs_le x, hP]
    exact ⟨by exact_mod_cast hmlo, by exact_mod_cast hmhi⟩
  exact summable_of_hasFiniteSupport hs

private theorem periodize_linear_aux (L : ℝ) (hL : 0 < L) (f g : ℝ × ℝ → ℂ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (c : ℂ) (z : ℝ × ℝ) :
    periodize L (fun w ↦ c * f w + g w) z = c * periodize L f z + periodize L g z := by
  dsimp [periodize]
  rw [((summable_translates_aux L hL f hf z.1 z.2).mul_left c).tsum_add
    (summable_translates_aux L hL g hg z.1 z.2), tsum_mul_left]

private theorem periodize_zero_slice_aux (L : ℝ) (f : ℝ × ℝ → ℂ) (t : ℝ)
    (hf : ∀ x, f (t, x) = 0) (x : ℝ) : periodize L f (t, x) = 0 := by
  simp only [periodize, hf, tsum_zero]

private theorem contDiff_partial_aux (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (e : ℝ × ℝ) : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ f z e) :=
  (hf.contDiff_fderiv_apply (m := ∞)
    (by simp only [ENat.coe_top_add_one, Std.le_refl])).comp (contDiff_id.prodMk contDiff_const)

private theorem hasDerivAt_time_aux (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    HasDerivAt (fun s ↦ f (s, x)) (fderiv ℝ f (t, x) (1, 0)) t := by
  exact (hf.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private theorem hasDerivAt_space_aux (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    HasDerivAt (fun y ↦ f (t, y)) (fderiv ℝ f (t, x) (0, 1)) x := by
  exact (hf.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

private theorem exists_time_bound_aux (f : ℝ × ℝ → ℂ) (hf : HasCompactSupport f) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ |t| → ∀ x, f (t, x) = 0 := by
  obtain ⟨B, hB⟩ := hf.exists_bound_of_continuousOn continuous_fst.continuousOn
  refine ⟨|B| + 1, by positivity, fun t ht x ↦ ?_⟩
  apply Function.notMem_support.mp
  intro h
  have hb := hB (t, x) (subset_tsupport f h)
  change |t| ≤ B at hb
  linarith only [ht, hb, le_abs_self B]

private theorem integral_time_cutoff_aux (H : ℝ → ℂ) (T : ℝ)
    (hH : ∀ t, T ≤ |t| → H t = 0) :
    (∫ t, H t) = ∫ t in -T..T, H t := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro t ht
  have habs : |t| < T := lt_of_not_ge fun h ↦ ht (hH t h)
  exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩

private theorem weak_global_aux (L : ℝ) (hL : 0 < L) (V N : C(ℝ × ℝ, ℂ))
    (hVp : ∀ t x, V (t, x + 2 * Real.pi * L) = V (t, x))
    (hNp : ∀ t x, N (t, x + 2 * Real.pi * L) = N (t, x))
    (hode : ∀ (k : ℤ) (t : ℝ), HasDerivAt (fun s ↦ coeff L k fun x ↦ V (s, x))
      (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * coeff L k (fun x ↦ V (t, x))) -
        Complex.I * coeff L k (fun x ↦ N (t, x))) t)
    (ψ : ℝ × ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (∫ z, V z * (-Complex.I * fderiv ℝ ψ z (1, 0) +
      fderiv ℝ (fun w ↦ fderiv ℝ ψ w (0, 1)) z (0, 1))) = ∫ z, N z * ψ z := by
  let ψt := fun z ↦ fderiv ℝ ψ z (1, 0)
  let ψx := fun z ↦ fderiv ℝ ψ z (0, 1)
  let ψxx := fun z ↦ fderiv ℝ ψx z (0, 1)
  have hψt : ContDiff ℝ ∞ ψt := contDiff_partial_aux ψ hψ (1, 0)
  have hψx : ContDiff ℝ ∞ ψx := contDiff_partial_aux ψ hψ (0, 1)
  have hψxx : ContDiff ℝ ∞ ψxx := contDiff_partial_aux ψx hψx (0, 1)
  have hψtc : HasCompactSupport ψt := hψc.fderiv_apply ℝ (1, 0)
  have hψxc : HasCompactSupport ψx := hψc.fderiv_apply ℝ (0, 1)
  have hψxxc : HasCompactSupport ψxx := hψxc.fderiv_apply ℝ (0, 1)
  let F := periodize L ψ
  let Ft := periodize L ψt
  let Fx := periodize L ψx
  let Fxx := periodize L ψxx
  have hF := contDiff_periodize L hL ψ hψ hψc
  have hFt := contDiff_periodize L hL ψt hψt hψtc
  have hFx := contDiff_periodize L hL ψx hψx hψxc
  have hFxx := contDiff_periodize L hL ψxx hψxx hψxxc
  have hdt : ∀ t x, HasDerivAt (fun s ↦ F (s, x)) (Ft (t, x)) t := by
    intro t x
    have h := hasDerivAt_time_aux F hF.1 t x
    rw [hF.2 (t, x) (1, 0)] at h
    exact h
  have hdx : ∀ t x, HasDerivAt (fun y ↦ F (t, y)) (Fx (t, x)) x := by
    intro t x
    have h := hasDerivAt_space_aux F hF.1 t x
    rw [hF.2 (t, x) (0, 1)] at h
    exact h
  have hdxx : ∀ t x, HasDerivAt (fun y ↦ Fx (t, y)) (Fxx (t, x)) x := by
    intro t x
    have h := hasDerivAt_space_aux Fx hFx.1 t x
    rw [hFx.2 (t, x) (0, 1)] at h
    exact h
  obtain ⟨T₀, hT₀, hvan₀⟩ := exists_time_bound_aux ψ hψc
  obtain ⟨T₁, hT₁, hvan₁⟩ := exists_time_bound_aux ψt hψtc
  obtain ⟨T₂, hT₂, hvan₂⟩ := exists_time_bound_aux ψxx hψxxc
  let T := max T₀ (max T₁ T₂)
  have hT : 0 < T := hT₀.trans_le (le_max_left _ _)
  have hvan : ∀ t, T ≤ |t| → ∀ x,
      F (t, x) = 0 ∧ Ft (t, x) = 0 ∧ Fxx (t, x) = 0 := by
    intro t ht x
    exact ⟨periodize_zero_slice_aux L ψ t (hvan₀ t ((le_max_left _ _).trans ht)) x,
      periodize_zero_slice_aux L ψt t
        (hvan₁ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))) x,
      periodize_zero_slice_aux L ψxx t
        (hvan₂ t ((le_max_right _ _).trans ((le_max_right _ _).trans ht))) x⟩
  have hFm : ∀ x, F (-T, x) = 0 := fun x ↦ (hvan (-T) (by rw [abs_neg, abs_of_pos hT]) x).1
  have hFp : ∀ x, F (T, x) = 0 := fun x ↦ (hvan T (by rw [abs_of_pos hT]) x).1
  have hweak := weak_rectangle_aux L hL (-T) T V N F Ft Fx Fxx
    V.continuous N.continuous hF.1.continuous hFt.1.continuous hFx.1.continuous hFxx.1.continuous
    hVp hNp (periodize_add_period L ψ) (periodize_add_period L ψt)
    (periodize_add_period L ψx) (periodize_add_period L ψxx) hdt hdx hdxx hFm hFp hode
  let R := fun z ↦ -Complex.I * ψt z + ψxx z
  have hRc : HasCompactSupport R := (hψtc.mul_left (f := fun _ ↦ -Complex.I)).add hψxxc
  have hR : Continuous R := (continuous_const.mul hψt.continuous).add hψxx.continuous
  have hpR : ∀ z, periodize L R z = -Complex.I * Ft z + Fxx z :=
    periodize_linear_aux L hL ψt ψxx hψtc hψxxc (-Complex.I)
  rw [integral_mul_eq_integral_periodize L hL V hVp R hR hRc,
    integral_mul_eq_integral_periodize L hL N hNp ψ hψ.continuous hψc]
  simp_rw [hpR]
  rw [integral_time_cutoff_aux (T := T) (hH := fun t ht ↦ ?_),
    integral_time_cutoff_aux (T := T) (hH := fun t ht ↦ ?_)]
  · exact hweak
  · calc
      _ = ∫ x in (0 : ℝ)..2 * Real.pi * L, (0 : ℂ) :=
        intervalIntegral.integral_congr fun x _ ↦ by
          change N (t, x) * F (t, x) = 0
          rw [(hvan t ht x).1, mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  · calc
      _ = ∫ x in (0 : ℝ)..2 * Real.pi * L, (0 : ℂ) :=
        intervalIntegral.integral_congr fun x _ ↦ by
          rw [(hvan t ht x).2.1, (hvan t ht x).2.2, mul_zero, zero_add, mul_zero]
      _ = 0 := intervalIntegral.integral_zero

/-- Proposition 10.3, core (the weak identity from the coefficients): a continuous periodic
function whose coefficients solve the coefficient ODE is a periodic distributional solution. -/
theorem isPeriodicNLSSolution_of_hasDerivAt_coeff {p L : ℝ} (hp : 3 ≤ p) (hL : 0 < L)
    (φ : C(ℝ, ℂ)) (v : C(ℝ × ℝ, ℂ)) (hper : ∀ t x, v (t, x + 2 * Real.pi * L) = v (t, x))
    (hinit : ∀ x, v (0, x) = φ x)
    (hode : ∀ (k : ℤ) (t : ℝ), HasDerivAt (fun s ↦ coeff L k fun x ↦ v (s, x))
      (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * coeff L k (fun x ↦ v (t, x))) -
        Complex.I * coeff L k (fun x ↦ nlsNonlin p (v (t, x)))) t) :
    IsPeriodicNLSSolution p L φ v := by
  let N : C(ℝ × ℝ, ℂ) := ⟨fun z ↦ nlsNonlin p (v z),
    (continuous_nlsNonlin p (by linarith only [hp])).comp v.continuous⟩
  refine ⟨hper, hinit, fun ψ hψ hψc ↦ ?_⟩
  have hNp : ∀ t x, N (t, x + 2 * Real.pi * L) = N (t, x) := by
    intro t x
    change nlsNonlin p (v (t, x + 2 * Real.pi * L)) = nlsNonlin p (v (t, x))
    rw [hper]
  exact weak_global_aux L hL v N hper hNp hode ψ hψ hψc

end InfiniteVolume.Periodic

end
