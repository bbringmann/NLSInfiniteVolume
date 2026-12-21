module

public import InfiniteVolume.LittlewoodPaley.Derivatives
public import InfiniteVolume.NLS.Nonlinearity
public import InfiniteVolume.Frozen.Defs.IsPeriodicNLSSolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak time regularity of distributional NLS solutions

Slab bounds, the one-dimensional weak derivative identity, and frequency-truncated evolution.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal SchwartzMap ContDiff

namespace InfiniteVolume

/-- Continuous `x`-periodic functions are bounded on time slabs. -/
theorem exists_bound_of_periodic (u : C(ℝ × ℝ, ℂ)) (P : ℝ) (hP : 0 < P)
    (hu : ∀ t x, u (t, x + P) = u (t, x)) (T : ℝ) :
    ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ, ‖u (t, x)‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    u.continuous.continuousOn
  refine ⟨B, fun t ht x ↦ ?_⟩
  have hper : Function.Periodic (fun y ↦ u (t, y)) P := hu t
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hP x
  rw [hxy]
  exact hB (t, y) ⟨ht, hy.1, hy.2.le⟩

private theorem primitive_hasDerivAt (f : ℝ → ℂ) (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun t ↦ ∫ y in a..t, f y) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem exists_compact_primitive (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hzero : ∫ x, f x = 0) :
    ∃ F : ℝ → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ deriv F = f := by
  obtain ⟨R, hR⟩ := hfc.exists_bound_of_continuousOn continuous_id.continuousOn
  let a := -|R| - 1
  let b := |R| + 1
  have hsupp : Function.support f ⊆ Set.Ioo a b := by
    intro x hx
    have hxR := hR x (subset_tsupport f hx)
    have hxabs : |x| ≤ |R| := (show |x| ≤ R from hxR).trans (le_abs_self R)
    exact ⟨by dsimp [a]; linarith only [(abs_le.mp hxabs).1],
      by dsimp [b]; linarith only [(abs_le.mp hxabs).2]⟩
  let F := fun t ↦ ∫ y in a..t, f y
  have hder : ∀ x, HasDerivAt F (f x) x := primitive_hasDerivAt f hf.continuous a
  have hd : deriv F = f := funext fun x ↦ (hder x).deriv
  refine ⟨F, contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (hder x).differentiableAt, hd ▸ hf⟩, ?_, hd⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
  intro x hx
  by_contra hmem
  have hout : x < a ∨ b < x := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hmem
  have hFx : F x = 0 := by
    rcases hout with hxa | hbx
    · change (∫ y in a..x, f y) = 0
      rw [intervalIntegral.integral_symm]
      have hvan : ∀ y ∈ Set.uIcc x a, f y = 0 := by
        intro y hy
        apply Function.notMem_support.mp
        intro hyf
        have hay := (hsupp hyf).1
        rw [Set.uIcc_of_le hxa.le] at hy
        exact (not_lt_of_ge hy.2) hay
      rw [intervalIntegral.integral_congr hvan]
      simp only [intervalIntegral.integral_zero, neg_zero]
    · change (∫ y in a..x, f y) = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset
        (fun y hy ↦ ⟨(hsupp hy).1, (hsupp hy).2.le.trans hbx.le⟩), hzero]
  exact hx hFx

private theorem eq_const_of_integral_deriv_mul_eq_zero (G : ℝ → ℂ) (hG : Continuous G)
    (h : ∀ χ : ℝ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ t, deriv χ t * G t = 0) : ∃ c : ℂ, G = fun _ ↦ c := by
  have hzero : ∀ χ : ℝ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      (∫ t, χ t = 0) → ∫ t, χ t * G t = 0 := by
    intro χ hχ hc hi
    obtain ⟨F, hF, hFc, hdF⟩ := exists_compact_primitive χ hχ hc hi
    simpa only [hdF] using h F hF hFc
  let bump : ContDiffBump (0 : ℝ) := default
  let ρ : ℝ → ℂ := fun x ↦ (bump.normed volume x : ℂ)
  have hρ : ContDiff ℝ ∞ ρ := Complex.ofRealCLM.contDiff.comp bump.contDiff_normed
  have hρc : HasCompactSupport ρ :=
    bump.hasCompactSupport_normed.comp_left (g := fun r : ℝ ↦ (r : ℂ)) Complex.ofReal_zero
  have hρi : ∫ x, ρ x = 1 := by
    change (∫ x, (bump.normed volume x : ℂ)) = 1
    rw [integral_complex_ofReal, bump.integral_normed, Complex.ofReal_one]
  let c : ℂ := ∫ x, ρ x * G x
  refine ⟨c, ?_⟩
  have hae : ∀ᵐ x ∂volume, G x - c = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG.sub continuous_const).locallyIntegrable
    intro φ hφ hφc
    let χ : ℝ → ℂ := fun x ↦ (φ x : ℂ)
    have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp hφ
    have hχc : HasCompactSupport χ :=
      hφc.comp_left (g := fun r : ℝ ↦ (r : ℂ)) Complex.ofReal_zero
    let a : ℂ := ∫ x, χ x
    have hh := hzero (fun x ↦ χ x - a * ρ x)
      (hχ.sub (contDiff_const.mul hρ)) (hχc.sub (hρc.mul_left)) (by
        rw [integral_sub (hχ.continuous.integrable_of_hasCompactSupport (μ := volume) hχc)
          ((hρ.continuous.integrable_of_hasCompactSupport (μ := volume) hρc).const_mul a),
          integral_const_mul, hρi, mul_one, sub_self])
    have hiχ : Integrable (fun x ↦ χ x * G x) :=
      (hχ.continuous.mul hG).integrable_of_hasCompactSupport hχc.mul_right
    have hiρ : Integrable (fun x ↦ ρ x * G x) :=
      (hρ.continuous.mul hG).integrable_of_hasCompactSupport hρc.mul_right
    have hcχ := (hχ.continuous.integrable_of_hasCompactSupport (μ := volume) hχc).mul_const c
    have heq : (∫ x, χ x * G x) - a * c = 0 := by
      simp_rw [sub_mul, mul_assoc] at hh
      rw [integral_sub hiχ (hiρ.const_mul a), integral_const_mul] at hh
      exact hh
    change (∫ x, χ x * (G x - c)) = 0
    simp_rw [mul_sub]
    rw [integral_sub hiχ hcχ, integral_mul_const]
    exact heq
  have heq := MeasureTheory.Measure.eq_of_ae_eq hae (hG.sub continuous_const) continuous_const
  exact funext fun x ↦ sub_eq_zero.mp (congrFun heq x)

open scoped ContDiff in
/-- One-dimensional weak derivative ⇒ integrated identity (du Bois-Reymond). -/
theorem sub_eq_integral_of_weak_deriv (g k : ℝ → ℂ) (hg : Continuous g) (hk : Continuous k)
    (h : ∀ χ : ℝ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ t, deriv χ t * g t = -∫ t, χ t * k t) (s t : ℝ) :
    g t - g s = ∫ τ in s..t, k τ := by
  let K : ℝ → ℂ := fun t ↦ ∫ τ in 0..t, k τ
  have hK : ∀ t, HasDerivAt K (k t) t := primitive_hasDerivAt k hk 0
  have hKc : Continuous K := (show Differentiable ℝ K from
    fun t ↦ (hK t).differentiableAt).continuous
  obtain ⟨c, hc⟩ := eq_const_of_integral_deriv_mul_eq_zero (fun t ↦ g t - K t)
    (hg.sub hKc) (by
      intro χ hχ hχc
      have hiχK : Integrable (fun x ↦ χ x * K x) :=
        (hχ.continuous.mul hKc).integrable_of_hasCompactSupport hχc.mul_right
      have hiχk : Integrable (fun x ↦ χ x * k x) :=
        (hχ.continuous.mul hk).integrable_of_hasCompactSupport hχc.mul_right
      have hidK : Integrable (fun x ↦ deriv χ x * K x) :=
        ((hχ.continuous_deriv (by simp)).mul hKc).integrable_of_hasCompactSupport
          hχc.deriv.mul_right
      have hidg : Integrable (fun x ↦ deriv χ x * g x) :=
        ((hχ.continuous_deriv (by simp)).mul hg).integrable_of_hasCompactSupport
          hχc.deriv.mul_right
      have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
        (u := χ) (u' := deriv χ) (v := K) (v' := k)
        (fun x _ ↦ (hχ.differentiable (by simp) x).hasDerivAt)
        (fun x _ ↦ hK x) hiχk hidK hiχK
      simp_rw [mul_sub]
      rw [integral_sub hidg hidK, h χ hχ hχc, hibp, neg_neg, sub_self])
  have heq : g t - g s = K t - K s := by
    have ht := congrFun hc t
    have hs := congrFun hc s
    linear_combination ht - hs
  rw [heq]
  exact intervalIntegral.integral_interval_sub_left (hk.intervalIntegrable _ _)
    (hk.intervalIntegrable _ _)

private theorem fderiv_tensor (χ η : ℝ → ℂ) (hχ : Differentiable ℝ χ)
    (hη : Differentiable ℝ η) (z v : ℝ × ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ ↦ χ w.1 * η w.2) z v =
      χ z.1 * (v.2 • deriv η z.2) + η z.2 * (v.1 • deriv χ z.1) := by
  rw [fderiv_fun_mul (c := fun w : ℝ × ℝ ↦ χ w.1)
    (d := fun w : ℝ × ℝ ↦ η w.2) ((hχ z.1).comp z differentiableAt_fst)
    ((hη z.2).comp z differentiableAt_snd)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have h1 : fderiv ℝ (fun w : ℝ × ℝ ↦ η w.2) z =
      (fderiv ℝ η z.2).comp (fderiv ℝ Prod.snd z) :=
    fderiv_comp z (hη z.2) differentiableAt_snd
  have h2 : fderiv ℝ (fun w : ℝ × ℝ ↦ χ w.1) z =
      (fderiv ℝ χ z.1).comp (fderiv ℝ Prod.fst z) :=
    fderiv_comp z (hχ z.1) differentiableAt_fst
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, fderiv_fst, fderiv_snd,
    fderiv_eq_smul_deriv]
  rfl

private theorem fderiv_tensor_time (χ η : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (hη : ContDiff ℝ ∞ η) (z : ℝ × ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ ↦ χ w.1 * η w.2) z (1, 0) = deriv χ z.1 * η z.2 := by
  rw [fderiv_tensor χ η (hχ.differentiable (by simp)) (hη.differentiable (by simp))]
  simp only [zero_smul, one_smul, mul_zero, zero_add, mul_comm]

private theorem fderiv_tensor_space_two (χ η : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (hη : ContDiff ℝ ∞ η) (z : ℝ × ℝ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ χ q.1 * η q.2) w (0, 1)) z (0, 1) =
      χ z.1 * deriv (deriv η) z.2 := by
  have heq : (fun w ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ χ q.1 * η q.2) w (0, 1)) =
      fun w ↦ χ w.1 * deriv η w.2 := by
    funext w
    rw [fderiv_tensor χ η (hχ.differentiable (by simp)) (hη.differentiable (by simp))]
    simp only [one_smul, zero_smul, mul_zero, add_zero]
  rw [heq, fderiv_tensor χ (deriv η) (hχ.differentiable (by simp))
    ((contDiff_infty_iff_deriv.mp hη).2.differentiable (by simp))]
  simp only [one_smul, zero_smul, mul_zero, add_zero]

private theorem hasCompactSupport_tensor (χ η : ℝ → ℂ)
    (hχ : HasCompactSupport χ) (hη : HasCompactSupport η) :
    HasCompactSupport (fun z : ℝ × ℝ ↦ χ z.1 * η z.2) := by
  apply HasCompactSupport.of_support_subset_isCompact (hχ.prod hη)
  intro z hz
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hz
  exact ⟨subset_tsupport χ h1, subset_tsupport η h2⟩

private theorem integrable_tensor_mul (f : ℝ × ℝ → ℂ) (hf : Continuous f)
    (χ η : ℝ → ℂ) (hχ : Continuous χ) (hη : Continuous η)
    (hχc : HasCompactSupport χ) (hηc : HasCompactSupport η) :
    Integrable (fun z : ℝ × ℝ ↦ χ z.1 * (f z * η z.2)) := by
  have hc := (hasCompactSupport_tensor χ η hχc hηc).mul_right (f' := f)
  have heq : (fun z : ℝ × ℝ ↦ χ z.1 * (f z * η z.2)) =
      (fun z : ℝ × ℝ ↦ χ z.1 * η z.2) * f := by
    funext z
    dsimp only [Pi.mul_apply]
    ring
  rw [heq]
  exact (((hχ.comp continuous_fst).mul (hη.comp continuous_snd)).mul hf)
    |>.integrable_of_hasCompactSupport hc

private theorem integral_tensor_mul (f : ℝ × ℝ → ℂ) (hf : Continuous f)
    (χ η : ℝ → ℂ) (hχ : Continuous χ) (hη : Continuous η)
    (hχc : HasCompactSupport χ) (hηc : HasCompactSupport η) :
    (∫ z : ℝ × ℝ, χ z.1 * (f z * η z.2)) =
      ∫ t, χ t * (∫ y, f (t, y) * η y) := by
  have hi := integrable_tensor_mul f hf χ η hχ hη hχc hηc
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_const_mul]

private theorem weak_deriv_of_compact_test (p : ℝ) (hp : 1 ≤ p) (u : C(ℝ × ℝ, ℂ))
    (hu : IsDistributionalNLSSolution p u)
    (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    (∫ t, deriv χ t * (∫ y, u (t, y) * η y)) =
      -(∫ t, χ t * (Complex.I * (∫ y, u (t, y) * deriv (deriv η) y) -
        Complex.I * (∫ y, nlsNonlin p (u (t, y)) * η y))) := by
  have hdη : ContDiff ℝ ∞ (deriv η) := hη.deriv'
  have hddη : ContDiff ℝ ∞ (deriv (deriv η)) := hdη.deriv'
  have hψ : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ χ z.1 * η z.2) :=
    (hχ.comp contDiff_fst).mul (hη.comp contDiff_snd)
  have heq := hu _ hψ (hasCompactSupport_tensor χ η hχc hηc)
  simp_rw [fderiv_tensor_time χ η hχ hη, fderiv_tensor_space_two χ η hχ hη] at heq
  have hF : Continuous (fun z : ℝ × ℝ ↦ nlsNonlin p (u z)) :=
    (continuous_nlsNonlin p hp).comp u.continuous
  have hiA := integrable_tensor_mul u u.continuous (deriv χ) η
    (hχ.continuous_deriv (by simp)) hη.continuous hχc.deriv hηc
  have hiB := integrable_tensor_mul u u.continuous χ (deriv (deriv η))
    hχ.continuous hddη.continuous hχc hηc.deriv.deriv
  have hiC := integrable_tensor_mul (fun z ↦ nlsNonlin p (u z)) hF χ η
    hχ.continuous hη.continuous hχc hηc
  have hleft : (fun z : ℝ × ℝ ↦ u z *
      (-Complex.I * (deriv χ z.1 * η z.2) + χ z.1 * deriv (deriv η) z.2)) =
      fun z ↦ -Complex.I * (deriv χ z.1 * (u z * η z.2)) +
        χ z.1 * (u z * deriv (deriv η) z.2) := by
    funext z
    ring
  have hright : (fun z : ℝ × ℝ ↦ ((‖u z‖ ^ (p - 1) : ℝ) : ℂ) * u z *
      (χ z.1 * η z.2)) = fun z ↦ χ z.1 * (nlsNonlin p (u z) * η z.2) := by
    funext z
    dsimp only [nlsNonlin]
    ring
  rw [hleft, hright, integral_add (hiA.const_mul _) hiB, integral_const_mul,
    integral_tensor_mul u u.continuous (deriv χ) η
      (hχ.continuous_deriv (by simp)) hη.continuous hχc.deriv hηc,
    integral_tensor_mul u u.continuous χ (deriv (deriv η))
      hχ.continuous hddη.continuous hχc hηc.deriv.deriv,
    integral_tensor_mul (fun z ↦ nlsNonlin p (u z)) hF χ η
      hχ.continuous hη.continuous hχc hηc] at heq
  have hiBt : Integrable (fun t ↦ χ t * (∫ y, u (t, y) * deriv (deriv η) y)) := by
    have hi := hiB
    rw [Measure.volume_eq_prod] at hi
    simpa only [integral_const_mul] using hi.integral_prod_left
  have hiCt : Integrable (fun t ↦ χ t * (∫ y, nlsNonlin p (u (t, y)) * η y)) := by
    have hi := hiC
    rw [Measure.volume_eq_prod] at hi
    simpa only [integral_const_mul] using hi.integral_prod_left
  have rearrange (a b c : ℂ) : a * (Complex.I * b - Complex.I * c) =
      Complex.I * (a * b) - Complex.I * (a * c) := by ring
  simp_rw [rearrange]
  rw [integral_sub (hiBt.const_mul _) (hiCt.const_mul _), integral_const_mul,
    integral_const_mul]
  linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring)) Complex.I * heq

private theorem continuous_pairing_of_slab_bound (f : ℝ × ℝ → ℂ) (hf : Continuous f)
    (hb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ, ‖f (t, x)‖ ≤ B)
    (η : ℝ → ℂ) (hη : Continuous η) (hiη : Integrable η) :
    Continuous (fun t ↦ ∫ y, f (t, y) * η y) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let T := |t| + 1
  obtain ⟨B, hB⟩ := hb T
  have ht : t ∈ Set.Ioo (-T) T := by
    constructor <;> dsimp [T] <;> linarith only [neg_abs_le t, le_abs_self t]
  apply continuousAt_of_dominated (bound := fun y ↦ B * ‖η y‖)
  · exact Filter.Eventually.of_forall fun s ↦
      ((hf.comp (continuous_const.prodMk continuous_id)).mul hη).aestronglyMeasurable
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact Filter.Eventually.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB s ⟨hs.1.le, hs.2.le⟩ y) (norm_nonneg _)
  · exact hiη.norm.const_mul B
  · exact Filter.Eventually.of_forall fun y ↦
      ((hf.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt

private theorem norm_nlsNonlin_le_aux (p B : ℝ) (hp : 1 ≤ p) (z : ℂ) (hz : ‖z‖ ≤ B) :
    ‖nlsNonlin p z‖ ≤ (max B 1) ^ (p - 1) * max B 1 := by
  have hq : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hB : ‖z‖ ≤ max B 1 := hz.trans (le_max_left B 1)
  simp only [nlsNonlin, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) (p - 1))]
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg z) hB hq) hB (norm_nonneg z)
    (Real.rpow_nonneg (le_trans zero_le_one (le_max_right B 1)) _)

private theorem nonlin_slab_bound (p : ℝ) (hp : 1 ≤ p) (u : C(ℝ × ℝ, ℂ))
    (hb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ, ‖u (t, x)‖ ≤ B) :
    ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ,
      ‖nlsNonlin p (u (t, x))‖ ≤ B := by
  intro T
  obtain ⟨B, hB⟩ := hb T
  exact ⟨(max B 1) ^ (p - 1) * max B 1,
    fun t ht x ↦ norm_nlsNonlin_le_aux p B hp _ (hB t ht x)⟩

private theorem integral_mul_compact_sub_of_solution (p : ℝ) (hp : 1 ≤ p)
    (u : C(ℝ × ℝ, ℂ)) (hu : IsDistributionalNLSSolution p u)
    (hb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ, ‖u (t, x)‖ ≤ B)
    (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (s t : ℝ) :
    (∫ y, u (t, y) * η y) - (∫ y, u (s, y) * η y) =
      ∫ τ in s..t, (Complex.I * (∫ y, u (τ, y) * deriv (deriv η) y) -
        Complex.I * (∫ y, nlsNonlin p (u (τ, y)) * η y)) := by
  have hdη : ContDiff ℝ ∞ (deriv η) := hη.deriv'
  have hddη : ContDiff ℝ ∞ (deriv (deriv η)) := hdη.deriv'
  refine sub_eq_integral_of_weak_deriv (fun τ ↦ ∫ y, u (τ, y) * η y)
    (fun τ ↦ Complex.I * (∫ y, u (τ, y) * deriv (deriv η) y) -
      Complex.I * (∫ y, nlsNonlin p (u (τ, y)) * η y)) ?_ ?_ ?_ s t
  · exact continuous_pairing_of_slab_bound u u.continuous hb η hη.continuous
      (hη.continuous.integrable_of_hasCompactSupport hηc)
  · exact (continuous_const.mul (continuous_pairing_of_slab_bound u u.continuous hb
      _ hddη.continuous (hddη.continuous.integrable_of_hasCompactSupport hηc.deriv.deriv))).sub
      (continuous_const.mul (continuous_pairing_of_slab_bound _
        ((continuous_nlsNonlin p hp).comp u.continuous) (nonlin_slab_bound p hp u hb)
        η hη.continuous (hη.continuous.integrable_of_hasCompactSupport hηc)))
  · exact weak_deriv_of_compact_test p hp u hu η hη hηc

private noncomputable def scaledTest (η ρ : ℝ → ℂ) (a : ℝ) (y : ℝ) : ℂ :=
  η y * ρ (a * y)

private theorem scaledTest_smooth (η ρ : ℝ → ℂ) (hη : ContDiff ℝ ∞ η)
    (hρ : ContDiff ℝ ∞ ρ) (a : ℝ) : ContDiff ℝ ∞ (scaledTest η ρ a) :=
  hη.mul (hρ.comp (contDiff_const.mul contDiff_id))

private theorem scaledTest_compact (η ρ : ℝ → ℂ) (hρc : HasCompactSupport ρ)
    (a : ℝ) (ha : a ≠ 0) : HasCompactSupport (scaledTest η ρ a) :=
  (hρc.comp_isClosedEmbedding (Homeomorph.mulLeft₀ a ha).isClosedEmbedding).mul_left

private theorem scaledTest_deriv_two (η ρ : ℝ → ℂ) (hη : ContDiff ℝ ∞ η)
    (hρ : ContDiff ℝ ∞ ρ) (a y : ℝ) :
    deriv (deriv (scaledTest η ρ a)) y =
      deriv (deriv η) y * ρ (a * y) +
        2 * (deriv η y * ((a : ℂ) * deriv ρ (a * y))) +
        η y * ((a : ℂ) ^ 2 * deriv (deriv ρ) (a * y)) := by
  have hdη : ContDiff ℝ ∞ (deriv η) := hη.deriv'
  have hdρ : ContDiff ℝ ∞ (deriv ρ) := hρ.deriv'
  have hr (x : ℝ) : HasDerivAt (fun z ↦ ρ (a * z)) ((a : ℂ) * deriv ρ (a * x)) x := by
    simpa only [smul_eq_mul, Complex.real_smul, mul_one, Function.comp_def] using
      ((hρ.differentiable (by simp) (a * x)).hasDerivAt.scomp x
        ((hasDerivAt_id x).const_mul a))
  have hdr (x : ℝ) : HasDerivAt (fun z ↦ deriv ρ (a * z))
      ((a : ℂ) * deriv (deriv ρ) (a * x)) x := by
    simpa only [smul_eq_mul, Complex.real_smul, mul_one, Function.comp_def] using
      ((hdρ.differentiable (by simp) (a * x)).hasDerivAt.scomp x
        ((hasDerivAt_id x).const_mul a))
  have hd : deriv (scaledTest η ρ a) = fun x ↦
      deriv η x * ρ (a * x) + η x * ((a : ℂ) * deriv ρ (a * x)) := by
    funext x
    exact ((hη.differentiable (by simp) x).hasDerivAt.mul (hr x)).deriv
  rw [hd]
  have hh := (((hdη.differentiable (by simp) y).hasDerivAt.mul (hr y)).add
    ((hη.differentiable (by simp) y).hasDerivAt.mul ((hdr y).const_mul (a : ℂ)))).deriv
  convert hh using 1; ring

private theorem schwartz_compact_approx (η : 𝓢(ℝ, ℂ)) :
    ∃ (ζ : ℕ → ℝ → ℂ) (b : ℝ → ℝ), Integrable b ∧
      (∀ n, ContDiff ℝ ∞ (ζ n) ∧ HasCompactSupport (ζ n)) ∧
      (∀ n y, ‖ζ n y‖ ≤ b y ∧ ‖deriv (deriv (ζ n)) y‖ ≤ b y) ∧
      (∀ y, Tendsto (fun n ↦ ζ n y) atTop (𝓝 (η y)) ∧
        Tendsto (fun n ↦ deriv (deriv (ζ n)) y) atTop (𝓝 (deriv (deriv η) y))) := by
  let bump : ContDiffBump (0 : ℝ) := default
  let ρ : ℝ → ℂ := fun y ↦ (bump y : ℂ)
  have hρ : ContDiff ℝ ∞ ρ := Complex.ofRealCLM.contDiff.comp bump.contDiff
  have hρc : HasCompactSupport ρ :=
    bump.hasCompactSupport.comp_left (g := fun r : ℝ ↦ (r : ℂ)) Complex.ofReal_zero
  have hρ0 : ρ 0 = 1 := by
    dsimp [ρ]
    rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le),
      Complex.ofReal_one]
  have hdρ : ContDiff ℝ ∞ (deriv ρ) := hρ.deriv'
  have hddρ : ContDiff ℝ ∞ (deriv (deriv ρ)) := hdρ.deriv'
  obtain ⟨C, hC0, hC⟩ := hρc.exists_bound_iteratedFDeriv hρ 2
  have hCρ (y : ℝ) : ‖ρ y‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero] using
      hC 0 (by omega) y
  have hCdρ (y : ℝ) : ‖deriv ρ y‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] using
      hC 1 (by omega) y
  have hCddρ (y : ℝ) : ‖deriv (deriv ρ) y‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ,
      iteratedDeriv_zero] using hC 2 (by omega) y
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha0 (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha1 (n : ℕ) : a n ≤ 1 := by
    dsimp [a]
    exact (div_le_one (by positivity)).mpr (by
      linarith only [Nat.cast_nonneg (α := ℝ) n])
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ζ := fun n ↦ scaledTest η ρ (a n)
  let b := fun y ↦ C * (‖η y‖ + 2 * ‖deriv η y‖ + ‖deriv (deriv η) y‖)
  have hiη : Integrable (fun y ↦ ‖η y‖) := η.integrable.norm
  have hidη : Integrable (fun y ↦ ‖deriv η y‖) :=
    (SchwartzMap.derivCLM ℝ ℂ η).integrable.norm
  have hiddη : Integrable (fun y ↦ ‖deriv (deriv η) y‖) :=
    (SchwartzMap.derivCLM ℝ ℂ (SchwartzMap.derivCLM ℝ ℂ η)).integrable.norm
  refine ⟨ζ, b, ((hiη.add (hidη.const_mul 2)).add hiddη).const_mul C, ?_, ?_, ?_⟩
  · intro n
    exact ⟨scaledTest_smooth _ _ η.smooth' hρ _,
      scaledTest_compact _ _ hρc _ (ha0 n).ne'⟩
  · intro n y
    have hna : ‖(a n : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha0 n)] using ha1 n
    constructor
    · change ‖η y * ρ (a n * y)‖ ≤ b y
      rw [norm_mul]
      calc
        _ ≤ ‖η y‖ * C := mul_le_mul_of_nonneg_left (hCρ _) (norm_nonneg _)
        _ ≤ b y := by
          dsimp [b]
          rw [mul_comm ‖η y‖ C]
          apply mul_le_mul_of_nonneg_left _ hC0
          linarith only [norm_nonneg (deriv η y), norm_nonneg (deriv (deriv η) y)]
    · change ‖deriv (deriv (scaledTest η ρ (a n))) y‖ ≤ b y
      rw [scaledTest_deriv_two (η : ℝ → ℂ) ρ (by exact η.smooth') hρ]
      calc
        _ ≤ ‖deriv (deriv η) y * ρ (a n * y)‖ +
            ‖2 * (deriv η y * ((a n : ℂ) * deriv ρ (a n * y)))‖ +
            ‖η y * ((a n : ℂ) ^ 2 * deriv (deriv ρ) (a n * y))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖deriv (deriv η) y‖ * C + 2 * (‖deriv η y‖ * (1 * C)) +
            ‖η y‖ * (1 ^ 2 * C) := by
          simp only [norm_mul, norm_pow, Complex.norm_ofNat]
          gcongr
          · exact hCρ _
          · exact hCdρ _
          · exact hCddρ _
        _ = b y := by dsimp [b]; ring
  · intro y
    have hay : Tendsto (fun n ↦ a n * y) atTop (𝓝 0) := by
      simpa only [zero_mul] using ha.mul_const y
    have hr := hρ.continuous.continuousAt.tendsto.comp hay
    rw [hρ0] at hr
    have hdr := hdρ.continuous.continuousAt.tendsto.comp hay
    have hddr := hddρ.continuous.continuousAt.tendsto.comp hay
    have hac : Tendsto (fun n ↦ (a n : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp ha
    constructor
    · simpa only [Function.comp_def, ζ, scaledTest, mul_one] using tendsto_const_nhds.mul hr
    · simp_rw [ζ, scaledTest_deriv_two (η : ℝ → ℂ) ρ (by exact η.smooth') hρ]
      simpa only [Function.comp_def, mul_one, zero_mul, mul_zero, add_zero,
        zero_pow (by omega : 2 ≠ 0)] using
        ((tendsto_const_nhds.mul hr).add
          (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hac.mul hdr)))).add
          (tendsto_const_nhds.mul ((hac.pow 2).mul hddr))

private theorem norm_pairing_le (f η : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ y, ‖f y‖ ≤ B) (b : ℝ → ℝ) (hib : Integrable b)
    (hη : ∀ y, ‖η y‖ ≤ b y) : ‖∫ y, f y * η y‖ ≤ B * ∫ y, b y := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hib.const_mul B)
  exact Filter.Eventually.of_forall fun y ↦ by
    rw [norm_mul]
    exact mul_le_mul (hf y) (hη y) (norm_nonneg _) hB

private theorem tendsto_pairing_of_slab_bound (f : ℝ × ℝ → ℂ) (hf : Continuous f)
    (hb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ, ‖f (t, x)‖ ≤ B)
    (ζ : ℕ → ℝ → ℂ) (hζ : ∀ n, Continuous (ζ n)) (η : ℝ → ℂ)
    (b : ℝ → ℝ) (hib : Integrable b) (hζb : ∀ n y, ‖ζ n y‖ ≤ b y)
    (hlim : ∀ y, Tendsto (fun n ↦ ζ n y) atTop (𝓝 (η y))) (t : ℝ) :
    Tendsto (fun n ↦ ∫ y, f (t, y) * ζ n y) atTop (𝓝 (∫ y, f (t, y) * η y)) := by
  obtain ⟨B, hB⟩ := hb |t|
  have ht : t ∈ Set.Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
  apply tendsto_integral_of_dominated_convergence (fun y ↦ max B 1 * b y)
  · intro n
    exact ((hf.comp (continuous_const.prodMk continuous_id)).mul (hζ n)).aestronglyMeasurable
  · exact hib.const_mul _
  · intro n
    exact Filter.Eventually.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul ((hB t ht y).trans (le_max_left B 1)) (hζb n y) (norm_nonneg _)
        (zero_le_one.trans (le_max_right B 1))
  · exact Filter.Eventually.of_forall fun y ↦ tendsto_const_nhds.mul (hlim y)

private theorem tendsto_intervalIntegral_of_bound (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ)
    (hF : ∀ n, Continuous (F n)) (s t C : ℝ)
    (hbound : ∀ n τ, τ ∈ Set.uIcc s t → ‖F n τ‖ ≤ C)
    (hlim : ∀ τ, Tendsto (fun n ↦ F n τ) atTop (𝓝 (f τ))) :
    Tendsto (fun n ↦ ∫ τ in s..t, F n τ) atTop (𝓝 (∫ τ in s..t, f τ)) := by
  have hi (a b : ℝ) (hab : Set.Ioc a b ⊆ Set.uIcc s t) :
      Tendsto (fun n ↦ ∫ τ in Set.Ioc a b, F n τ) atTop
        (𝓝 (∫ τ in Set.Ioc a b, f τ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    · exact fun n ↦ (hF n).aestronglyMeasurable
    · exact integrable_const C
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact hbound n τ (hab hτ)
    · exact Filter.Eventually.of_forall hlim
  exact (hi s t (fun _ hτ ↦ ⟨(min_le_left s t).trans hτ.1.le,
    hτ.2.trans (le_max_right s t)⟩)).sub
    (hi t s (fun _ hτ ↦ ⟨(min_le_right s t).trans hτ.1.le,
      hτ.2.trans (le_max_left s t)⟩))

/-- The equation tested against `χ(t) η(y)`, `η` Schwartz (cutoff limit in `y`). -/
theorem integral_mul_schwartz_sub_of_solution (p : ℝ) (hp : 1 ≤ p) (u : C(ℝ × ℝ, ℂ))
    (hu : IsDistributionalNLSSolution p u)
    (hb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ, ‖u (t, x)‖ ≤ B)
    (η : 𝓢(ℝ, ℂ)) (s t : ℝ) :
    (∫ y, u (t, y) * η y) - (∫ y, u (s, y) * η y) =
      ∫ τ in s..t, (Complex.I * (∫ y, u (τ, y) * iteratedDeriv 2 η y) -
        Complex.I * (∫ y, nlsNonlin p (u (τ, y)) * η y)) := by
  obtain ⟨ζ, b, hib, hζ, hζb, hζlim⟩ := schwartz_compact_approx η
  have hF : Continuous (fun z : ℝ × ℝ ↦ nlsNonlin p (u z)) :=
    (continuous_nlsNonlin p hp).comp u.continuous
  have hFb := nonlin_slab_bound p hp u hb
  have hζcont (n : ℕ) := (hζ n).1.continuous
  have hζddcont (n : ℕ) : Continuous (deriv (deriv (ζ n))) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (hζ n).1).2).2).continuous
  have hlim1 := tendsto_pairing_of_slab_bound u u.continuous hb ζ hζcont η b hib
    (fun n y ↦ (hζb n y).1) (fun y ↦ (hζlim y).1)
  have hlim2 := tendsto_pairing_of_slab_bound u u.continuous hb
    (fun n ↦ deriv (deriv (ζ n))) hζddcont (deriv (deriv η)) b hib
    (fun n y ↦ (hζb n y).2) (fun y ↦ (hζlim y).2)
  have hlim3 := tendsto_pairing_of_slab_bound _ hF hFb ζ hζcont η b hib
    (fun n y ↦ (hζb n y).1) (fun y ↦ (hζlim y).1)
  let F := fun n τ ↦ Complex.I * (∫ y, u (τ, y) * deriv (deriv (ζ n)) y) -
    Complex.I * (∫ y, nlsNonlin p (u (τ, y)) * ζ n y)
  have hFc (n : ℕ) : Continuous (F n) := by
    exact (continuous_const.mul (continuous_pairing_of_slab_bound u u.continuous hb _
      (hζddcont n) ((hζddcont n).integrable_of_hasCompactSupport (hζ n).2.deriv.deriv))).sub
      (continuous_const.mul (continuous_pairing_of_slab_bound _ hF hFb _ (hζcont n)
        ((hζcont n).integrable_of_hasCompactSupport (hζ n).2)))
  let T := |s| + |t| + 1
  obtain ⟨B, hB⟩ := hb T
  obtain ⟨D, hD⟩ := hFb T
  have hτ (τ : ℝ) (hτ : τ ∈ Set.uIcc s t) : τ ∈ Set.Icc (-T) T := by
    rw [Set.mem_uIcc] at hτ
    rcases hτ with hτ | hτ <;> constructor <;> dsimp [T] <;>
      linarith only [hτ.1, hτ.2, neg_abs_le s, le_abs_self s,
        neg_abs_le t, le_abs_self t, abs_nonneg s, abs_nonneg t]
  have hFn (n : ℕ) (τ : ℝ) (hτst : τ ∈ Set.uIcc s t) :
      ‖F n τ‖ ≤ (max B 1 + max D 1) * ∫ y, b y := by
    calc
      _ ≤ ‖∫ y, u (τ, y) * deriv (deriv (ζ n)) y‖ +
          ‖∫ y, nlsNonlin p (u (τ, y)) * ζ n y‖ := by
        simpa only [F, norm_mul, Complex.norm_I, one_mul] using norm_sub_le
          (Complex.I * (∫ y, u (τ, y) * deriv (deriv (ζ n)) y))
          (Complex.I * (∫ y, nlsNonlin p (u (τ, y)) * ζ n y))
      _ ≤ max B 1 * (∫ y, b y) + max D 1 * (∫ y, b y) := add_le_add
        (norm_pairing_le _ _ _ (zero_le_one.trans (le_max_right B 1))
          (fun y ↦ (hB τ (hτ τ hτst) y).trans (le_max_left B 1)) b hib
          (fun y ↦ (hζb n y).2))
        (norm_pairing_le _ _ _ (zero_le_one.trans (le_max_right D 1))
          (fun y ↦ (hD τ (hτ τ hτst) y).trans (le_max_left D 1)) b hib
          (fun y ↦ (hζb n y).1))
      _ = _ := by ring
  have hright := tendsto_intervalIntegral_of_bound F _ hFc s t _ hFn
    (fun τ ↦ (tendsto_const_nhds.mul (hlim2 τ)).sub (tendsto_const_nhds.mul (hlim3 τ)))
  have heq : ∀ n, (∫ y, u (t, y) * ζ n y) - (∫ y, u (s, y) * ζ n y) =
      ∫ τ in s..t, F n τ := fun n ↦
    integral_mul_compact_sub_of_solution p hp u hu hb _ (hζ n).1 (hζ n).2 s t
  have hleft := (hlim1 t).sub (hlim1 s)
  have hsame := tendsto_nhds_unique hleft (hright.congr (fun n ↦ (heq n).symm))
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hsame

private theorem hasDerivAt_lpKernelD_reflect (k : ℕ) (N x y : ℝ) :
    HasDerivAt (fun z ↦ lpKernelD k N (x - z)) (-lpKernelD (k + 1) N (x - y)) y := by
  simpa only [Function.comp_def, Complex.real_smul, Complex.ofReal_neg,
    Complex.ofReal_one, neg_one_mul] using
    (hasDerivAt_lpKernelD k N (x - y)).scomp y ((hasDerivAt_id y).const_sub x)

private theorem exists_schwartz_lpKernelD_reflect (k : ℕ) (N : ℝ) (hN : 0 < N) (x : ℝ) :
    ∃ η : 𝓢(ℝ, ℂ), ∀ y, η y = lpKernelD k N (x - y) := by
  have hg : (fun y : ℝ ↦ N * (x - y)).HasTemperateGrowth := by fun_prop
  have hu : ∃ (k : ℕ) (C : ℝ), ∀ y : ℝ,
      ‖y‖ ≤ C * (1 + ‖N * (x - y)‖) ^ k := by
    refine ⟨1, ‖x‖ + N⁻¹, fun y ↦ ?_⟩
    rw [pow_one]
    have heq : N⁻¹ * ‖N * (x - y)‖ = ‖x - y‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos hN, ← mul_assoc, inv_mul_cancel₀ hN.ne',
        one_mul]
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
    rw [← heq] at htri
    nlinarith only [htri, norm_nonneg x, norm_nonneg (N * (x - y)), inv_pos.mpr hN]
  refine ⟨((N : ℂ) ^ (k + 1)) • (SchwartzMap.compCLM ℂ hg hu (lpKernelDeriv k)), ?_⟩
  intro y
  rfl

private theorem lpKernelD_zero_aux (N x : ℝ) : lpKernelD 0 N x = lpKernel N x := by
  simp only [lpKernelD, lpKernelDeriv, Function.iterate_zero, id_eq, Nat.zero_add,
    pow_one, lpKernel]

/-- The time derivative of a frequency-truncated continuous distributional solution. -/
theorem hasDerivAt_lowPass_of_solution (p : ℝ) (hp : 1 ≤ p) (u : C(ℝ × ℝ, ℂ))
    (hu : IsDistributionalNLSSolution p u)
    (hb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ, ‖u (t, x)‖ ≤ B)
    (N : ℝ) (hN : 0 < N) (x t : ℝ) :
    HasDerivAt (fun s ↦ lowPass N (fun y ↦ u (s, y)) x)
      (Complex.I * lowPassD 2 N (fun y ↦ u (t, y)) x -
        Complex.I * lowPass N (fun y ↦ nlsNonlin p (u (t, y))) x) t := by
  obtain ⟨η, hη⟩ := exists_schwartz_lpKernelD_reflect 0 N hN x
  have hη0 : (η : ℝ → ℂ) = fun y ↦ lpKernel N (x - y) := by
    funext y
    rw [hη y, lpKernelD_zero_aux]
  have hηd : deriv η = fun y ↦ -lpKernelD 1 N (x - y) := by
    have heq : (η : ℝ → ℂ) = fun y ↦ lpKernelD 0 N (x - y) := funext hη
    rw [heq]
    exact funext fun y ↦ (hasDerivAt_lpKernelD_reflect 0 N x y).deriv
  have hηdd : deriv (deriv η) = fun y ↦ lpKernelD 2 N (x - y) := by
    rw [hηd]
    funext y
    change deriv (-fun z ↦ lpKernelD 1 N (x - z)) y = lpKernelD 2 N (x - y)
    simpa only [neg_neg] using (hasDerivAt_lpKernelD_reflect 1 N x y).neg.deriv
  let K := fun τ ↦ Complex.I * (∫ y, u (τ, y) * deriv (deriv η) y) -
    Complex.I * (∫ y, nlsNonlin p (u (τ, y)) * η y)
  have hdη : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp
    (show ContDiff ℝ ∞ (η : ℝ → ℂ) from η.smooth')).2
  have hddη : ContDiff ℝ ∞ (deriv (deriv η)) := hdη.deriv'
  have hK : Continuous K :=
    (continuous_const.mul (continuous_pairing_of_slab_bound u u.continuous hb _
      hddη.continuous
      (SchwartzMap.derivCLM ℝ ℂ (SchwartzMap.derivCLM ℝ ℂ η)).integrable)).sub
    (continuous_const.mul (continuous_pairing_of_slab_bound _
      ((continuous_nlsNonlin p hp).comp u.continuous) (nonlin_slab_bound p hp u hb)
      _ η.continuous η.integrable))
  have hprim : (fun s ↦ lowPass N (fun y ↦ u (s, y)) x) =
      fun s ↦ lowPass N (fun y ↦ u (0, y)) x + ∫ τ in 0..s, K τ := by
    funext s
    have hi := integral_mul_schwartz_sub_of_solution p hp u hu hb η 0 s
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hi
    simp_rw [hηdd, hη0, mul_comm (u _), mul_comm (nlsNonlin _ _)] at hi
    change lowPass N (fun y ↦ u (s, y)) x - lowPass N (fun y ↦ u (0, y)) x = _ at hi
    have hKi : (∫ τ in 0..s, K τ) =
        ∫ τ in 0..s, (Complex.I * lowPassD 2 N (fun y ↦ u (τ, y)) x -
          Complex.I * lowPass N (fun y ↦ nlsNonlin p (u (τ, y))) x) := by
      dsimp only [K]
      simp_rw [hηdd, hη0, mul_comm (u _), mul_comm (nlsNonlin _ _)]
      rfl
    rw [hKi]
    exact (sub_eq_iff_eq_add.mp hi).trans (add_comm _ _)
  rw [hprim]
  have hd := (primitive_hasDerivAt K hK 0 t).const_add
    (lowPass N (fun y ↦ u (0, y)) x)
  convert hd using 1
  dsimp only [K, lowPass, lowPassD]
  simp_rw [hηdd, hη0, mul_comm (u _), mul_comm (nlsNonlin _ _)]

private theorem tendsto_integral_comp_mul_of_compact (v : ℕ → C(ℝ × ℝ, ℂ))
    (u : C(ℝ × ℝ, ℂ)) (hlim : Tendsto v atTop (𝓝 u)) (F : ℂ → ℂ) (hF : Continuous F)
    (ψ : ℝ × ℝ → ℂ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun n ↦ ∫ z, F (v n z) * ψ z) atTop (𝓝 (∫ z, F (u z) * ψ z)) := by
  have heval : Continuous (fun q : C(ℝ × ℝ, ℂ) × (ℝ × ℝ) ↦ F (q.1 q.2)) := by
    fun_prop
  obtain ⟨B, hB⟩ := (hlim.isCompact_insert_range.prod hψc).exists_bound_of_continuousOn
    heval.continuousOn
  apply tendsto_integral_of_dominated_convergence (fun z ↦ max B 1 * ‖ψ z‖)
  · exact fun n ↦ ((hF.comp (v n).continuous).mul hψ).aestronglyMeasurable
  · exact (hψ.integrable_of_hasCompactSupport hψc).norm.const_mul _
  · intro n
    exact Filter.Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ tsupport ψ
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((hB (v n, z) ⟨Set.mem_insert_of_mem _ (Set.mem_range_self n), hz⟩).trans
            (le_max_left B 1)) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, norm_zero, mul_zero]
  · exact Filter.Eventually.of_forall fun z ↦
      ((hF.continuousAt.tendsto.comp ((continuous_eval_const z).tendsto u
        |>.comp hlim)).mul_const (ψ z))

/-- Distributional NLS solutions are closed under convergence on compact sets. -/
theorem isDistributionalNLSSolution_of_tendsto (p : ℝ) (hp : 1 ≤ p) (v : ℕ → C(ℝ × ℝ, ℂ))
    (u : C(ℝ × ℝ, ℂ)) (hv : ∀ n, IsDistributionalNLSSolution p (v n))
    (hlim : Tendsto v atTop (𝓝 u)) : IsDistributionalNLSSolution p u := by
  intro ψ hψ hψc
  have hdψ : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have hsψ : ContDiff ℝ ∞ (fun w ↦ fderiv ℝ ψ w (0, 1)) :=
    hdψ.clm_apply contDiff_const
  have hdsψ : ContDiff ℝ ∞ (fderiv ℝ (fun w ↦ fderiv ℝ ψ w (0, 1))) :=
    hsψ.fderiv_right (by simp)
  let A := fun z ↦ -Complex.I * fderiv ℝ ψ z (1, 0) +
    fderiv ℝ (fun w ↦ fderiv ℝ ψ w (0, 1)) z (0, 1)
  have hA : Continuous A :=
    (continuous_const.mul (hdψ.continuous.clm_apply continuous_const)).add
      (hdsψ.continuous.clm_apply continuous_const)
  have hAc : HasCompactSupport A :=
    ((hψc.fderiv_apply ℝ (1, 0)).mul_left).add
      ((hψc.fderiv_apply ℝ (0, 1)).fderiv_apply ℝ (0, 1))
  have hleft := tendsto_integral_comp_mul_of_compact v u hlim id continuous_id A hA hAc
  have hright := tendsto_integral_comp_mul_of_compact v u hlim (nlsNonlin p)
    (continuous_nlsNonlin p hp) ψ hψ.continuous hψc
  exact tendsto_nhds_unique hleft (hright.congr (fun n ↦ (hv n ψ hψ hψc).symm))

end InfiniteVolume
