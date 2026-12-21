module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Calculus on spaces of continuous paths

Pointwise operator action and superposition calculus on compact parameter spaces. On symmetric
time intervals the primitive operator defines a Volterra operator. Its iterates have factorial
decay, so the linearized path equation is invertible without a restriction on the interval length.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace InfiniteVolume

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous field of bounded linear operators acts pointwise on continuous paths. -/
noncomputable def pathApplyL (A : C(K, E →L[ℝ] E)) : C(K, E) →L[ℝ] C(K, E) := by
  refine LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun t ↦ A t (v t), A.continuous.clm_apply v.continuous⟩
      map_add' := fun u v ↦ by ext t; exact map_add (A t) (u t) (v t)
      map_smul' := fun r v ↦ by ext t; exact map_smul (A t) r (v t) }
    ‖A‖ ?_
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr
  intro t
  exact ((A t).le_opNorm (v t)).trans
    (mul_le_mul (A.norm_coe_le_norm t) (v.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

/-- The norm of pointwise operator action is controlled by the operator path's sup norm. -/
theorem norm_pathApplyL_le (A : C(K, E →L[ℝ] E)) : ‖pathApplyL A‖ ≤ ‖A‖ := by
  apply (pathApplyL A).opNorm_le_bound (norm_nonneg A)
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr
  intro t
  change ‖A t (v t)‖ ≤ _
  exact ((A t).le_opNorm (v t)).trans
    (mul_le_mul (A.norm_coe_le_norm t) (v.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

/-- Pointwise operator action depends continuously and linearly on the operator field. -/
noncomputable def pathApplyCLM : C(K, E →L[ℝ] E) →L[ℝ] (C(K, E) →L[ℝ] C(K, E)) := by
  refine LinearMap.mkContinuous
    { toFun := fun A : C(K, E →L[ℝ] E) ↦ pathApplyL (K := K) (E := E) A
      map_add' := fun A B ↦ by ext v t; rfl
      map_smul' := fun r A ↦ by ext v t; rfl }
    1 ?_
  intro A
  change ‖pathApplyL A‖ ≤ 1 * ‖A‖
  simpa only [one_mul] using norm_pathApplyL_le A

/-- The derivative of superposition acts pointwise by the derivative of the base map. -/
theorem pathSuperposition_hasFDerivAt (X : E → E) (hX : ContDiff ℝ 1 X)
    (v : C(K, E)) :
    HasFDerivAt (fun u : C(K, E) ↦ (ContinuousMap.mk X hX.continuous).comp u)
      (pathApplyL ⟨fun t ↦ fderiv ℝ X (v t),
        (hX.continuous_fderiv one_ne_zero).comp v.continuous⟩) v := by
  let F := fun u : C(K, E) ↦ (ContinuousMap.mk X hX.continuous).comp u
  let A := fun u : C(K, E) ↦ (ContinuousMap.mk (fderiv ℝ X)
    (hX.continuous_fderiv one_ne_zero)).comp u
  have hA : Continuous A := ContinuousMap.continuous_postcomp _
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := (Metric.continuousAt_iff.mp (hA.continuousAt (x := v))) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : C(K, E)) hδ] with z hz
  have hzδ : ‖z‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg z))).mpr
  intro t
  let q := fun s : ℝ ↦ X (v t + s • z t) - X (v t) - s • (fderiv ℝ X (v t) (z t))
  let q' := fun s : ℝ ↦ (fderiv ℝ X (v t + s • z t) - fderiv ℝ X (v t)) (z t)
  have hq : ∀ s, HasDerivAt q (q' s) s := by
    intro s
    have hi : HasDerivAt (fun r : ℝ ↦ v t + r • z t) (z t) s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const (z t)).const_add (v t)
    have hd := ((hX.differentiable one_ne_zero (v t + s • z t)).hasFDerivAt.comp_hasDerivAt
      s hi).sub_const (X (v t))
    have hl := (hasDerivAt_id s).smul_const (fderiv ℝ X (v t) (z t))
    have hh := hd.sub hl
    change HasDerivAt (fun r ↦ X (v t + r • z t) - X (v t) -
      r • (fderiv ℝ X (v t) (z t)))
      (fderiv ℝ X (v t + s • z t) (z t) - (1 : ℝ) • (fderiv ℝ X (v t) (z t))) s at hh
    simpa only [q, q', sub_apply, one_smul] using hh
  have hqbound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖q' s‖ ≤ ε * ‖z‖ := by
    intro s hs
    have hw : dist (v + s • z) v < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) hs.2.le).trans_lt hzδ
    have hd : ‖A (v + s • z) - A v‖ < ε := by
      simpa only [dist_eq_norm] using hb hw
    calc
      _ ≤ ‖fderiv ℝ X (v t + s • z t) - fderiv ℝ X (v t)‖ * ‖z t‖ :=
        (fderiv ℝ X (v t + s • z t) - fderiv ℝ X (v t)).le_opNorm _
      _ ≤ ‖A (v + s • z) - A v‖ * ‖z‖ :=
        mul_le_mul ((A (v + s • z) - A v).norm_coe_le_norm t) (z.norm_coe_le_norm t)
          (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hd.le (norm_nonneg z)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ ↦ (hq s).hasDerivWithinAt) hqbound 1 ⟨by norm_num, le_rfl⟩
  change ‖X (v t + z t) - X (v t) - fderiv ℝ X (v t) (z t)‖ ≤ ε * ‖z‖
  simpa only [q, one_smul, zero_smul, add_zero, sub_self, sub_zero,
    mul_one] using hh

/-- Superposition by a `C¹` map is `C¹` on Banach-valued paths over a compact space. -/
theorem contDiff_pathSuperposition [CompleteSpace E] (X : E → E) (hX : ContDiff ℝ 1 X) :
    ContDiff ℝ 1 (fun v : C(K, E) ↦ (ContinuousMap.mk X hX.continuous).comp v) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun v ↦ pathApplyL ⟨fun t ↦ fderiv ℝ X (v t),
    (hX.continuous_fderiv one_ne_zero).comp v.continuous⟩, ?_,
    pathSuperposition_hasFDerivAt X hX⟩
  exact (pathApplyCLM (K := K) (E := E)).continuous.comp (ContinuousMap.continuous_postcomp
    (ContinuousMap.mk (fderiv ℝ X) (hX.continuous_fderiv one_ne_zero)))

/-- The primitive from zero, acting on continuous paths on the symmetric time interval. -/
noncomputable def pathIntegral (τ : ℝ) (hτ : 0 ≤ τ) [CompleteSpace E] :
    C(Set.Icc (-τ) τ, E) →L[ℝ] C(Set.Icc (-τ) τ, E) := by
  let e := Set.projIcc (-τ) τ (by linarith : -τ ≤ τ)
  have hc (v : C(Set.Icc (-τ) τ, E)) : Continuous (fun s : ℝ ↦ v (e s)) :=
    v.continuous.comp continuous_projIcc
  let P := fun v : C(Set.Icc (-τ) τ, E) ↦
    (⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ), v (e s),
      (Differentiable.continuous (show Differentiable ℝ
        (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, v (e s)) from
        fun t ↦ ((hc v).integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt)).comp
          continuous_subtype_val⟩ : C(Set.Icc (-τ) τ, E))
  refine LinearMap.mkContinuous
    { toFun := P
      map_add' := fun u v ↦ by
        ext t
        change (∫ s in (0 : ℝ)..(t : ℝ), u (e s) + v (e s)) =
          (∫ s in (0 : ℝ)..(t : ℝ), u (e s)) + ∫ s in (0 : ℝ)..(t : ℝ), v (e s)
        exact intervalIntegral.integral_add ((hc u).intervalIntegrable _ _)
          ((hc v).intervalIntegrable _ _)
      map_smul' := fun r v ↦ by
        ext t
        change (∫ s in (0 : ℝ)..(t : ℝ), r • v (e s)) =
          r • ∫ s in (0 : ℝ)..(t : ℝ), v (e s)
        exact intervalIntegral.integral_smul r _ }
    τ ?_
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg hτ (norm_nonneg v))).mpr
  intro t
  calc
    _ ≤ ‖v‖ * |(t : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s _ ↦ v.norm_coe_le_norm (e s))
    _ ≤ _ := by
      rw [sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr t.2) (norm_nonneg v)

/-- The primitive operator has norm at most the time radius. -/
theorem norm_pathIntegral_le (τ : ℝ) (hτ : 0 ≤ τ) [CompleteSpace E] :
    ‖pathIntegral (E := E) τ hτ‖ ≤ τ := by
  apply (pathIntegral (E := E) τ hτ).opNorm_le_bound hτ
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg hτ (norm_nonneg v))).mpr
  intro t
  calc
    _ ≤ ‖v‖ * |(t : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s _ ↦ v.norm_coe_le_norm _)
    _ ≤ _ := by
      rw [sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr t.2) (norm_nonneg v)

/-- Evaluation of the primitive uses the continuous clamped extension of the path. -/
theorem pathIntegral_apply (τ : ℝ) (hτ : 0 ≤ τ) [CompleteSpace E]
    (v : C(Set.Icc (-τ) τ, E)) (t : Set.Icc (-τ) τ) :
    pathIntegral τ hτ v t = ∫ s in (0 : ℝ)..(t : ℝ),
      v (Set.projIcc (-τ) τ (by linarith : -τ ≤ τ) s) := rfl

/-- The Volterra operator integrates a continuous operator field applied to a path. -/
noncomputable def pathVolterra (τ : ℝ) (hτ : 0 ≤ τ) [CompleteSpace E]
    (A : C(Set.Icc (-τ) τ, E →L[ℝ] E)) :
    C(Set.Icc (-τ) τ, E) →L[ℝ] C(Set.Icc (-τ) τ, E) :=
  (pathIntegral τ hτ).comp (pathApplyL A)

private theorem pathVolterra_pow_apply_bound (τ : ℝ) (hτ : 0 ≤ τ) [CompleteSpace E]
    (A : C(Set.Icc (-τ) τ, E →L[ℝ] E)) (n : ℕ)
    (v : C(Set.Icc (-τ) τ, E)) (t : Set.Icc (-τ) τ) :
    ‖((pathVolterra τ hτ A) ^ n) v t‖ ≤
      (‖A‖ ^ n / (n.factorial : ℝ)) * |(t : ℝ)| ^ n * ‖v‖ := by
  induction n generalizing t with
  | zero => simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      one_apply_eq_self] using v.norm_coe_le_norm t
  | succ n ih =>
    let e := Set.projIcc (-τ) τ (by linarith : -τ ≤ τ)
    let g := fun s : ℝ ↦ (‖A‖ ^ (n + 1) / (n.factorial : ℝ)) * |s| ^ n * ‖v‖
    have hg : Continuous g := by fun_prop
    have hs (s : ℝ) (hs : s ∈ Set.uIoc (0 : ℝ) (t : ℝ)) :
        ‖A (e s) (((pathVolterra τ hτ A) ^ n) v (e s))‖ ≤ g s := by
      have hsI : s ∈ Set.Icc (-τ) τ := by
        have hh := Set.uIoc_subset_uIcc hs
        exact (Set.uIcc_subset_Icc ⟨by linarith, hτ⟩ t.2) hh
      have he : (e s : ℝ) = s := congrArg Subtype.val (Set.projIcc_of_mem _ hsI)
      calc
        _ ≤ ‖A (e s)‖ * ‖((pathVolterra τ hτ A) ^ n) v (e s)‖ :=
          (A (e s)).le_opNorm _
        _ ≤ ‖A‖ * ((‖A‖ ^ n / (n.factorial : ℝ)) * |(e s : ℝ)| ^ n * ‖v‖) :=
          mul_le_mul (A.norm_coe_le_norm _) (ih _) (norm_nonneg _) (norm_nonneg A)
        _ = g s := by dsimp [g]; rw [he, pow_succ]; ring
    rw [pow_succ', mul_apply_eq_comp]
    change ‖∫ s in (0 : ℝ)..(t : ℝ),
      A (e s) (((pathVolterra τ hτ A) ^ n) v (e s))‖ ≤ _
    calc
      _ ≤ ∫ s in Set.uIoc (0 : ℝ) (t : ℝ), g s := by
        rw [intervalIntegral.norm_integral_eq_norm_integral_uIoc]
        exact MeasureTheory.norm_integral_le_of_norm_le
          (hg.intervalIntegrable _ _).def' (ae_restrict_mem measurableSet_uIoc |>.mono hs)
      _ = (‖A‖ ^ (n + 1) / (n.factorial : ℝ)) *
          (|(t : ℝ)| ^ (n + 1) / (n + 1 : ℝ)) * ‖v‖ := by
        have hi := integral_pow_abs_sub_uIoc (a := (0 : ℝ)) (b := (t : ℝ)) (n := n)
        simp only [sub_zero] at hi
        simp only [g, integral_mul_const, integral_const_mul, hi]
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp

/-- Powers of a Volterra operator satisfy the factorial bound in the uniform norm. -/
theorem norm_pathVolterra_pow_le (τ : ℝ) (hτ : 0 ≤ τ) [CompleteSpace E]
    (A : C(Set.Icc (-τ) τ, E →L[ℝ] E)) (n : ℕ) :
    ‖(pathVolterra τ hτ A) ^ n‖ ≤ (‖A‖ * τ) ^ n / (n.factorial : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  calc
    _ ≤ (‖A‖ ^ n / (n.factorial : ℝ)) * |(t : ℝ)| ^ n * ‖v‖ :=
      pathVolterra_pow_apply_bound τ hτ A n v t
    _ ≤ (‖A‖ ^ n / (n.factorial : ℝ)) * τ ^ n * ‖v‖ := by
      gcongr
      exact abs_le.mpr t.2
    _ = _ := by rw [mul_pow]; ring

/-- The linearized path equation is invertible on every compact time interval. -/
theorem pathVolterra_isInvertible (τ : ℝ) (hτ : 0 ≤ τ) [CompleteSpace E]
    (A : C(Set.Icc (-τ) τ, E →L[ℝ] E)) :
    (ContinuousLinearMap.id ℝ _ - pathVolterra τ hτ A).IsInvertible := by
  have : IsTopologicalRing
      (C(Set.Icc (-τ) τ, E) →L[ℝ] C(Set.Icc (-τ) τ, E)) :=
    { continuous_mul := continuous_fst.clm_comp continuous_snd }
  let V := pathVolterra τ hτ A
  have hs : Summable (fun n : ℕ ↦ V ^ n) := by
    apply Summable.of_norm_bounded (f := fun n : ℕ ↦ V ^ n)
      (Real.summable_pow_div_factorial (‖A‖ * τ))
    intro n
    exact norm_pathVolterra_pow_le τ hτ A n
  let u : (C(Set.Icc (-τ) τ, E) →L[ℝ] C(Set.Icc (-τ) τ, E))ˣ :=
    ⟨1 - V, ∑' n : ℕ, V ^ n, hs.one_sub_mul_tsum_pow, hs.tsum_pow_mul_one_sub⟩
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ _ u, rfl⟩

/-- A continuous family solving the path integral equation depends `C¹` on its datum. -/
theorem contDiff_pathSolution (τ : ℝ) (hτ : 0 ≤ τ) [CompleteSpace E]
    (X : E → E) (hX : ContDiff ℝ 1 X)
    (P : E → C(Set.Icc (-τ) τ, E)) (hP : Continuous P)
    (hPeq : ∀ b, P b = ContinuousMap.const _ b +
      pathIntegral τ hτ ((ContinuousMap.mk X hX.continuous).comp (P b))) :
    ContDiff ℝ 1 P := by
  let B := C(Set.Icc (-τ) τ, E)
  let C : E →L[ℝ] B := ContinuousLinearMap.const ℝ _
  let J : B →L[ℝ] B := pathIntegral τ hτ
  let F : B → B := fun v ↦ (ContinuousMap.mk X hX.continuous).comp v
  let A := fun v : B ↦ (⟨fun t ↦ fderiv ℝ X (v t),
    (hX.continuous_fderiv one_ne_zero).comp v.continuous⟩ : C(Set.Icc (-τ) τ, E →L[ℝ] E))
  let G := fun q : E × B ↦ q.2 - C q.1 - J (F q.2)
  have hG : ContDiff ℝ 1 G := contDiff_snd.sub (C.contDiff.comp contDiff_fst) |>.sub
    (J.contDiff.comp ((contDiff_pathSuperposition X hX).comp contDiff_snd))
  have hG0 (b : E) : G (b, P b) = 0 := by
    change P b - ContinuousMap.const _ b - J (F (P b)) = 0
    rw [sub_sub, sub_eq_zero]
    exact hPeq b
  have hDG (q : E × B) : HasFDerivAt G
      (ContinuousLinearMap.snd ℝ E B - C.comp (ContinuousLinearMap.fst ℝ E B) -
        J.comp ((pathApplyL (A q.2)).comp (ContinuousLinearMap.snd ℝ E B))) q :=
    hasFDerivAt_snd.sub (C.hasFDerivAt.comp q hasFDerivAt_fst) |>.sub
      (J.hasFDerivAt.comp q ((pathSuperposition_hasFDerivAt X hX q.2).comp q
        hasFDerivAt_snd))
  apply contDiff_iff_contDiffAt.mpr
  intro a
  have hi : (fderiv ℝ G (a, P a) ∘L ContinuousLinearMap.inr ℝ E B).IsInvertible := by
    have he : fderiv ℝ G (a, P a) ∘L ContinuousLinearMap.inr ℝ E B =
        ContinuousLinearMap.id ℝ B - pathVolterra τ hτ (A (P a)) := by
      rw [(hDG (a, P a)).fderiv]
      ext v t
      change v t - (C 0) t - (J (pathApplyL (A (P a)) v)) t =
        v t - (J (pathApplyL (A (P a)) v)) t
      rw [map_zero, ContinuousMap.zero_apply, sub_zero]
    rw [he]
    exact pathVolterra_isInvertible τ hτ _
  let cdf := hG.contDiffAt (x := (a, P a))
  have hnear := cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero hi
  have hpair : Tendsto (fun b ↦ (b, P b)) (𝓝 a) (𝓝 (a, P a)) :=
    continuousAt_id.prodMk hP.continuousAt
  have heq : P =ᶠ[𝓝 a] cdf.implicitFunction one_ne_zero hi := by
    filter_upwards [hpair.eventually hnear] with b hb
    exact (hb.mp ((hG0 b).trans (hG0 a).symm)).symm
  exact (cdf.contDiffAt_implicitFunction one_ne_zero hi).congr_of_eventuallyEq heq

end InfiniteVolume

end
