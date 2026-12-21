module

public import InfiniteVolume.ODE.GlobalFlow
public import InfiniteVolume.ODE.PathSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Differentiability of the global ODE flow

The implicit function theorem on continuous paths gives `C¹` dependence on the initial datum.
Factorial estimates make the linearized Volterra equation invertible on each compact time interval.
Differentiating the integral identity and applying the fundamental theorem of calculus gives the
variational equation in operator norm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [hfin : FiniteDimensional ℝ E]

/-- The superposition operator `v ↦ X ∘ v` on `C([a, b], E)` is `C¹` for a `C¹` field. -/
theorem contDiff_superposition (X : E → E) (hX : ContDiff ℝ 1 X) (a b : ℝ) :
    ContDiff ℝ 1 fun v : C(Set.Icc a b, E) ↦ (ContinuousMap.mk X hX.continuous).comp v := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact contDiff_pathSuperposition X hX

private noncomputable def flowPath (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (τ : ℝ) (b : E) :
    C(Set.Icc (-τ) τ, E) :=
  ⟨fun t ↦ odeFlow X t b, (continuous_odeFlow X hX M hM hMX hMc).comp
    (continuous_subtype_val.prodMk continuous_const)⟩

private theorem continuous_flowPath (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (τ : ℝ) :
    Continuous (flowPath X hX M hM hMX hMc τ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_odeFlow X hX M hM hMX hMc).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)

private theorem flowPath_integral_eq (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (τ : ℝ) (hτ : 0 ≤ τ) (b : E) :
    flowPath X hX M hM hMX hMc τ b = ContinuousMap.const _ b +
      pathIntegral τ hτ ((ContinuousMap.mk X hX.continuous).comp
        (flowPath X hX M hM hMX hMc τ b)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hs := odeFlow_spec X hX M hM hMX hMc b
  have hc : Continuous (fun s : ℝ ↦ X (odeFlow X s b)) :=
    hX.continuous.comp (continuous_iff_continuousAt.mpr fun s ↦ (hs.2 s).continuousAt)
  ext t
  change odeFlow X (t : ℝ) b = b + ∫ s in (0 : ℝ)..(t : ℝ),
    X (odeFlow X (Set.projIcc (-τ) τ (by linarith : -τ ≤ τ) s) b)
  have hi : (∫ s in (0 : ℝ)..(t : ℝ),
      X (odeFlow X (Set.projIcc (-τ) τ (by linarith : -τ ≤ τ) s) b)) =
      odeFlow X (t : ℝ) b - b := by
    calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ), X (odeFlow X s b) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hm : s ∈ Set.Icc (-τ) τ :=
          Set.uIcc_subset_Icc ⟨by linarith, hτ⟩ t.2 hs
        change X (odeFlow X (Set.projIcc (-τ) τ (by linarith : -τ ≤ τ) s) b) =
          X (odeFlow X s b)
        rw [Set.projIcc_of_mem _ hm]
      _ = _ := by
        simpa only [hs.1] using intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (0 : ℝ)) (b := (t : ℝ)) (fun s _ ↦ hs.2 s) (hc.intervalIntegrable _ _)
  rw [hi]
  abel

private theorem contDiff_flowPath (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (τ : ℝ) (hτ : 0 ≤ τ) :
    ContDiff ℝ 1 (flowPath X hX M hM hMX hMc τ) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact contDiff_pathSolution τ hτ X hX _ (continuous_flowPath X hX M hM hMX hMc τ)
    (flowPath_integral_eq X hX M hM hMX hMc τ hτ)

private theorem contDiff_flow_aux (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (t : ℝ) :
    ContDiff ℝ 1 (odeFlow X t) := by
  let τ := |t|
  let s : Set.Icc (-τ) τ := ⟨t, abs_le.mp (le_refl |t|)⟩
  exact (ContinuousMap.evalCLM ℝ s).contDiff.comp
    (contDiff_flowPath X hX M hM hMX hMc τ (abs_nonneg t))

private theorem flowPath_variation (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (τ : ℝ) (hτ : 0 ≤ τ) (a : E) :
    ∃ W : C(Set.Icc (-τ) τ, E →L[ℝ] E),
      (∀ t : Set.Icc (-τ) τ, HasFDerivAt (odeFlow X (t : ℝ)) (W t) a) ∧
      ∀ t, W t = ContinuousLinearMap.id ℝ E + ∫ s in (0 : ℝ)..(t : ℝ),
        (fderiv ℝ X (odeFlow X (Set.projIcc (-τ) τ (by linarith : -τ ≤ τ) s) a)).comp
          (W (Set.projIcc (-τ) τ (by linarith : -τ ≤ τ) s)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B := C(Set.Icc (-τ) τ, E)
  let P : E → B := flowPath X hX M hM hMX hMc τ
  let J : B →L[ℝ] B := pathIntegral τ hτ
  let C : E →L[ℝ] B := ContinuousLinearMap.const ℝ _
  let A : C(Set.Icc (-τ) τ, E →L[ℝ] E) :=
    ⟨fun t ↦ fderiv ℝ X (P a t), (hX.continuous_fderiv one_ne_zero).comp (P a).continuous⟩
  let V := fderiv ℝ P a
  have hP : HasFDerivAt P V a :=
    ((contDiff_flowPath X hX M hM hMX hMc τ hτ).differentiable one_ne_zero a).hasFDerivAt
  have hR := C.hasFDerivAt.add
    (J.hasFDerivAt.comp a ((pathSuperposition_hasFDerivAt X hX (P a)).comp a hP))
  have hV : V = C + J.comp ((pathApplyL A).comp V) := by
    apply hP.unique
    exact hR.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (flowPath_integral_eq X hX M hM hMX hMc τ hτ))
  let W : C(Set.Icc (-τ) τ, E →L[ℝ] E) :=
    ⟨fun t ↦ (ContinuousMap.evalCLM ℝ t).comp V,
      continuous_clm_apply.mpr fun b ↦ (V b).continuous⟩
  have hW (t : Set.Icc (-τ) τ) : HasFDerivAt (odeFlow X (t : ℝ)) (W t) a := by
    exact (ContinuousMap.evalCLM ℝ t : B →L[ℝ] E).hasFDerivAt.comp a hP
  refine ⟨W, hW, fun t ↦ ?_⟩
  let e := Set.projIcc (-τ) τ (by linarith : -τ ≤ τ)
  have hc : Continuous (fun s : ℝ ↦ (A (e s)).comp (W (e s))) :=
    (A.continuous.comp continuous_projIcc).clm_comp (W.continuous.comp continuous_projIcc)
  ext b
  have hb := congrArg (fun T : E →L[ℝ] B ↦ T b t) hV
  change W t b = b + (∫ s in (0 : ℝ)..(t : ℝ), (A (e s)).comp (W (e s))) b
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _) b]
  exact hb

private theorem flow_fderiv_hasDerivAt (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (a : E) (t : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (odeFlow X s) a)
      ((fderiv ℝ X (odeFlow X t a)).comp (fderiv ℝ (odeFlow X t) a)) t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let τ := |t| + 1
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  obtain ⟨W, hW, hWeq⟩ := flowPath_variation X hX M hM hMX hMc τ hτ a
  let e := Set.projIcc (-τ) τ (by linarith : -τ ≤ τ)
  let A := fun s : ℝ ↦ (fderiv ℝ X (odeFlow X s a))
  have heq (s : ℝ) (hs : s ∈ Set.Icc (-τ) τ) : (e s : ℝ) = s :=
    congrArg Subtype.val (Set.projIcc_of_mem _ hs)
  have ht : t ∈ Set.Ioo (-τ) τ := by
    dsimp [τ]
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  have he : Continuous e := continuous_projIcc
  have hAt : Continuous (fun s : ℝ ↦ (A (e s)).comp (W (e s))) := by
    have hflow : Continuous (fun s : ℝ ↦ odeFlow X (e s) a) :=
      (continuous_odeFlow X hX M hM hMX hMc).comp
        ((continuous_subtype_val.comp he).prodMk continuous_const)
    exact ((hX.continuous_fderiv one_ne_zero).comp hflow).clm_comp
      (W.continuous.comp continuous_projIcc)
  let H := fun s : ℝ ↦ ContinuousLinearMap.id ℝ E +
    ∫ r in (0 : ℝ)..s, (A (e r)).comp (W (e r))
  have hH : HasDerivAt H ((A (e t)).comp (W (e t))) t :=
    (hAt.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  have hWf (s : ℝ) : W (e s) = fderiv ℝ (odeFlow X (e s)) a := (hW (e s)).fderiv.symm
  have hlocal : (fun s ↦ fderiv ℝ (odeFlow X s) a) =ᶠ[𝓝 t] H := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hsI := Set.Ioo_subset_Icc_self hs
    calc
      fderiv ℝ (odeFlow X s) a = W (e s) := by rw [hWf, heq s hsI]
      _ = H s := by
        have hh := hWeq (e s)
        change W (e s) = ContinuousLinearMap.id ℝ E +
          ∫ r in (0 : ℝ)..(e s : ℝ), (A (e r)).comp (W (e r)) at hh
        rw [heq s hsI] at hh
        exact hh
  have hc : (A (e t)).comp (W (e t)) =
      (fderiv ℝ X (odeFlow X t a)).comp (fderiv ℝ (odeFlow X t) a) := by
    rw [hWf, heq t (Set.Ioo_subset_Icc_self ht)]
  rw [hc] at hH
  exact hH.congr_of_eventuallyEq hlocal

/-- SF4(iv): differentiability of the flow in the initial datum and the variational equation
`Ḋ = DX(Ψ_s a) D`, `D(0) = I`. -/
theorem odeFlow_hasFDerivAt (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (a : E) :
    ∃ D : ℝ → E →L[ℝ] E, D 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ s, HasDerivAt D ((fderiv ℝ X (odeFlow X s a)).comp (D s)) s) ∧
      ∀ s, HasFDerivAt (odeFlow X s) (D s) a := by
  refine ⟨fun s ↦ fderiv ℝ (odeFlow X s) a, ?_,
    flow_fderiv_hasDerivAt X hX M hM hMX hMc a, fun s ↦ ?_⟩
  · have hzero : odeFlow X 0 = id := funext fun b ↦ (odeFlow_spec X hX M hM hMX hMc b).1
    change fderiv ℝ (odeFlow X 0) a = _
    rw [hzero, fderiv_id]
  · exact ((contDiff_flow_aux X hX M hM hMX hMc s).differentiable one_ne_zero a).hasFDerivAt

/-- SF4(iv): each `Ψ_t` is `C¹`. -/
theorem contDiff_odeFlow (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (t : ℝ) : ContDiff ℝ 1 (odeFlow X t) := by
  exact contDiff_flow_aux X hX M hM hMX hMc t

end InfiniteVolume

end
