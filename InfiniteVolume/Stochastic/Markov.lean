/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Modified for the NLSInfiniteVolume project (2026): adapted from RegularityStructures
(commit 280380b), files GlobalPhi43/Markov/Samples.lean, GlobalPhi43/Markov/Feller.lean;
see THIRD_PARTY/RegularityStructures/RECORD.md.
-/
module

public import InfiniteVolume.Stochastic.SolutionMap
public import InfiniteVolume.Probability.ConditionalMarkov

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import InfiniteVolume.Stochastic.NoiseWindow

/-!
# Markov kernels for the stochastic heat equation

Transition laws, the Feller property, conditional expectations, and Chapman–Kolmogorov
for the solution map (Proposition S6.3).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- `P^M_t(φ, ·) = 𝔷_M({z : Ψ_M(φ, z)(t) ∈ ·})` on `C_{per,M}`, `δ_φ` otherwise (Prop. S6.3). -/
def sheKernelFun (p M t : ℝ) (φ : C(ℝ, ℂ)) : Measure C(ℝ, ℂ) :=
  (linLaw M).map fun z ↦ timeSlice t (shePsiExt p M φ z)

/-- The Markov kernel `P^M_t` (Prop. S6.3); junk `0` if `sheKernelFun` were not measurable
(it is, `sheKernel_spec`). -/
def sheKernel (p M t : ℝ) : Kernel C(ℝ, ℂ) C(ℝ, ℂ) := by
  classical
  exact if h : Measurable (sheKernelFun p M t) then ⟨sheKernelFun p M t, h⟩ else 0

/-- The path law `(Ψ_M)_*(ρ ⊗ 𝔷_M)` of the solution with datum law `ρ` (Prop. S6.3(d)). -/
def shePathLaw (p M : ℝ) (ρ : Measure C(ℝ, ℂ)) : Measure C(ℝ × ℝ, ℂ) :=
  (ρ.prod (linLaw M)).map fun q ↦ shePsiExt p M q.1 q.2

private theorem continuous_timeSlice (t : ℝ) : Continuous (timeSlice t) :=
  ContinuousMap.continuous_precomp ⟨fun x : ℝ => (t, x), by fun_prop⟩

private theorem measurable_linearObject_ambient {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M : ℝ) (hM : 0 < M) : Measurable (linearObject M W) :=
  (hW.measurable_linearObject M hM).1.mono (hW.windowSigma_le _) le_rfl

private theorem linLaw_probability (M : ℝ) (hM : 0 < M) : IsProbabilityMeasure (linLaw M) := by
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff (measurable_linearObject_ambient
    isIsonormalPair_stdNoise M hM).aemeasurable).mpr inferInstance

private theorem closed_perSet (M : ℝ) : IsClosed (perSet M) := by
  simpa only [perSet, Function.Periodic, Set.ofPred_forall] using
    (isClosed_iInter fun x : ℝ => isClosed_eq
      (continuous_eval_const (x + 2 * Real.pi * M)) (continuous_eval_const x))

private theorem closed_linSpace (M : ℝ) : IsClosed (linSpace M) := by
  have hc : IsClosed {z : C(ℝ × ℝ, ℂ) | ∀ t x, z (t, x) = z (max t 0, x)} := by
    simpa only [Set.ofPred_forall] using
      (isClosed_iInter fun t : ℝ => isClosed_iInter fun x : ℝ =>
        isClosed_eq (continuous_eval_const (t, x)) (continuous_eval_const (max t 0, x)))
  have hp : IsClosed {z : C(ℝ × ℝ, ℂ) |
      ∀ t x, z (t, x + 2 * Real.pi * M) = z (t, x)} := by
    simpa only [Set.ofPred_forall] using
      (isClosed_iInter fun t : ℝ => isClosed_iInter fun x : ℝ => isClosed_eq
        (continuous_eval_const (t, x + 2 * Real.pi * M)) (continuous_eval_const (t, x)))
  have hz : IsClosed {z : C(ℝ × ℝ, ℂ) | ∀ x, z (0, x) = 0} := by
    simpa only [Set.ofPred_forall] using
      (isClosed_iInter fun x : ℝ => isClosed_eq (continuous_eval_const (0, x)) continuous_const)
  exact hc.inter (hp.inter hz)

private theorem linLaw_ae (M : ℝ) (hM : 0 < M) : ∀ᵐ z ∂linLaw M, z ∈ linSpace M := by
  unfold linLaw
  apply (ae_map_iff (measurable_linearObject_ambient
    isIsonormalPair_stdNoise M hM).aemeasurable (closed_linSpace M).measurableSet).mpr
  exact ae_of_all _ (linearObject_mem_linSpace M stdNoise)

private theorem measurable_sample (p M t : ℝ) (hp : 1 < p) (hM : 0 < M) :
    Measurable (fun q : C(ℝ, ℂ) × C(ℝ × ℝ, ℂ) => timeSlice t (shePsiExt p M q.1 q.2)) :=
  (continuous_timeSlice t).measurable.comp (measurable_shePsiExt p M hp hM)

private theorem measurable_sheKernelFun (p M t : ℝ) (hp : 1 < p) (hM : 0 < M) :
    Measurable (sheKernelFun p M t) := by
  let : IsProbabilityMeasure (linLaw M) := linLaw_probability M hM
  apply Measure.measurable_measure.mpr
  intro A hA
  have hm := measurable_sample p M t hp hM
  have he (φ : C(ℝ, ℂ)) : sheKernelFun p M t φ A =
      linLaw M (Prod.mk φ ⁻¹' (fun q => timeSlice t (shePsiExt p M q.1 q.2)) ⁻¹' A) :=
    Measure.map_apply (hm.comp measurable_prodMk_left) hA
  simp_rw [he]
  exact measurable_measure_prodMk_left (hm hA)

private theorem sheKernel_eq_fun (p M t : ℝ) (hp : 1 < p) (hM : 0 < M) (φ : C(ℝ, ℂ)) :
    sheKernel p M t φ = sheKernelFun p M t φ := by
  unfold sheKernel
  rw [dite_eq_left (measurable_sheKernelFun p M t hp hM)]
  rfl

private theorem sheKernel_markov (p M t : ℝ) (hp : 1 < p) (hM : 0 < M) :
    IsMarkovKernel (sheKernel p M t) := by
  let : IsProbabilityMeasure (linLaw M) := linLaw_probability M hM
  constructor
  intro φ
  rw [sheKernel_eq_fun p M t hp hM φ]
  exact (Measure.isProbabilityMeasure_map_iff ((measurable_sample p M t hp hM).comp
    measurable_prodMk_left).aemeasurable).mpr inferInstance

private theorem sample_zero (p M : ℝ) (hp : 1 < p) (hM : 0 < M) (φ : C(ℝ, ℂ))
    (z : C(ℝ × ℝ, ℂ)) (hz : z ∈ linSpace M) : timeSlice 0 (shePsiExt p M φ z) = φ := by
  by_cases hφ : φ ∈ perSet M
  · rw [shePsiExt, ite_eq_left ⟨hφ, hz⟩]
    exact (shePsi_spec p M hp hM φ hφ z hz).2.1
  · simp only [shePsiExt, hφ, false_and, ↓reduceIte]
    ext x
    rfl

private theorem kernel_zero (p M : ℝ) (hp : 1 < p) (hM : 0 < M) (φ : C(ℝ, ℂ)) :
    sheKernel p M 0 φ = Measure.dirac φ := by
  let : IsProbabilityMeasure (linLaw M) := linLaw_probability M hM
  rw [sheKernel_eq_fun p M 0 hp hM φ, sheKernelFun]
  have he : (fun z => timeSlice 0 (shePsiExt p M φ z)) =ᵐ[linLaw M] fun _ => φ :=
    (linLaw_ae M hM).mono fun z hz => sample_zero p M hp hM φ z hz
  rw [Measure.map_congr he]
  simp only [Measure.map_const, measure_univ, one_smul]

private theorem kernel_concentrated (p M t : ℝ) (hp : 1 < p) (hM : 0 < M)
    (φ : C(ℝ, ℂ)) (hφ : φ ∈ perSet M) : sheKernel p M t φ (perSet M)ᶜ = 0 := by
  have hmφ : Measurable (fun z => timeSlice t (shePsiExt p M φ z)) :=
    (measurable_sample p M t hp hM).comp measurable_prodMk_left
  rw [sheKernel_eq_fun p M t hp hM φ, sheKernelFun,
    Measure.map_apply hmφ (closed_perSet M).measurableSet.compl]
  have hm : ∀ᵐ z ∂linLaw M, timeSlice t (shePsiExt p M φ z) ∈ perSet M := by
    filter_upwards [linLaw_ae M hM] with z hz
    rw [shePsiExt, ite_eq_left ⟨hφ, hz⟩]
    exact fun x => (shePsi_spec p M hp hM φ hφ z hz).1.2 t x
  exact ae_iff.mp hm

private theorem continuous_sample_expectation {A Ω E : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {F : A → Ω → E}
    (hm : ∀ a, Measurable (F a)) (hc : ∀ᵐ ω ∂P, Continuous (fun a => F a ω))
    (f : E →ᵇ ℝ) : Continuous (fun a => ∫ ω, f (F a ω) ∂P) := by
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro a
    exact (f.continuous.measurable.comp (hm a)).aestronglyMeasurable
  · intro a
    exact Eventually.of_forall fun ω => f.norm_coe_le_norm (F a ω)
  · exact integrable_const _
  · filter_upwards [hc] with ω hω
    exact f.continuous.comp hω

private theorem kernel_feller (p M t : ℝ) (hp : 1 < p) (hM : 0 < M)
    (f : C(ℝ, ℂ) →ᵇ ℝ) :
    ContinuousOn (fun φ => ∫ y, f y ∂sheKernel p M t φ) (perSet M) := by
  let : IsProbabilityMeasure (linLaw M) := linLaw_probability M hM
  have hc : ∀ᵐ z ∂linLaw M, Continuous (fun φ : perSet M =>
      timeSlice t (shePsiExt p M φ.1 z)) := by
    filter_upwards [linLaw_ae M hM] with z hz
    have hψ : Continuous (fun φ : perSet M => shePsi p φ.1 z) :=
      (continuousOn_shePsi p M hp hM).comp_continuous (f := fun φ : perSet M ↦ (φ.1, z))
        (continuous_subtype_val.prodMk continuous_const) (fun φ => ⟨φ.2, hz⟩)
    apply (continuous_timeSlice t).comp (hψ.congr ?_)
    intro φ
    rw [shePsiExt, ite_eq_left ⟨φ.2, hz⟩]
  have hh := continuous_sample_expectation (P := linLaw M)
    (F := fun (φ : perSet M) z => timeSlice t (shePsiExt p M φ.1 z))
    (fun φ => (measurable_sample p M t hp hM).comp measurable_prodMk_left) hc f
  rw [continuousOn_iff_continuous_domRestrict]
  convert hh using 1
  funext φ
  dsimp only [Set.domRestrict]
  rw [sheKernel_eq_fun p M t hp hM φ, sheKernelFun]
  exact integral_map ((measurable_sample p M t hp hM).comp
    measurable_prodMk_left).aemeasurable f.continuous.aestronglyMeasurable

/-- Prop. S6.3(a): `P^M_t` is a Markov kernel concentrated on `C_{per,M}`, `P^M_0 = δ`, Feller. -/
theorem sheKernel_spec (p M t : ℝ) (hp : 1 < p) (hM : 0 < M) (ht : 0 ≤ t) :
    (∀ φ, sheKernel p M t φ = sheKernelFun p M t φ) ∧ IsMarkovKernel (sheKernel p M t) ∧
      (∀ φ, sheKernel p M 0 φ = Measure.dirac φ) ∧
      (∀ φ ∈ perSet M, sheKernel p M t φ (perSet M)ᶜ = 0) ∧
      ∀ f : C(ℝ, ℂ) →ᵇ ℝ, ContinuousOn (fun φ ↦ ∫ y, f y ∂sheKernel p M t φ) (perSet M) := by
  have _ := ht
  exact ⟨sheKernel_eq_fun p M t hp hM, sheKernel_markov p M t hp hM,
    kernel_zero p M hp hM, kernel_concentrated p M t hp hM, kernel_feller p M t hp hM⟩

/-- Prop. S6.3(e): `P^M_t(φ, ·) = Law(Ψ_M(φ, z_M[W'])(t))` for every isonormal pair `W'`. -/
theorem IsIsonormalPair.map_timeSlice_shePsiExt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (p M t : ℝ) (hp : 1 < p)
    (hM : 0 < M) (ht : 0 ≤ t) (φ : C(ℝ, ℂ)) :
    P.map (fun ω ↦ timeSlice t (shePsiExt p M φ (linearObject M W ω))) = sheKernel p M t φ := by
  have _ := ht
  have hm : Measurable (fun z => timeSlice t (shePsiExt p M φ z)) :=
    (measurable_sample p M t hp hM).comp measurable_prodMk_left
  rw [sheKernel_eq_fun p M t hp hM φ, sheKernelFun, ← hW.map_linearObject M hM,
    Measure.map_map hm (measurable_linearObject_ambient hW M hM)]
  rfl

/-- Prop. S6.3(c): `Law(ψ(t)) = Law(Φ) P^M_t`. -/
theorem map_timeSlice_shePathLaw (p M t : ℝ) (hp : 1 < p) (hM : 0 < M) (ht : 0 ≤ t)
    (ρ : Measure C(ℝ, ℂ)) [IsProbabilityMeasure ρ] :
    (shePathLaw p M ρ).map (timeSlice t) = ρ.bind (sheKernel p M t) := by
  have _ := ht
  let : IsProbabilityMeasure (linLaw M) := linLaw_probability M hM
  rw [shePathLaw, Measure.map_map (continuous_timeSlice t).measurable
    (measurable_shePsiExt p M hp hM)]
  ext A hA
  change ((ρ.prod (linLaw M)).map (fun q => timeSlice t (shePsiExt p M q.1 q.2))) A = _
  rw [Measure.map_apply (measurable_sample p M t hp hM) hA,
    Measure.bind_apply hA (sheKernel p M t).measurable.aemeasurable,
    Measure.prod_apply ((measurable_sample p M t hp hM) hA)]
  apply lintegral_congr
  intro φ
  rw [sheKernel_eq_fun p M t hp hM φ, sheKernelFun]
  exact (Measure.map_apply ((measurable_sample p M t hp hM).comp
    measurable_prodMk_left) hA).symm

/-- Prop. S6.3(d) (and Cor. S6.5(c), realization independence): `Law(ψ) = (Ψ_M)_*(Law Φ ⊗ 𝔷_M)`. -/
theorem IsIsonormalPair.map_sheSol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (p M : ℝ) (hp : 1 < p)
    (hM : 0 < M) (Φ : Ω → C(ℝ, ℂ)) (hΦ : Measurable Φ)
    (hind : Indep (MeasurableSpace.comap Φ inferInstance) (windowSigma P W (Set.Ioi 0)) P) :
    P.map (sheSol p M W Φ) = shePathLaw p M (P.map Φ) := by
  let : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hz := measurable_linearObject_ambient hW M hM
  have hi : IndepFun Φ (linearObject M W) P :=
    indep_of_indep_of_le_right hind (hW.measurable_linearObject M hM).1.comap_le
  have hprod := hi.map_prod_eq_prod_map_map hΦ.aemeasurable hz.aemeasurable
  rw [hW.map_linearObject M hM] at hprod
  rw [shePathLaw, ← hprod, Measure.map_map (measurable_shePsiExt p M hp hM) (hΦ.prodMk hz)]
  rfl

private theorem measurable_slice_past {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (p M s : ℝ) (hp : 1 < p) (hM : 0 < M) (hs : 0 ≤ s)
    (Φ : Ω → C(ℝ, ℂ)) (hΦ : Measurable Φ) :
    Measurable[pastSigma P W Φ s] (fun ω => timeSlice s (sheSol p M W Φ ω)) := by
  have hh := (continuous_timeSlice s).measurable.comp
    (hW.measurable_timeStop_sheSol p M s hp hM hs Φ hΦ)
  have heq : (fun ω => timeSlice s (timeStop s (sheSol p M W Φ ω))) =
      fun ω => timeSlice s (sheSol p M W Φ ω) := by
    funext ω
    ext x
    change sheSol p M W Φ ω (min s s, x) = sheSol p M W Φ ω (s, x)
    rw [min_self]
  dsimp only [Function.comp_def] at hh
  rw [heq] at hh
  exact hh

private theorem restart_slice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (p M s t : ℝ) (hp : 1 < p) (hM : 0 < M) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (Φ : Ω → C(ℝ, ℂ)) :
    (fun ω => timeSlice (s + t) (sheSol p M W Φ ω)) =ᵐ[P]
      fun ω => timeSlice t (shePsiExt p M (timeSlice s (sheSol p M W Φ ω))
        (linearObject M (shiftNoise s W) ω)) := by
  filter_upwards [hW.sheSol_restart p M s hp hM hs Φ] with ω he
  have hh := congrArg (timeSlice t) he
  have hshift : timeSlice t (stShift s 0 (sheSol p M W Φ ω)) =
      timeSlice (s + t) (sheSol p M W Φ ω) := by
    ext x
    change sheSol p M W Φ ω (s + max t 0, 0 + x) = sheSol p M W Φ ω (s + t, x)
    rw [max_eq_left ht, zero_add]
  rw [hshift] at hh
  exact hh

private theorem future_sample_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (p M s t : ℝ) (hp : 1 < p) (hM : 0 < M) (hs : 0 ≤ s) (φ : C(ℝ, ℂ)) :
    P.map (fun ω => timeSlice t (shePsiExt p M φ (linearObject M (shiftNoise s W) ω))) =
      sheKernel p M t φ := by
  have hz := (hW.zRestart_linearObject M s hM hs).2.1.mono (hW.windowSigma_le _) le_rfl
  have hmap := (hW.zRestart_linearObject M s hM hs).2.2
  have hm : Measurable (fun z => timeSlice t (shePsiExt p M φ z)) :=
    (measurable_sample p M t hp hM).comp measurable_prodMk_left
  rw [sheKernel_eq_fun p M t hp hM φ, sheKernelFun, ← hmap, Measure.map_map hm hz]
  rfl

/-- Prop. S6.3(b) (Markov property with respect to `ℱ_s`). -/
theorem IsIsonormalPair.condExp_sheSol {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (p M s t : ℝ) (hp : 1 < p)
    (hM : 0 < M) (hs : 0 ≤ s) (ht : 0 ≤ t) (Φ : Ω → C(ℝ, ℂ)) (hΦ : Measurable Φ)
    (hΦper : ∀ ω, Φ ω ∈ perSet M)
    (hind : Indep (MeasurableSpace.comap Φ inferInstance) (windowSigma P W (Set.Ioi 0)) P)
    (f : C(ℝ, ℂ) → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ y, |f y| ≤ C) :
    P[fun ω ↦ f (timeSlice (s + t) (sheSol p M W Φ ω)) | pastSigma P W Φ s] =ᵐ[P]
      fun ω ↦ ∫ y, f y ∂sheKernel p M t (timeSlice s (sheSol p M W Φ ω)) := by
  have _ := hΦper
  let : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let F : C(ℝ, ℂ) × Ω → C(ℝ, ℂ) :=
    fun q => timeSlice t (shePsiExt p M q.1 (linearObject M (shiftNoise s W) q.2))
  have hz : Measurable[windowSigma P W (Ioi s)] (linearObject M (shiftNoise s W)) :=
    (hW.zRestart_linearObject M s hM hs).2.1
  have hF : @Measurable (C(ℝ, ℂ) × Ω) C(ℝ, ℂ)
      ((inferInstance : MeasurableSpace C(ℝ, ℂ)).prod (windowSigma P W (Ioi s)))
      inferInstance F :=
    (measurable_sample p M t hp hM).comp (measurable_fst.prodMk (hz.comp measurable_snd))
  exact conditional_markov_from_restart P (hW.pastSigma_le Φ hΦ s) (hW.windowSigma_le _)
    (hW.indep_comap_sup_windowSigma Φ hΦ hind s hs)
    (measurable_slice_past hW p M s hp hM hs Φ hΦ) hF (sheKernel p M t)
    (future_sample_law hW p M s t hp hM hs) (restart_slice hW p M s t hp hM hs ht Φ) hf hb

private theorem map_future_slice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (p M s t : ℝ) (hp : 1 < p) (hM : 0 < M) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (Φ : Ω → C(ℝ, ℂ)) (hΦ : Measurable Φ)
    (hind : Indep (MeasurableSpace.comap Φ inferInstance) (windowSigma P W (Ioi 0)) P) :
    P.map (fun ω => timeSlice (s + t) (sheSol p M W Φ ω)) =
      (P.map (fun ω => timeSlice s (sheSol p M W Φ ω))).bind (sheKernel p M t) := by
  let : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let X := fun ω => timeSlice s (sheSol p M W Φ ω)
  let Z := linearObject M (shiftNoise s W)
  have hXp : Measurable[pastSigma P W Φ s] X := measurable_slice_past hW p M s hp hM hs Φ hΦ
  have hX : Measurable X := hXp.mono (hW.pastSigma_le Φ hΦ s) le_rfl
  have hZp : Measurable[windowSigma P W (Ioi s)] Z :=
    (hW.zRestart_linearObject M s hM hs).2.1
  have hZ : Measurable Z := hZp.mono (hW.windowSigma_le _) le_rfl
  have hi : IndepFun X Z P := indep_of_indep_of_le
    (hW.indep_comap_sup_windowSigma Φ hΦ hind s hs) hXp.comap_le hZp.comap_le
  have hprod := hi.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable
  have hZmap : P.map Z = linLaw M := (hW.zRestart_linearObject M s hM hs).2.2
  rw [hZmap] at hprod
  let : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  calc
    _ = P.map (fun ω => timeSlice t (shePsiExt p M (X ω) (Z ω))) :=
      Measure.map_congr (restart_slice hW p M s t hp hM hs ht Φ)
    _ = ((P.map X).prod (linLaw M)).map
        (fun q => timeSlice t (shePsiExt p M q.1 q.2)) := by
      rw [← hprod, Measure.map_map (measurable_sample p M t hp hM) (hX.prodMk hZ)]
      rfl
    _ = (shePathLaw p M (P.map X)).map (timeSlice t) := by
      rw [shePathLaw, Measure.map_map (continuous_timeSlice t).measurable
        (measurable_shePsiExt p M hp hM)]
      rfl
    _ = _ := map_timeSlice_shePathLaw p M t hp hM ht (P.map X)

/-- Prop. S6.3(c) (Chapman–Kolmogorov): `P^M_{s+t} = P^M_s P^M_t`. -/
theorem sheKernel_add (p M s t : ℝ) (hp : 1 < p) (hM : 0 < M) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    sheKernel p M (s + t) = sheKernel p M t ∘ₖ sheKernel p M s := by
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  apply Kernel.ext
  intro φ
  have hind : Indep (MeasurableSpace.comap (fun _ : NoiseSpace => φ) inferInstance)
      (windowSigma noiseP stdNoise (Ioi 0)) noiseP := by
    rw [MeasurableSpace.comap_const]
    exact indep_bot_left _
  have hh := map_future_slice isIsonormalPair_stdNoise p M s t hp hM hs ht
    (fun _ => φ) measurable_const hind
  change noiseP.map (fun ω => timeSlice (s + t) (shePsiExt p M φ (linearObject M stdNoise ω))) =
    (noiseP.map (fun ω => timeSlice s (shePsiExt p M φ (linearObject M stdNoise ω)))).bind
      (sheKernel p M t) at hh
  rw [isIsonormalPair_stdNoise.map_timeSlice_shePsiExt p M (s + t) hp hM (add_nonneg hs ht) φ,
    isIsonormalPair_stdNoise.map_timeSlice_shePsiExt p M s hp hM hs φ] at hh
  exact hh.trans (Kernel.comp_apply _ _ φ).symm

end InfiniteVolume.Stochastic
