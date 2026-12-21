module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Laws and convergence on path spaces
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume

private def restrictEval {T E : Type*} [TopologicalSpace T] [TopologicalSpace E]
    (D : Set T) (f : C(T, E)) : D → E := fun d => f d

private def evalCylinder {T E : Type*} [TopologicalSpace T] [TopologicalSpace E]
    [MeasurableSpace E] (D : Set T) : Set (Set C(T, E)) :=
  {s | ∃ u, MeasurableSet u ∧ s = (restrictEval D) ⁻¹' u}

private theorem isPiSystem_evalCylinder {T E : Type*} [TopologicalSpace T]
    [TopologicalSpace E] [MeasurableSpace E] (D : Set T) :
    IsPiSystem (evalCylinder (T := T) (E := E) D) := by
  rintro s ⟨u, hu, rfl⟩ t ⟨v, hv, rfl⟩ _
  exact ⟨u ∩ v, hu.inter hv, by simp only [preimage_inter]⟩

private theorem measure_eq_of_evalCylinder {T E : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] [SecondCountableTopology T] [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] (D : Set T)
    (ρ₁ ρ₂ : Measure C(T, E)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ρ₁.map (restrictEval D) = ρ₂.map (restrictEval D)) :
    ∀ s ∈ evalCylinder (T := T) (E := E) D, ρ₁ s = ρ₂ s := by
  intro s hs
  rcases hs with ⟨u, hu, rfl⟩
  have hmass := congrArg (fun μ : Measure (D → E) => μ u) h
  have hr : Measurable (restrictEval D : C(T, E) → D → E) :=
    measurable_pi_iff.mpr fun d => by
      simpa only [restrictEval, ContinuousMap.measurableSpace] using
        (ContinuousMap.measurable_eval (X := T) (Y := E) (d : T))
  rw [Measure.map_apply hr hu, Measure.map_apply hr hu] at hmass
  exact hmass

/-- SF5, SF-D: laws on `C(T, E)` are determined by the finite-dimensional distributions on a
countable dense set. -/
theorem measure_eq_of_map_restrict_eq {T E : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [SecondCountableTopology T] [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E]
    [BorelSpace E] (D : Set T) (hD : Dense D) (hDc : D.Countable) (ρ₁ ρ₂ : Measure C(T, E))
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ρ₁.map (fun f (d : D) ↦ f d) = ρ₂.map (fun f (d : D) ↦ f d)) :
    ρ₁ = ρ₂ := by
  classical
  let r : C(T, E) → D → E := restrictEval D
  let mD : MeasurableSpace C(T, E) := MeasurableSpace.comap r inferInstance
  have hr : @Measurable C(T, E) (D → E) ContinuousMap.measurableSpace inferInstance r := by
    exact (@measurable_pi_iff C(T, E) D (fun _ : D => E)
      ContinuousMap.measurableSpace (fun _ => inferInstance) r).2 fun d => by
      simpa only [r, restrictEval] using
        (ContinuousMap.measurable_eval (X := T) (Y := E) (d : T))
  have hEval : ∀ x : T, @Measurable C(T, E) E mD inferInstance (fun f => f x) := by
    intro x
    have _ := hDc
    have hx : x ∈ closure D := hD x
    have hne : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    obtain ⟨u, hu⟩ := @Filter.exists_seq_tendsto T (𝓝[D] x) inferInstance hne
    have hu' := tendsto_inf.1 hu
    obtain ⟨d₀, hd₀, _⟩ := hD.exists_mem_open isOpen_univ ⟨x, Set.mem_univ x⟩
    let ud : ℕ → D := fun n => if hn : u n ∈ D then ⟨u n, hn⟩ else ⟨d₀, hd₀⟩
    have huD : ∀ᶠ n in atTop, u n ∈ D :=
      hu'.2.eventually_mem (by simp)
    have huD' : Tendsto (fun n => (ud n : T)) atTop (𝓝 x) := by
      apply hu'.1.congr'
      filter_upwards [huD] with n hn
      simp [ud, hn]
    have hrD : @Measurable C(T, E) (D → E) mD inferInstance r :=
      comap_measurable r
    have hseq : ∀ n, @Measurable C(T, E) E mD inferInstance (fun f => f (ud n)) := by
      intro n
      simpa only [r, restrictEval] using (measurable_pi_iff.mp hrD (ud n))
    refine measurable_of_tendsto_metrizable hseq ?_
    rw [tendsto_pi_nhds]
    intro f
    exact (f.continuous.tendsto x).comp huD'
  have hidC : @Measurable C(T, E) C(T, E) mD ContinuousMap.measurableSpace id :=
    ContinuousMap.measurable_iff_eval.mpr hEval
  have hle : ContinuousMap.measurableSpace ≤ mD := by
    simpa only [MeasurableSpace.comap_id] using measurable_iff_comap_le.mp hidC
  have hle' : mD ≤ ContinuousMap.measurableSpace := by
    exact measurable_iff_comap_le.mp hr
  have hmeas : mD = ContinuousMap.measurableSpace := le_antisymm hle' hle
  have hgen : ContinuousMap.measurableSpace =
      MeasurableSpace.generateFrom (evalCylinder (T := T) (E := E) D) := by
    rw [← hmeas]
    change MeasurableSpace.comap r inferInstance = _
    rw [MeasurableSpace.comap_eq_generateFrom]
    apply congrArg MeasurableSpace.generateFrom
    ext s
    simp only [evalCylinder, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, hs⟩
      exact ⟨u, hu, hs.symm⟩
  have hbasic : ∀ s ∈ evalCylinder (T := T) (E := E) D, ρ₁ s = ρ₂ s :=
    measure_eq_of_evalCylinder D ρ₁ ρ₂ h
  have huniv : ρ₁ Set.univ = ρ₂ Set.univ := by
    apply hbasic Set.univ
    exact ⟨Set.univ, MeasurableSet.univ, by simp⟩
  exact ext_of_generate_finite _ hgen
    (isPiSystem_evalCylinder (T := T) (E := E) D) hbasic huniv

/-- SF-G: convergence in probability transfers expectations of bounded continuous functions. -/
theorem tendsto_integral_abs_sub_of_tendstoInMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → X) (Y₀ : Ω → X) (hY : ∀ n, Measurable (Y n))
    (hY₀ : Measurable Y₀) (h : TendstoInMeasure P Y atTop Y₀) (f : X →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ ω, |f (Y n ω) - f (Y₀ ω)| ∂P) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto ?_
  intro ns hns
  obtain ⟨ms, hms, hAE⟩ := (h.comp hns).exists_seq_tendsto_ae
  obtain ⟨C, hC⟩ := f.bounded
  let B := max C 0
  let F : ℕ → Ω → ℝ := fun n ω => |f (Y (ns (ms n)) ω) - f (Y₀ ω)|
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) P := by
    intro n
    apply (continuous_abs.measurable.comp ?_).aestronglyMeasurable
    exact (f.continuous.measurable.comp (hY _)).sub (f.continuous.measurable.comp hY₀)
  have hBound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ B := by
    intro n
    filter_upwards with ω
    simp only [Real.norm_eq_abs, F, abs_abs]
    have hdist := hC (Y (ns (ms n)) ω) (Y₀ ω)
    simpa only [B, Real.dist_eq] using hdist.trans (le_max_left C 0)
  have hLim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
    filter_upwards [hAE] with ω hω
    have hcont : Continuous (fun x : X => |f x - f (Y₀ ω)|) :=
      continuous_abs.comp (f.continuous.sub continuous_const)
    have h' := hcont.continuousAt.tendsto.comp hω
    simpa only [Function.comp_def, F, sub_self, abs_zero] using h'
  have hIntB : Integrable (fun _ : Ω => B) P := integrable_const B
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ : Ω => B) hFmeas hIntB
    hBound hLim
  have hzero : (∫ ω, (0 : ℝ) ∂P) = 0 := by simp
  have hIntZero : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 0) := by
    simpa only [hzero] using hDCT
  refine ⟨ms, ?_⟩
  simpa only [F] using hIntZero

end InfiniteVolume
