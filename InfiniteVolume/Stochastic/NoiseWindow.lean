/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Modified for the NLSInfiniteVolume project (2026): adapted from RegularityStructures
(commit 280380b), files GlobalPhi43/Markov/NoiseWindows.lean,
GlobalPhi43/Markov/WhiteNoiseIndependence.lean; see
THIRD_PARTY/RegularityStructures/RECORD.md.
-/
module

public import InfiniteVolume.Stochastic.Noise

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Time windows and shifts of the noise

Definition S1.3 and Lemma S1.4 of `docs/notes/stochastic-heat-langevin.md`: the window σ-algebras,
independence of disjoint windows (with the null sets), the time shift, and the shift laws of the
periodic noises (Lemma S1.7).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace InfiniteVolume.Stochastic

/-- The window σ-algebras lie below the ambient σ-algebra. -/
theorem IsIsonormalPair.windowSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (I : Set ℝ) :
    windowSigma P W I ≤ mΩ := by
  rw [windowSigma]
  refine sup_le ?_ ?_
  · unfold nullSigma
    refine MeasurableSpace.generateFrom_le ?_
    intro s hs
    exact hs.1
  · refine iSup_le fun j => iSup_le fun h => iSup_le fun hh => ?_
    exact (hW.measurable j h hh.1).comap_le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}

private theorem volume_translate_spaceTime (t : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ => z + (t, 0)) (volume : Measure (ℝ × ℝ)) volume := by
  have h₁ : MeasurePreserving (fun x : ℝ => x + t) (volume : Measure ℝ) volume :=
    MeasureTheory.measurePreserving_add_right volume t
  have h₂ : MeasurePreserving id (volume : Measure ℝ) volume := MeasurePreserving.id volume
  rw [Measure.volume_eq_prod]
  convert h₁.prod h₂ using 1
  funext z
  ext <;> simp [Prod.map]

private def spatialTranslate (a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1, z.2 + a)

private def spatialShift (a : ℝ) (h : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun z => h (spatialTranslate a z)

private theorem stMeasure_eq_timeProd :
    stMeasure = (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
  rw [stMeasure, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]

private theorem stMeasure_preserving_spatialShift (a : ℝ) :
    MeasurePreserving (spatialTranslate a) stMeasure stMeasure := by
  rw [stMeasure_eq_timeProd]
  convert (MeasurePreserving.id (volume.restrict (Set.Ioi (0 : ℝ)))).prod
    (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) a) using 1
  funext z
  rfl

private theorem spatialShift_periodic_eq (T a : ℝ) (hT : 0 < T)
    (h : ℝ × ℝ → ℝ) (hp : ∀ z, h (z.1, z.2 + T) = h z) :
    spatialShift a h = spatialShift (T * Int.fract (a / T)) h := by
  funext z
  have hfloor : (⌊a / T⌋ : ℝ) + Int.fract (a / T) = a / T :=
    Int.floor_add_fract _
  have hdecomp : a = (⌊a / T⌋ : ℝ) * T + T * Int.fract (a / T) := by
    calc
      a = (a / T) * T := (div_mul_cancel₀ a hT.ne').symm
      _ = ((⌊a / T⌋ : ℝ) + Int.fract (a / T)) * T := by rw [hfloor]
      _ = _ := by ring
  have hperiodic : Function.Periodic (fun y => h (z.1, y)) T := fun y => hp (z.1, y)
  have hmultiple := hperiodic.int_mul (⌊a / T⌋) (z.2 + T * Int.fract (a / T))
  have harg : z.2 + a = z.2 + T * Int.fract (a / T) + (⌊a / T⌋ : ℝ) * T := by
    calc
      z.2 + a = z.2 + ((⌊a / T⌋ : ℝ) * T + T * Int.fract (a / T)) :=
        congrArg (fun x : ℝ => z.2 + x) hdecomp
      _ = z.2 + T * Int.fract (a / T) + (⌊a / T⌋ : ℝ) * T := by ring
  calc
    h (z.1, z.2 + a) =
        h (z.1, z.2 + T * Int.fract (a / T) + (⌊a / T⌋ : ℝ) * T) := by rw [harg]
    _ = h (z.1, z.2 + T * Int.fract (a / T)) := hmultiple

private theorem spatialShift_reduced_bounds (T a : ℝ) (hT : 0 < T) :
    0 ≤ T * Int.fract (a / T) ∧ T * Int.fract (a / T) < T := by
  constructor
  · exact mul_nonneg hT.le (Int.fract_nonneg _)
  · nlinarith [Int.fract_lt_one (a / T)]

private theorem fundRestrict_spatialShift_decomp (M a : ℝ) (hM : 0 < M)
    (ha : 0 ≤ a) (haT : a < 2 * Real.pi * M) (h : ℝ × ℝ → ℝ)
    (hp : ∀ z, h (z.1, z.2 + 2 * Real.pi * M) = h z) :
    fundRestrict M (spatialShift a h) =
      (Set.univ ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M - a)).indicator
        (spatialShift a (fundRestrict M h)) +
      (Set.univ ×ˢ Set.Ico (Real.pi * M - a) (Real.pi * M)).indicator
        (spatialShift (a - 2 * Real.pi * M) (fundRestrict M h)) := by
  let c : ℝ := -(Real.pi * M)
  let u : ℝ := Real.pi * M
  let T : ℝ := 2 * Real.pi * M
  let b : ℝ := u - a
  have hT : 0 < T := by dsimp [T]; positivity
  have hcu : c + T = u := by dsimp [c, T, u]; ring
  have hcb : c ≤ b := by dsimp [b, c, u]; linarith [haT]
  have hbu : b ≤ u := by dsimp [b, c, T, u]; linarith [ha]
  let C₀ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ico c b
  let C₁ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ico b u
  funext z
  by_cases hy : z.2 ∈ Set.Ico c u
  · rcases lt_or_ge z.2 b with hyb | hyb
    · have hy₀ : z ∈ C₀ := by simp [C₀, hy.1, hyb]
      have hy₁ : z ∉ C₁ := by simp [C₁, hyb]
      have hyplus : z.2 + a ∈ Set.Ico c u := by
        constructor <;> dsimp [c, u] at * <;> linarith [hy.1, hy.2, hyb, ha, haT]
      simp [fundRestrict, spatialShift, spatialTranslate, C₀, C₁, c, u, b,
        hy, hy₀, hy₁, hyplus]
    · have hy₀ : z ∉ C₀ := by simp [C₀, hyb]
      have hy₁ : z ∈ C₁ := by simp [C₁, hyb, hy.2]
      have hyminus : z.2 + a - 2 * Real.pi * M ∈ Set.Ico c u := by
        constructor <;> dsimp [c, u] at * <;> linarith [hy.1, hy.2, hyb, ha, haT]
      have hyminus' : z.2 + (a - 2 * Real.pi * M) ∈ Set.Ico c u := by
        have heq : z.2 + (a - 2 * Real.pi * M) = z.2 + a - 2 * Real.pi * M := by ring
        rw [heq]
        exact hyminus
      have hp' : h (z.1, z.2 + a) = h (z.1, z.2 + a - 2 * Real.pi * M) := by
        calc
          h (z.1, z.2 + a) = h (z.1, z.2 + a - 2 * Real.pi * M + 2 * Real.pi * M) := by
            congr 2; ring
          _ = h (z.1, z.2 + a - 2 * Real.pi * M) :=
            hp (z.1, z.2 + a - 2 * Real.pi * M)
      have hp'' : h (z.1, z.2 + a) = h (z.1, z.2 + (a - 2 * Real.pi * M)) := by
        have heq : z.2 + (a - 2 * Real.pi * M) = z.2 + a - 2 * Real.pi * M := by ring
        rw [heq]
        exact hp'
      simp [fundRestrict, spatialShift, spatialTranslate, C₀, C₁, c, u, b,
        hy, hy₀, hy₁, hyminus', hp'']
  · have hy₀ : z ∉ C₀ := by
      intro hz
      apply hy
      have hz' : z.2 ∈ Set.Ico c b := by simpa [C₀] using hz
      exact ⟨hz'.1, lt_of_lt_of_le hz'.2 hbu⟩
    have hy₁ : z ∉ C₁ := by
      intro hz
      apply hy
      have hz' : z.2 ∈ Set.Ico b u := by simpa [C₁] using hz
      exact ⟨le_trans hcb hz'.1, hz'.2⟩
    simp [fundRestrict, C₀, C₁, c, u, b, hy, hy₀, hy₁]

private theorem memLp_fundRestrict_spatialShift (M a : ℝ) (hM : 0 < M)
    (ha : 0 ≤ a) (haT : a < 2 * Real.pi * M) (h : ℝ × ℝ → ℝ)
    (hp : ∀ z, h (z.1, z.2 + 2 * Real.pi * M) = h z)
    (hh : MemLp (fundRestrict M h) 2 stMeasure) :
    MemLp (fundRestrict M (spatialShift a h)) 2 stMeasure := by
  let C₀ : Set (ℝ × ℝ) :=
    Set.univ ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M - a)
  let C₁ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ico (Real.pi * M - a) (Real.pi * M)
  have hC₀ : NullMeasurableSet C₀ stMeasure := by
    exact (MeasurableSet.univ.prod measurableSet_Ico).nullMeasurableSet
  have hC₁ : NullMeasurableSet C₁ stMeasure := by
    exact (MeasurableSet.univ.prod measurableSet_Ico).nullMeasurableSet
  have htr₀ : MemLp (spatialShift a (fundRestrict M h)) 2 stMeasure :=
    hh.comp_measurePreserving (stMeasure_preserving_spatialShift a)
  have htr₁ : MemLp (spatialShift (a - 2 * Real.pi * M) (fundRestrict M h)) 2 stMeasure :=
    hh.comp_measurePreserving (stMeasure_preserving_spatialShift (a - 2 * Real.pi * M))
  have hsum : MemLp
      (C₀.indicator (spatialShift a (fundRestrict M h)) +
        C₁.indicator (spatialShift (a - 2 * Real.pi * M) (fundRestrict M h))) 2 stMeasure := by
    exact (htr₀.indicator hC₀).add (htr₁.indicator hC₁)
  rw [fundRestrict_spatialShift_decomp M a hM ha haT h hp]
  exact hsum

private theorem integral_indicator_spatialShift (a : ℝ) (C C' : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ)
    (hpre : ∀ z, z ∈ C ↔ spatialTranslate a z ∈ C') :
    ∫ z, C.indicator (spatialShift a f) z ∂stMeasure =
      ∫ z, C'.indicator f z ∂stMeasure := by
  classical
  have hmp := stMeasure_preserving_spatialShift a
  have hemb : MeasurableEmbedding (spatialTranslate a) := by
    convert (MeasurableEquiv.addRight ((0 : ℝ), a)).measurableEmbedding using 1
    funext z
    ext <;> simp [spatialTranslate]
  calc
    ∫ z, C.indicator (spatialShift a f) z ∂stMeasure =
        ∫ z, C'.indicator f (spatialTranslate a z) ∂stMeasure := by
      apply integral_congr_ae
      filter_upwards [] with z
      change (if z ∈ C then f (spatialTranslate a z) else 0) =
        (if spatialTranslate a z ∈ C' then f (spatialTranslate a z) else 0)
      rw [hpre z]
    _ = ∫ z, C'.indicator f z ∂stMeasure := hmp.integral_comp hemb _

private theorem integral_fundRestrict_spatialShift_mul (M a : ℝ) (hM : 0 < M)
    (ha : 0 ≤ a) (haT : a < 2 * Real.pi * M) (h g : ℝ × ℝ → ℝ)
    (hp : ∀ z, h (z.1, z.2 + 2 * Real.pi * M) = h z)
    (hg : ∀ z, g (z.1, z.2 + 2 * Real.pi * M) = g z)
    (hh : MemLp (fundRestrict M h) 2 stMeasure)
    (hhg : MemLp (fundRestrict M g) 2 stMeasure) :
    ∫ z, fundRestrict M (spatialShift a h) z *
        fundRestrict M (spatialShift a g) z ∂stMeasure =
      ∫ z, fundRestrict M h z * fundRestrict M g z ∂stMeasure := by
  let C₀ : Set (ℝ × ℝ) :=
    Set.univ ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M - a)
  let C₁ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ico (Real.pi * M - a) (Real.pi * M)
  let D₀ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ico (-(Real.pi * M) + a) (Real.pi * M)
  let D₁ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ico (-(Real.pi * M)) (-(Real.pi * M) + a)
  let F : ℝ × ℝ → ℝ := fun z => fundRestrict M h z * fundRestrict M g z
  classical
  have hC₀ : MeasurableSet C₀ := MeasurableSet.univ.prod measurableSet_Ico
  have hC₁ : MeasurableSet C₁ := MeasurableSet.univ.prod measurableSet_Ico
  have hD₀ : MeasurableSet D₀ := MeasurableSet.univ.prod measurableSet_Ico
  have hD₁ : MeasurableSet D₁ := MeasurableSet.univ.prod measurableSet_Ico
  have hF : Integrable F stMeasure := hh.integrable_mul hhg
  have hFshift₀ : Integrable (spatialShift a F) stMeasure :=
    (hh.comp_measurePreserving (stMeasure_preserving_spatialShift a)).integrable_mul
      (hhg.comp_measurePreserving (stMeasure_preserving_spatialShift a))
  have hFshift₁ : Integrable (spatialShift (a - 2 * Real.pi * M) F) stMeasure :=
    (hh.comp_measurePreserving
      (stMeasure_preserving_spatialShift (a - 2 * Real.pi * M))).integrable_mul
      (hhg.comp_measurePreserving (stMeasure_preserving_spatialShift (a - 2 * Real.pi * M)))
  have hF₀' : Integrable (C₀.indicator (spatialShift a F)) stMeasure :=
    hFshift₀.indicator hC₀
  have hF₁' : Integrable (C₁.indicator
      (spatialShift (a - 2 * Real.pi * M) F)) stMeasure :=
    hFshift₁.indicator hC₁
  have hdecomp₀ := fundRestrict_spatialShift_decomp M a hM ha haT h hp
  have hdecomp₁ := fundRestrict_spatialShift_decomp M a hM ha haT g hg
  have hprod : ∀ z,
      fundRestrict M (spatialShift a h) z * fundRestrict M (spatialShift a g) z =
        C₀.indicator (spatialShift a F) z +
          C₁.indicator (spatialShift (a - 2 * Real.pi * M) F) z := by
    intro z
    have hhEq := congrFun hdecomp₀ z
    have hgEq := congrFun hdecomp₁ z
    rw [hhEq, hgEq]
    by_cases hz₀ : z ∈ C₀
    · have hz₁ : z ∉ C₁ := by
        simp only [C₀, C₁, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ico] at hz₀ ⊢
        intro hz₁
        exact (not_lt_of_ge hz₁.1) hz₀.2
      simp [C₀, C₁, F, hz₀, hz₁, spatialShift]
    · by_cases hz₁ : z ∈ C₁
      · simp [C₀, C₁, F, hz₀, hz₁, spatialShift]
      · have hy : z.2 ∉ Set.Ico (-(Real.pi * M)) (Real.pi * M) := by
          intro hiy
          simp only [Set.mem_Ico] at hiy
          simp only [C₀, C₁, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ico] at hz₀ hz₁
          rcases lt_or_ge z.2 (Real.pi * M - a) with hlt | hge
          · exact hz₀ ⟨hiy.1, hlt⟩
          · exact hz₁ ⟨hge, hiy.2⟩
        simp [C₀, C₁, F, hz₀, hz₁, fundRestrict]
  have hpre₀ : ∀ z, z ∈ C₀ ↔ spatialTranslate a z ∈ D₀ := by
    intro z
    simp only [C₀, D₀, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ico, spatialTranslate]
    constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]
  have hpre₁ : ∀ z, z ∈ C₁ ↔ spatialTranslate (a - 2 * Real.pi * M) z ∈ D₁ := by
    intro z
    simp only [C₁, D₁, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ico, spatialTranslate]
    constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]
  have hsplit : ∀ z, D₀.indicator F z + D₁.indicator F z = F z := by
    intro z
    by_cases hzD₀ : z ∈ D₀
    · have hzD₁ : z ∉ D₁ := by
        simp only [D₀, D₁, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ico] at hzD₀ ⊢
        intro hzD₁
        exact (not_lt_of_ge hzD₀.1) hzD₁.2
      simp [D₀, D₁, hzD₀, hzD₁, F]
    · by_cases hzD₁ : z ∈ D₁
      · simp [D₀, D₁, hzD₀, hzD₁, F]
      · have hy : z.2 ∉ Set.Ico (-(Real.pi * M)) (Real.pi * M) := by
          intro hiy
          simp only [Set.mem_Ico] at hiy
          simp only [D₀, D₁, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ico] at hzD₀ hzD₁
          rcases lt_or_ge z.2 (-(Real.pi * M) + a) with hlt | hge
          · exact hzD₁ ⟨hiy.1, hlt⟩
          · exact hzD₀ ⟨hge, hiy.2⟩
        simp [D₀, D₁, hzD₀, hzD₁, F, fundRestrict, hy]
  calc
    ∫ z, fundRestrict M (spatialShift a h) z *
        fundRestrict M (spatialShift a g) z ∂stMeasure =
      ∫ z, C₀.indicator (spatialShift a F) z +
        C₁.indicator (spatialShift (a - 2 * Real.pi * M) F) z ∂stMeasure := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hprod
    _ = (∫ z, C₀.indicator (spatialShift a F) z ∂stMeasure) +
        ∫ z, C₁.indicator (spatialShift (a - 2 * Real.pi * M) F) z ∂stMeasure := by
          exact integral_add hF₀' hF₁'
    _ = (∫ z, D₀.indicator F z ∂stMeasure) + ∫ z, D₁.indicator F z ∂stMeasure := by
          rw [integral_indicator_spatialShift a C₀ D₀ F hpre₀,
            integral_indicator_spatialShift (a - 2 * Real.pi * M) C₁ D₁ F hpre₁]
    _ = ∫ z, F z ∂stMeasure := by
          rw [← integral_add (hF.indicator hD₀) (hF.indicator hD₁)]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hsplit

/-- Lemma S1.4(a): past and future windows are independent. -/
theorem IsIsonormalPair.indep_windowSigma (hW : IsIsonormalPair P W) (s : ℝ) :
    Indep (windowSigma P W (Set.Ioo 0 s)) (windowSigma P W (Set.Ioi s)) P := by
  let Past := {h : ℝ × ℝ → ℝ //
    MemLp h 2 stMeasure ∧ Function.support h ⊆ Set.Ioo (0 : ℝ) s ×ˢ Set.univ}
  let Future := {h : ℝ × ℝ → ℝ //
    MemLp h 2 stMeasure ∧ Function.support h ⊆ Set.Ioi s ×ˢ Set.univ}
  let X : (Bool × Past) → Ω → ℝ := fun q ω => W q.1 q.2.1 ω
  let Y : (Bool × Future) → Ω → ℝ := fun q ω => W q.1 q.2.1 ω
  let Z₁ : Ω → (Bool × Past) → ℝ := fun ω q => W q.1 q.2.1 ω
  let Z₂ : Ω → (Bool × Future) → ℝ := fun ω q => W q.1 q.2.1 ω
  have hproc : IsGaussianProcess (Sum.elim X Y) P := by
    convert hW.isGaussianProcess.comp_right
      (fun q : Sum (Bool × Past) (Bool × Future) =>
        match q with
        | .inl q => (q.1, ⟨q.2.1, q.2.2.1⟩)
        | .inr q => (q.1, ⟨q.2.1, q.2.2.1⟩)) using 1
    · funext q ω
      cases q <;> rfl
  have horth (q : Bool × Past) (r : Bool × Future) :
      ∫ z, q.2.1 z * r.2.1 z ∂stMeasure = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [] with z
    by_cases hq : q.2.1 z = 0
    · simp [hq]
    · by_cases hr : r.2.1 z = 0
      · simp [hr]
      · have hq' : z.1 ∈ Set.Ioo (0 : ℝ) s := by
          simpa using q.2.2.2 (Function.mem_support.mpr hq)
        have hr' : z.1 ∈ Set.Ioi s := by
          simpa using r.2.2.2 (Function.mem_support.mpr hr)
        simp only [Set.mem_Ioo, Set.mem_Ioi] at hq' hr'
        exact False.elim ((not_lt_of_ge (le_of_lt hq'.2)) hr')
  have hprocIndep : IndepFun Z₁ Z₂ P := by
    apply hproc.indepFun_of_covariance_eq_zero
    · intro q
      exact (hW.measurable q.1 q.2.1 q.2.2.1).aemeasurable
    · intro r
      exact (hW.measurable r.1 r.2.1 r.2.2.1).aemeasurable
    · intro q r
      have hm₁ := hW.integral_eq_zero q.1 q.2.1 q.2.2.1
      have hm₂ := hW.integral_eq_zero r.1 r.2.1 r.2.2.1
      have hmul := hW.integral_mul q.1 r.1 q.2.1 r.2.1 q.2.2.1 r.2.2.1
      have hcov :
          covariance (fun ω => W q.1 q.2.1 ω) (fun ω => W r.1 r.2.1 ω) P = 0 := by
        simp only [covariance, hm₁, hm₂, sub_zero]
        rw [hmul]
        by_cases hqr : q.1 = r.1
        · simp [hqr, horth q r]
        · simp [hqr]
      simpa only [X, Y] using hcov
  have hIndProcess : Indep (MeasurableSpace.comap Z₁ inferInstance)
      (MeasurableSpace.comap Z₂ inferInstance) P :=
    (IndepFun_iff_Indep Z₁ Z₂ P).1 hprocIndep
  have hZ₁ : @Measurable Ω (Bool × Past → ℝ)
      (MeasurableSpace.comap Z₁ inferInstance) inferInstance Z₁ :=
    Measurable.of_comap_le le_rfl
  have hZ₂ : @Measurable Ω (Bool × Future → ℝ)
      (MeasurableSpace.comap Z₂ inferInstance) inferInstance Z₂ :=
    Measurable.of_comap_le le_rfl
  have hleft : (⨆ (j : Bool) (h : ℝ × ℝ → ℝ)
      (_ : MemLp h 2 stMeasure ∧ Function.support h ⊆ Set.Ioo (0 : ℝ) s ×ˢ Set.univ),
      MeasurableSpace.comap (W j h) inferInstance) ≤ MeasurableSpace.comap Z₁ inferInstance := by
    refine iSup_le fun j => iSup_le fun h => iSup_le fun hh => ?_
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun f : Bool × Past → ℝ => f ((j, ⟨h, hh⟩) : Bool × Past))
      (measurable_pi_apply ((j, ⟨h, hh⟩) : Bool × Past)) (by funext ω; rfl)
  have hright : (⨆ (j : Bool) (h : ℝ × ℝ → ℝ)
      (_ : MemLp h 2 stMeasure ∧ Function.support h ⊆ Set.Ioi s ×ˢ Set.univ),
      MeasurableSpace.comap (W j h) inferInstance) ≤ MeasurableSpace.comap Z₂ inferInstance := by
    refine iSup_le fun j => iSup_le fun h => iSup_le fun hh => ?_
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun f : Bool × Future → ℝ => f ((j, ⟨h, hh⟩) : Bool × Future))
      (measurable_pi_apply ((j, ⟨h, hh⟩) : Bool × Future)) (by funext ω; rfl)
  have hIndRaw := indep_of_indep_of_le hIndProcess hleft hright
  simpa only [windowSigma] using indep_nullSigma_sup P hIndRaw

private theorem memLp_timeShift {s : ℝ} (h : ℝ × ℝ → ℝ)
    (hh : MemLp h 2 stMeasure) : MemLp (timeShift s h) 2 stMeasure := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let e : MeasurableEquiv (ℝ × ℝ) (ℝ × ℝ) := MeasurableEquiv.addRight (-s, 0)
  have hD : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  have hfull : MemLp (D.indicator h) 2 (volume : Measure (ℝ × ℝ)) := by
    rw [memLp_indicator_iff_restrict hD.nullMeasurableSet]
    exact hh
  have hmp : MeasurePreserving e (volume : Measure (ℝ × ℝ)) volume := by
    change MeasurePreserving (fun z : ℝ × ℝ => z + (-s, 0)) volume volume
    exact volume_translate_spaceTime (-s)
  have hcomp : MemLp (fun z => D.indicator h (e z)) 2 (volume : Measure (ℝ × ℝ)) :=
    hfull.comp_measurePreserving hmp
  have hrest : MemLp (fun z => D.indicator h (e z)) 2 stMeasure :=
    (memLp_indicator_iff_restrict hD.nullMeasurableSet).1
      (hcomp.indicator hD.nullMeasurableSet)
  have heq : timeShift s h =ᵐ[stMeasure] fun z => D.indicator h (e z) := by
    filter_upwards [ae_restrict_mem hD] with z hz
    by_cases hsz : s < z.1
    · have hpos : 0 < z.1 - s := by linarith
      have he : (z.1 - s, z.2) = e z := by
        dsimp [e, MeasurableEquiv.addRight]
        ext <;> simp [sub_eq_add_neg]
      have hDmem : e z ∈ D := by
        simpa [D, e, MeasurableEquiv.addRight] using hpos
      simp [timeShift, hsz, he, hDmem]
    · have hnonpos : ¬ 0 < z.1 - s := by linarith
      have he : e z = (z.1 - s, z.2) := by
        dsimp [e, MeasurableEquiv.addRight]
        ext <;> simp [sub_eq_add_neg]
      have hDnot : e z ∉ D := by
        intro hmem
        exact hnonpos (by simpa [e, MeasurableEquiv.addRight] using hmem.1)
      have hDnot' : (z.1 - s, z.2) ∉ D := by simpa [he] using hDnot
      simp [timeShift, hsz, he, hDnot']
  exact hrest.ae_eq heq.symm

private theorem integral_timeShift_mul {s : ℝ} (hs : 0 ≤ s) (h g : ℝ × ℝ → ℝ) :
    ∫ z, timeShift s h z * timeShift s g z ∂stMeasure =
      ∫ z, h z * g z ∂stMeasure := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let Ds : Set (ℝ × ℝ) := Set.Ioi s ×ˢ Set.univ
  let v : ℝ × ℝ := (s, 0)
  let e : MeasurableEquiv (ℝ × ℝ) (ℝ × ℝ) := MeasurableEquiv.addRight v
  have hD : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  have hDs : MeasurableSet Ds := measurableSet_Ioi.prod MeasurableSet.univ
  have hmp : MeasurePreserving e (volume : Measure (ℝ × ℝ)) volume := by
    change MeasurePreserving (fun z : ℝ × ℝ => z + (s, 0)) volume volume
    exact volume_translate_spaceTime s
  change ∫ z in D, timeShift s h z * timeShift s g z ∂volume =
    ∫ z in D, h z * g z ∂volume
  calc
    _ = ∫ z, D.indicator (fun z => timeShift s h z * timeShift s g z) z ∂volume :=
      (integral_indicator hD).symm
    _ = ∫ z, Ds.indicator (fun z => h (z - v) * g (z - v)) z ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : 0 < z.1
      · by_cases hsz : s < z.1
        · have hpair : (z.1 - s, z.2) = z - v := by
            ext <;> simp [v, sub_eq_add_neg]
          simp [D, Ds, timeShift, v, hz, hsz, hpair]
        · simp [D, Ds, timeShift, v, hz, hsz]
      · have hsz : ¬ s < z.1 := by
          apply not_lt.mpr
          exact (le_of_not_gt hz).trans hs
        simp [D, Ds, timeShift, v, hz, hsz]
    _ = ∫ z, Ds.indicator (fun z => h (z - v) * g (z - v)) (e z) ∂volume := by
      symm
      exact hmp.integral_comp' (fun z => Ds.indicator (fun z => h (z - v) * g (z - v)) z)
    _ = ∫ z, D.indicator (fun z => h z * g z) z ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : 0 < z.1
      · simp [D, Ds, v, e, hz]
      · have hsz : ¬ s < z.1 := by
          apply not_lt.mpr
          exact (le_of_not_gt hz).trans hs
        simp [D, Ds, v, e, hz]
    _ = ∫ z in D, h z * g z ∂volume := integral_indicator hD

private theorem fundRestrict_timeShift_eq (M s : ℝ) (h : ℝ × ℝ → ℝ) :
    fundRestrict M (timeShift s h) = timeShift s (fundRestrict M h) := by
  funext z
  by_cases hs : s < z.1
  · by_cases hy : z.2 ∈ Set.Ico (-(Real.pi * M)) (Real.pi * M)
    · simp [timeShift, fundRestrict, hs, hy]
    · simp [timeShift, fundRestrict, hs, hy]
  · simp [timeShift, fundRestrict, hs]

private theorem periodizeST_eq_on_fundamental (L M : ℝ) (hM : 0 < M)
    (hLM : L ≤ M) (h : ℝ × ℝ → ℝ)
    (hsupp : Function.support h ⊆ Set.univ ×ˢ Set.Icc (-(Real.pi * L)) (Real.pi * L))
    (z : ℝ × ℝ) (hy₁ : -(Real.pi * M) < z.2) (hy₂ : z.2 < Real.pi * M) :
    periodizeST M h z = h z := by
  unfold periodizeST
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro m hm
    have hsign : m < 0 ∨ 0 < m := by omega
    have hzzero : h (z.1, z.2 + 2 * Real.pi * (m : ℝ) * M) = 0 := by
      by_contra hz
      have hmem := hsupp (Function.mem_support.mpr hz)
      have hy := hmem.2
      simp only [Set.mem_Icc] at hy
      rcases hsign with hmneg | hmpos
      · have hm₁ : (m : ℝ) ≤ -1 := by
          exact_mod_cast (show m ≤ -1 by omega)
        have hmM : (m : ℝ) * M ≤ -M := by
          nlinarith [mul_le_mul_of_nonneg_right hm₁ hM.le]
        have hmπ : Real.pi * ((m : ℝ) * M) ≤ -(Real.pi * M) := by
          calc
            _ ≤ Real.pi * (-M) := mul_le_mul_of_nonneg_left hmM Real.pi_pos.le
            _ = -(Real.pi * M) := by ring
        have hML : -(Real.pi * M) ≤ -(Real.pi * L) := by
          exact neg_le_neg (mul_le_mul_of_nonneg_left hLM Real.pi_pos.le)
        have hy' : z.2 + 2 * Real.pi * (m : ℝ) * M < -(Real.pi * L) := by
          nlinarith [hy₂, hmπ, hML]
        exact (not_le_of_gt hy') hy.1
      · have hm₁ : (1 : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (show 1 ≤ m by omega)
        have hmM : M ≤ (m : ℝ) * M := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hm₁) hM.le]
        have hmπ : Real.pi * M ≤ Real.pi * ((m : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hmM Real.pi_pos.le
        have hML : Real.pi * L ≤ Real.pi * M :=
          mul_le_mul_of_nonneg_left hLM Real.pi_pos.le
        have hy' : Real.pi * L < z.2 + 2 * Real.pi * (m : ℝ) * M := by
          nlinarith [hy₁, hmπ, hML]
        exact (not_le_of_gt hy') hy.2
    simpa using hzzero

private theorem ae_snd_ne_stMeasure (c : ℝ) :
    ∀ᵐ z : ℝ × ℝ ∂stMeasure, z.2 ≠ c := by
  rw [ae_iff]
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ ({c} : Set ℝ)
  have hS : MeasurableSet S :=
    MeasurableSet.univ.prod (measurableSet_singleton c)
  have hline : {z : ℝ × ℝ | z.2 = c} = S := by
    ext z
    simp [S]
  have hmeasure : stMeasure S = 0 := by
    rw [stMeasure, Measure.restrict_apply hS]
    apply le_antisymm
    · calc
        volume (S ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) ≤ volume S :=
          measure_mono Set.inter_subset_left
        _ = 0 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          simp
    · exact bot_le
  simpa only [not_not, hline] using hmeasure

private theorem fundRestrict_periodizeST_ae (L M : ℝ) (hM : 0 < M)
    (hLM : L ≤ M) (h : ℝ × ℝ → ℝ)
    (hsupp : Function.support h ⊆ Set.univ ×ˢ Set.Icc (-(Real.pi * L)) (Real.pi * L)) :
    fundRestrict M (periodizeST M h) =ᵐ[stMeasure] h := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)
  filter_upwards [ae_snd_ne_stMeasure (-(Real.pi * M)), ae_snd_ne_stMeasure (Real.pi * M)]
    with z hne₁ hne₂
  by_cases hzS : z ∈ S
  · have hy₁ : -(Real.pi * M) < z.2 := by
      by_contra hnot
      exact hne₁ (le_antisymm (le_of_not_gt hnot) hzS.2.1)
    have hy₂ : z.2 < Real.pi * M := hzS.2.2
    have hsum := periodizeST_eq_on_fundamental L M hM hLM h hsupp z hy₁ hy₂
    simp [fundRestrict, S, hzS, hsum]
  · have hz0 : h z = 0 := by
      by_contra hne
      have hmem := hsupp (Function.mem_support.mpr hne)
      have hy := hmem.2
      simp only [Set.mem_Icc] at hy
      have hlow : -(Real.pi * M) < z.2 := by
        by_contra hnot
        exact hne₁ (le_antisymm (le_of_not_gt hnot)
          (le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hLM Real.pi_pos.le)) hy.1))
      have hupp : z.2 < Real.pi * M := by
        by_contra hnot
        exact hne₂ (le_antisymm (le_trans hy.2
          (mul_le_mul_of_nonneg_left hLM Real.pi_pos.le)) (le_of_not_gt hnot))
      apply hzS
      change z.1 ∈ Set.univ ∧ z.2 ∈ Set.Ico (-(Real.pi * M)) (Real.pi * M)
      exact ⟨Set.mem_univ _, ⟨le_of_lt hlow, hupp⟩⟩
    simp [fundRestrict, S, hzS, hz0]

private theorem map_perNoise_eq_of_inner {n : ℕ} (M : ℝ) (hW : IsIsonormalPair P W)
    (A₁ A₂ B₁ B₂ : Fin n → ℝ × ℝ → ℝ)
    (hA₁ : ∀ i, MemLp (fundRestrict M (A₁ i)) 2 stMeasure)
    (hA₂ : ∀ i, MemLp (fundRestrict M (A₂ i)) 2 stMeasure)
    (hB₁ : ∀ i, MemLp (fundRestrict M (B₁ i)) 2 stMeasure)
    (hB₂ : ∀ i, MemLp (fundRestrict M (B₂ i)) 2 stMeasure)
    (hinner : ∀ i j (b c : Bool),
      ∫ z, fundRestrict M (if b then A₂ i else A₁ i) z *
          fundRestrict M (if c then A₂ j else A₁ j) z ∂stMeasure =
        ∫ z, fundRestrict M (if b then B₂ i else B₁ i) z *
          fundRestrict M (if c then B₂ j else B₁ j) z ∂stMeasure) :
    P.map (fun ω i => perNoise M W (A₁ i) (A₂ i) ω) =
      P.map (fun ω i => perNoise M W (B₁ i) (B₂ i) ω) := by
  classical
  let Index := Fin n × (Bool × Bool)
  let kA : Index → ℝ × ℝ → ℝ := fun q => if q.2.1 then A₂ q.1 else A₁ q.1
  let kB : Index → ℝ × ℝ → ℝ := fun q => if q.2.1 then B₂ q.1 else B₁ q.1
  let XA : Index → Ω → ℝ := fun q ω => W q.2.2 (fundRestrict M (kA q)) ω
  let XB : Index → Ω → ℝ := fun q ω => W q.2.2 (fundRestrict M (kB q)) ω
  have hmemA (q : Index) : MemLp (fundRestrict M (kA q)) 2 stMeasure := by
    rcases q with ⟨i, bc⟩
    rcases bc with ⟨b, c⟩
    cases b with
    | false => simpa [kA] using hA₁ i
    | true => simpa [kA] using hA₂ i
  have hmemB (q : Index) : MemLp (fundRestrict M (kB q)) 2 stMeasure := by
    rcases q with ⟨i, bc⟩
    rcases bc with ⟨b, c⟩
    cases b with
    | false => simpa [kB] using hB₁ i
    | true => simpa [kB] using hB₂ i
  have hgpA : IsGaussianProcess XA P := by
    convert hW.isGaussianProcess.comp_right
      (fun q : Index => (q.2.2, ⟨fundRestrict M (kA q), hmemA q⟩)) using 1
    funext q
    rfl
  have hgpB : IsGaussianProcess XB P := by
    convert hW.isGaussianProcess.comp_right
      (fun q : Index => (q.2.2, ⟨fundRestrict M (kB q), hmemB q⟩)) using 1
    funext q
    rfl
  have hmeasA (q : Index) : Measurable (XA q) := hW.measurable _ _ (hmemA q)
  have hmeasB (q : Index) : Measurable (XB q) := hW.measurable _ _ (hmemB q)
  have hzeroA (q : Index) : ∫ ω, XA q ω ∂P = 0 := hW.integral_eq_zero _ _ (hmemA q)
  have hzeroB (q : Index) : ∫ ω, XB q ω ∂P = 0 := hW.integral_eq_zero _ _ (hmemB q)
  have hcov (q r : Index) : ∫ ω, XA q ω * XA r ω ∂P = ∫ ω, XB q ω * XB r ω ∂P := by
    calc
      ∫ ω, XA q ω * XA r ω ∂P =
          if q.2.2 = r.2.2 then
            ∫ z, fundRestrict M (kA q) z * fundRestrict M (kA r) z ∂stMeasure else 0 := by
        simpa [XA, kA] using
          hW.integral_mul q.2.2 r.2.2 (fundRestrict M (kA q)) (fundRestrict M (kA r))
            (hmemA q) (hmemA r)
      _ = if q.2.2 = r.2.2 then
            ∫ z, fundRestrict M (kB q) z * fundRestrict M (kB r) z ∂stMeasure else 0 := by
        rw [hinner q.1 r.1 q.2.1 r.2.1]
      _ = ∫ ω, XB q ω * XB r ω ∂P := by
        symm
        simpa [XB, kB] using
          hW.integral_mul q.2.2 r.2.2 (fundRestrict M (kB q)) (fundRestrict M (kB r))
            (hmemB q) (hmemB r)
  have hbase := @InfiniteVolume.map_eq_of_isGaussianProcess Ω inferInstance Index Ω inferInstance
    P P hW.isProbabilityMeasure hW.isProbabilityMeasure XA XB hgpA hgpB hmeasA hmeasB
      hzeroA hzeroB hcov
  let decode : (Index → ℝ) → Fin n → ℂ := fun x i =>
    Complex.equivRealProdCLM.symm
      (x (i, (false, false)) - x (i, (true, true)),
        x (i, (false, true)) + x (i, (true, false)))
  have hdecode : Measurable decode := by
    apply measurable_pi_iff.mpr
    intro i
    dsimp [decode]
    fun_prop
  let outA : Ω → Fin n → ℂ := fun ω i => perNoise M W (A₁ i) (A₂ i) ω
  let outB : Ω → Fin n → ℂ := fun ω i => perNoise M W (B₁ i) (B₂ i) ω
  let vecA : Ω → Index → ℝ := fun ω q => XA q ω
  let vecB : Ω → Index → ℝ := fun ω q => XB q ω
  have hvecA : Measurable vecA := measurable_pi_iff.mpr fun q => hmeasA q
  have hvecB : Measurable vecB := measurable_pi_iff.mpr fun q => hmeasB q
  have houtA : outA = fun ω => decode (vecA ω) := by
    funext ω i
    apply Complex.ext <;>
      simp [outA, decode, vecA, XA, kA, perNoise, cnoise,
        Complex.equivRealProdCLM_symm_apply]
  have houtB : outB = fun ω => decode (vecB ω) := by
    funext ω i
    apply Complex.ext <;>
      simp [outB, decode, vecB, XB, kB, perNoise, cnoise,
        Complex.equivRealProdCLM_symm_apply]
  calc
    P.map outA = (P.map vecA).map decode := by
      rw [houtA]
      change P.map (decode ∘ vecA) = (P.map vecA).map decode
      rw [Measure.map_map hdecode hvecA]
    _ = (P.map vecB).map decode := by rw [hbase]
    _ = P.map outB := by
      rw [houtB]
      change (P.map vecB).map decode = P.map (decode ∘ vecB)
      rw [Measure.map_map hdecode hvecB]

private theorem map_perNoise_timeShift {n : ℕ} (hW : IsIsonormalPair P W) (M s : ℝ)
    (hs : 0 ≤ s) (h₁ h₂ : Fin n → ℝ × ℝ → ℝ)
    (hm₁ : ∀ i, MemLp (fundRestrict M (h₁ i)) 2 stMeasure)
    (hm₂ : ∀ i, MemLp (fundRestrict M (h₂ i)) 2 stMeasure) :
    P.map (fun ω i => perNoise M W (timeShift s (h₁ i)) (timeShift s (h₂ i)) ω) =
      P.map (fun ω i => perNoise M W (h₁ i) (h₂ i) ω) := by
  have ht₁ (i : Fin n) :
      MemLp (fundRestrict M (timeShift s (h₁ i))) 2 stMeasure := by
    have h := memLp_timeShift (s := s) (fundRestrict M (h₁ i)) (hm₁ i)
    rw [fundRestrict_timeShift_eq]
    exact h
  have ht₂ (i : Fin n) :
      MemLp (fundRestrict M (timeShift s (h₂ i))) 2 stMeasure := by
    have h := memLp_timeShift (s := s) (fundRestrict M (h₂ i)) (hm₂ i)
    rw [fundRestrict_timeShift_eq]
    exact h
  apply map_perNoise_eq_of_inner M hW (fun i => timeShift s (h₁ i))
    (fun i => timeShift s (h₂ i)) h₁ h₂ ht₁ ht₂ hm₁ hm₂ ?_
  intro i j b c
  let f := if b then h₂ i else h₁ i
  let g := if c then h₂ j else h₁ j
  have hf : fundRestrict M (timeShift s f) = timeShift s (fundRestrict M f) :=
    fundRestrict_timeShift_eq M s f
  have hg : fundRestrict M (timeShift s g) = timeShift s (fundRestrict M g) :=
    fundRestrict_timeShift_eq M s g
  have hsel₁ : (if b then timeShift s (h₂ i) else timeShift s (h₁ i)) = timeShift s f := by
    cases b <;> rfl
  have hsel₂ : (if c then timeShift s (h₂ j) else timeShift s (h₁ j)) = timeShift s g := by
    cases c <;> rfl
  rw [hsel₁, hsel₂, hf, hg, integral_timeShift_mul hs]

private theorem map_perNoise_spatialShift {n : ℕ} (hW : IsIsonormalPair P W) (M a : ℝ)
    (hM : 0 < M) (h₁ h₂ : Fin n → ℝ × ℝ → ℝ)
    (hp₁ : ∀ i z, h₁ i (z.1, z.2 + 2 * Real.pi * M) = h₁ i z)
    (hp₂ : ∀ i z, h₂ i (z.1, z.2 + 2 * Real.pi * M) = h₂ i z)
    (hm₁ : ∀ i, MemLp (fundRestrict M (h₁ i)) 2 stMeasure)
    (hm₂ : ∀ i, MemLp (fundRestrict M (h₂ i)) 2 stMeasure) :
    P.map (fun ω i => perNoise M W (spatialShift a (h₁ i)) (spatialShift a (h₂ i)) ω) =
      P.map (fun ω i => perNoise M W (h₁ i) (h₂ i) ω) := by
  let T : ℝ := 2 * Real.pi * M
  let a₀ : ℝ := T * Int.fract (a / T)
  have hT : 0 < T := by dsimp [T]; positivity
  have ha₀ := spatialShift_reduced_bounds T a hT
  have hshift₁ : (fun i => spatialShift a (h₁ i)) = fun i => spatialShift a₀ (h₁ i) := by
    funext i
    exact spatialShift_periodic_eq T a hT (h₁ i) (hp₁ i)
  have hshift₂ : (fun i => spatialShift a (h₂ i)) = fun i => spatialShift a₀ (h₂ i) := by
    funext i
    exact spatialShift_periodic_eq T a hT (h₂ i) (hp₂ i)
  have hmapReduce :
      P.map (fun ω i => perNoise M W (spatialShift a (h₁ i))
        (spatialShift a (h₂ i)) ω) =
      P.map (fun ω i => perNoise M W (spatialShift a₀ (h₁ i))
        (spatialShift a₀ (h₂ i)) ω) := by
    apply congrArg (fun X => P.map X)
    funext ω i
    rw [show spatialShift a (h₁ i) = spatialShift a₀ (h₁ i) from congrFun hshift₁ i,
      show spatialShift a (h₂ i) = spatialShift a₀ (h₂ i) from congrFun hshift₂ i]
  have hmem₁ (i : Fin n) :
      MemLp (fundRestrict M (spatialShift a₀ (h₁ i))) 2 stMeasure := by
    exact memLp_fundRestrict_spatialShift M a₀ hM ha₀.1 ha₀.2 (h₁ i) (hp₁ i) (hm₁ i)
  have hmem₂ (i : Fin n) :
      MemLp (fundRestrict M (spatialShift a₀ (h₂ i))) 2 stMeasure := by
    exact memLp_fundRestrict_spatialShift M a₀ hM ha₀.1 ha₀.2 (h₂ i) (hp₂ i) (hm₂ i)
  have hbase :
      P.map (fun ω i => perNoise M W (spatialShift a₀ (h₁ i))
        (spatialShift a₀ (h₂ i)) ω) =
      P.map (fun ω i => perNoise M W (h₁ i) (h₂ i) ω) := by
    apply map_perNoise_eq_of_inner M hW (fun i => spatialShift a₀ (h₁ i))
      (fun i => spatialShift a₀ (h₂ i)) h₁ h₂ hmem₁ hmem₂ hm₁ hm₂
    intro i j b c
    let f := if b then h₂ i else h₁ i
    let g := if c then h₂ j else h₁ j
    have hpF : ∀ z, f (z.1, z.2 + 2 * Real.pi * M) = f z := by
      cases b
      · exact hp₁ i
      · exact hp₂ i
    have hpG : ∀ z, g (z.1, z.2 + 2 * Real.pi * M) = g z := by
      cases c
      · exact hp₁ j
      · exact hp₂ j
    have hfMem : MemLp (fundRestrict M f) 2 stMeasure := by
      cases b
      · exact hm₁ i
      · exact hm₂ i
    have hgMem : MemLp (fundRestrict M g) 2 stMeasure := by
      cases c
      · exact hm₁ j
      · exact hm₂ j
    have hsel₁ : (if b then spatialShift a₀ (h₂ i) else spatialShift a₀ (h₁ i)) =
        spatialShift a₀ f := by
      cases b <;> rfl
    have hsel₂ : (if c then spatialShift a₀ (h₂ j) else spatialShift a₀ (h₁ j)) =
        spatialShift a₀ g := by
      cases c <;> rfl
    rw [hsel₁, hsel₂]
    exact integral_fundRestrict_spatialShift_mul M a₀ hM ha₀.1 ha₀.2 f g hpF hpG hfMem hgMem
  calc
    _ = P.map (fun ω i => perNoise M W (spatialShift a₀ (h₁ i))
        (spatialShift a₀ (h₂ i)) ω) := hmapReduce
    _ = P.map (fun ω i => perNoise M W (h₁ i) (h₂ i) ω) := hbase

/-- Lemma S1.7(d): finite-dimensional laws of periodic noise are invariant under spatial
translations of periodic kernels and under forward time shifts. -/
theorem IsIsonormalPair.map_perNoise_shift (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    {n : ℕ} (h₁ h₂ : Fin n → ℝ × ℝ → ℝ)
    (hp₁ : ∀ i z, h₁ i (z.1, z.2 + 2 * Real.pi * M) = h₁ i z)
    (hp₂ : ∀ i z, h₂ i (z.1, z.2 + 2 * Real.pi * M) = h₂ i z)
    (hm₁ : ∀ i, MemLp (fundRestrict M (h₁ i)) 2 stMeasure)
    (hm₂ : ∀ i, MemLp (fundRestrict M (h₂ i)) 2 stMeasure) (a s : ℝ) (hs : 0 ≤ s) :
    P.map (fun ω i => perNoise M W (fun z => h₁ i (z.1, z.2 + a))
      (fun z => h₂ i (z.1, z.2 + a)) ω) =
        P.map (fun ω i => perNoise M W (h₁ i) (h₂ i) ω) ∧
      P.map (fun ω i => perNoise M W (timeShift s (h₁ i))
        (timeShift s (h₂ i)) ω) =
        P.map (fun ω i => perNoise M W (h₁ i) (h₂ i) ω) := by
  constructor
  · change P.map (fun ω i => perNoise M W (spatialShift a (h₁ i))
      (spatialShift a (h₂ i)) ω) = P.map (fun ω i => perNoise M W (h₁ i) (h₂ i) ω)
    exact map_perNoise_spatialShift hW M a hM h₁ h₂ hp₁ hp₂ hm₁ hm₂
  · exact map_perNoise_timeShift hW M s hs h₁ h₂ hm₁ hm₂

/-- Lemma S1.4(b): the shifted family remains isonormal and is measurable with respect to its
future window. -/
theorem IsIsonormalPair.isIsonormalPair_shiftNoise (hW : IsIsonormalPair P W) (s : ℝ)
    (hs : 0 ≤ s) :
    IsIsonormalPair P (shiftNoise s W) ∧
      ∀ j h, MemLp h 2 stMeasure →
        Measurable[windowSigma P W (Set.Ioi s)] (shiftNoise s W j h) := by
  have hpair : IsIsonormalPair P (shiftNoise s W) := by
    refine ⟨hW.isProbabilityMeasure, ?_, ?_, ?_, ?_⟩
    · intro j h hh
      exact hW.measurable j (timeShift s h) (memLp_timeShift (s := s) h hh)
    · let K := {h : ℝ × ℝ → ℝ // MemLp h 2 stMeasure}
      convert hW.isGaussianProcess.comp_right
        (fun q : Bool × K =>
          (q.1, ⟨timeShift s q.2.1, memLp_timeShift (s := s) q.2.1 q.2.2⟩)) using 1
      ext q
      rfl
    · intro j h hh
      exact hW.integral_eq_zero j (timeShift s h) (memLp_timeShift (s := s) h hh)
    · intro j j' h g hh hg
      calc
        ∫ ω, shiftNoise s W j h ω * shiftNoise s W j' g ω ∂P =
            if j = j' then ∫ z, timeShift s h z * timeShift s g z ∂stMeasure else 0 :=
          hW.integral_mul j j' (timeShift s h) (timeShift s g)
            (memLp_timeShift (s := s) h hh) (memLp_timeShift (s := s) g hg)
        _ = if j = j' then ∫ z, h z * g z ∂stMeasure else 0 := by
          rw [integral_timeShift_mul hs h g]
  refine ⟨hpair, ?_⟩
  intro j h hh
  change Measurable[windowSigma P W (Set.Ioi s)] (W j (timeShift s h))
  have hmem : MemLp (timeShift s h) 2 stMeasure := memLp_timeShift (s := s) h hh
  have hsupport : Function.support (timeShift s h) ⊆ Set.Ioi s ×ˢ Set.univ := by
    intro z hz
    have htime : s < z.1 := by
      by_contra hnot
      have hz0 : timeShift s h z = 0 := by simp [timeShift, hnot]
      exact hz (by simpa using hz0)
    exact ⟨htime, Set.mem_univ _⟩
  have hgen : MeasurableSpace.comap (W j (timeShift s h)) inferInstance ≤
      windowSigma P W (Set.Ioi s) := by
    unfold windowSigma
    have hraw : MeasurableSpace.comap (W j (timeShift s h)) inferInstance ≤
        (⨆ j' : Bool, ⨆ h' : ℝ × ℝ → ℝ,
          ⨆ (_ : MemLp h' 2 stMeasure ∧ Function.support h' ⊆ Set.Ioi s ×ˢ Set.univ),
            MeasurableSpace.comap (W j' h') inferInstance) := by
      exact le_iSup_of_le j (le_iSup_of_le (timeShift s h) (le_iSup_of_le
        (⟨hmem, hsupport⟩ : MemLp (timeShift s h) 2 stMeasure ∧
          Function.support (timeShift s h) ⊆ Set.Ioi s ×ˢ Set.univ) le_rfl))
    exact hraw.trans le_sup_right
  exact Measurable.of_comap_le hgen

/-- Lemma S1.7(b): on kernels supported in the fundamental spatial interval, periodic noise of the
periodization agrees almost surely with the whole-line noise. -/
theorem IsIsonormalPair.perNoise_periodizeST_ae (hW : IsIsonormalPair P W) (L M : ℝ)
    (hL : 0 < L) (hLM : L ≤ M) (h₁ h₂ : ℝ × ℝ → ℝ)
    (hh₁ : MemLp h₁ 2 stMeasure) (hh₂ : MemLp h₂ 2 stMeasure)
    (hs₁ : Function.support h₁ ⊆ Set.univ ×ˢ Set.Icc (-(Real.pi * L)) (Real.pi * L))
    (hs₂ : Function.support h₂ ⊆ Set.univ ×ˢ Set.Icc (-(Real.pi * L)) (Real.pi * L)) :
    perNoise M W (periodizeST M h₁) (periodizeST M h₂) =ᵐ[P] cnoise W h₁ h₂ := by
  have _hL : 0 < L := hL
  have h₁ae := fundRestrict_periodizeST_ae L M (lt_of_lt_of_le hL hLM) hLM h₁ hs₁
  have h₂ae := fundRestrict_periodizeST_ae L M (lt_of_lt_of_le hL hLM) hLM h₂ hs₂
  have hm₁ : MemLp (fundRestrict M (periodizeST M h₁)) 2 stMeasure :=
    (memLp_congr_ae h₁ae).2 hh₁
  have hm₂ : MemLp (fundRestrict M (periodizeST M h₂)) 2 stMeasure :=
    (memLp_congr_ae h₂ae).2 hh₂
  have h₀ := hW.congr_ae false (fundRestrict M (periodizeST M h₁)) h₁ hm₁ hh₁ h₁ae
  have h₁' := hW.congr_ae true (fundRestrict M (periodizeST M h₂)) h₂ hm₂ hh₂ h₂ae
  have h₂' := hW.congr_ae true (fundRestrict M (periodizeST M h₁)) h₁ hm₁ hh₁ h₁ae
  have h₃ := hW.congr_ae false (fundRestrict M (periodizeST M h₂)) h₂ hm₂ hh₂ h₂ae
  filter_upwards [h₀, h₁', h₂', h₃] with ω h₀ h₁' h₂' h₃
  apply Complex.ext
  · simp [perNoise, cnoise, h₀, h₁']
  · simp [perNoise, cnoise, h₂', h₃]

private theorem windowSigma_mono (P : Measure Ω) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ)
    {I J : Set ℝ} (hIJ : I ⊆ J) : windowSigma P W I ≤ windowSigma P W J := by
  unfold windowSigma
  refine sup_le le_sup_left ?_
  refine iSup_le fun j => iSup_le fun h => iSup_le fun hh => ?_
  have hsupp : Function.support h ⊆ J ×ˢ Set.univ := by
    intro z hz
    exact ⟨hIJ (hh.2 hz).1, Set.mem_univ _⟩
  have hgen : MeasurableSpace.comap (W j h) inferInstance ≤
      (⨆ j' : Bool, ⨆ h' : ℝ × ℝ → ℝ,
        ⨆ (_ : MemLp h' 2 stMeasure ∧ Function.support h' ⊆ J ×ˢ Set.univ),
          MeasurableSpace.comap (W j' h') inferInstance) := by
    exact le_iSup_of_le j <| le_iSup_of_le h <| le_iSup_of_le
      (⟨hh.1, hsupp⟩ : MemLp h 2 stMeasure ∧ Function.support h ⊆ J ×ˢ Set.univ) le_rfl
  exact hgen.trans le_sup_right

/-- Lemma S1.4(c): adjoining a datum independent of the noise to the past preserves independence
from future increments. -/
theorem IsIsonormalPair.indep_comap_sup_windowSigma (hW : IsIsonormalPair P W) {E : Type*}
    [MeasurableSpace E] (ξ : Ω → E) (hξ : Measurable ξ)
    (hind : Indep (MeasurableSpace.comap ξ inferInstance) (windowSigma P W (Set.Ioi 0)) P)
    (s : ℝ) (hs : 0 ≤ s) :
    Indep (MeasurableSpace.comap ξ inferInstance ⊔ windowSigma P W (Set.Ioo 0 s))
      (windowSigma P W (Set.Ioi s)) P := by
  have hprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hsub : windowSigma P W (Set.Ioo 0 s) ⊔ windowSigma P W (Set.Ioi s) ≤
      windowSigma P W (Set.Ioi 0) := by
    refine sup_le (windowSigma_mono P W ?_) (windowSigma_mono P W ?_)
    · intro t ht
      exact ht.1
    · intro t ht
      exact lt_of_le_of_lt hs ht
  have hind' := indep_of_indep_of_le_right hind hsub
  exact @indep_sup_of_indep Ω _ _ _ _ P hprob hξ.comap_le
    (hW.windowSigma_le (Set.Ioo 0 s)) (hW.windowSigma_le (Set.Ioi s)) hind'
    (hW.indep_windowSigma s)

end InfiniteVolume.Stochastic
