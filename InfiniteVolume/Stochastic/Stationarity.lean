module

public import InfiniteVolume.Stochastic.Markov
public import InfiniteVolume.Stochastic.Barrier
public import InfiniteVolume.Frozen.Defs.Gibbs
public import Mathlib.Probability.Kernel.Invariance

import InfiniteVolume.Measure.Translation
import InfiniteVolume.Frozen.Prelim.MaximumTail
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.Complex.ExponentialBounds
import InfiniteVolume.Stochastic.NoiseWindow

/-!
# Stationarity and uniform path-window estimates

Proposition S6.4 and Corollary S6.5 of `docs/notes/stochastic-heat-langevin.md`, conditional on
invariance of the initial Gibbs law.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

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

private theorem continuous_stShift (s a : ℝ) : Continuous (stShift s a) :=
  ContinuousMap.continuous_precomp ⟨fun q : ℝ × ℝ => (s + max q.1 0, a + q.2), by fun_prop⟩

private theorem measurable_window_sup (K : Set (ℝ × ℝ)) :
    Measurable (fun ψ : C(ℝ × ℝ, ℂ) => ⨆ q ∈ K, ‖ψ q‖ₑ) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro q
  apply lowerSemicontinuous_iSup
  intro _
  exact ((continuous_eval_const q).enorm).lowerSemicontinuous

private def pathKernel (p M : ℝ) (φ : C(ℝ, ℂ)) : Measure C(ℝ × ℝ, ℂ) :=
  (linLaw M).map fun z => shePsiExt p M φ z

private theorem measurable_pathKernel (p M : ℝ) (hp : 1 < p) (hM : 0 < M) :
    Measurable (pathKernel p M) := by
  let : IsProbabilityMeasure (linLaw M) := linLaw_probability M hM
  apply Measure.measurable_measure.mpr
  intro A hA
  have hm := measurable_shePsiExt p M hp hM
  have he (φ : C(ℝ, ℂ)) : pathKernel p M φ A =
      linLaw M (Prod.mk φ ⁻¹' (fun q => shePsiExt p M q.1 q.2) ⁻¹' A) :=
    Measure.map_apply (hm.comp measurable_prodMk_left) hA
  simp_rw [he]
  exact measurable_measure_prodMk_left (hm hA)

private theorem pathLaw_bind (p M : ℝ) (hp : 1 < p) (hM : 0 < M) (ρ : Measure C(ℝ, ℂ)) :
    shePathLaw p M ρ = ρ.bind (pathKernel p M) := by
  let : IsProbabilityMeasure (linLaw M) := linLaw_probability M hM
  ext A hA
  rw [shePathLaw, Measure.map_apply (measurable_shePsiExt p M hp hM) hA,
    Measure.bind_apply hA (measurable_pathKernel p M hp hM).aemeasurable,
    Measure.prod_apply ((measurable_shePsiExt p M hp hM) hA)]
  apply lintegral_congr
  intro φ
  exact (Measure.map_apply ((measurable_shePsiExt p M hp hM).comp measurable_prodMk_left) hA).symm

/-- Prop. S6.4: `Law(ψ(t)) = μ_M` for every `t ≥ 0`. -/
theorem map_timeSlice_shePathLaw_gibbs (p M t : ℝ) (hp : 1 < p) (hM : 0 < M)
    (hinv : ∀ t, 0 ≤ t → (sheKernel p M t).Invariant (gibbs p M)) (ht : 0 ≤ t) :
    (shePathLaw p M (gibbs p M)).map (timeSlice t) = gibbs p M := by
  let : IsProbabilityMeasure (gibbs p M) := (gibbs_characterization p M hp hM).1
  exact (map_timeSlice_shePathLaw p M t hp hM ht _).trans (hinv t ht)

private theorem restart_pathKernel (p M s : ℝ) (hp : 1 < p) (hM : 0 < M) (hs : 0 ≤ s)
    (φ : C(ℝ, ℂ)) : (pathKernel p M φ).map (stShift s 0) =
      shePathLaw p M (sheKernel p M s φ) := by
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  let Φ : NoiseSpace → C(ℝ, ℂ) := fun _ => φ
  let X := fun ω => timeSlice s (sheSol p M stdNoise Φ ω)
  let Z := linearObject M (shiftNoise s stdNoise)
  have hXp := measurable_slice_past isIsonormalPair_stdNoise p M s hp hM hs Φ measurable_const
  have hX := hXp.mono (isIsonormalPair_stdNoise.pastSigma_le Φ measurable_const s) le_rfl
  have hZp := (isIsonormalPair_stdNoise.zRestart_linearObject M s hM hs).2.1
  have hZ := hZp.mono (isIsonormalPair_stdNoise.windowSigma_le _) le_rfl
  have hind : Indep (MeasurableSpace.comap Φ inferInstance)
      (windowSigma noiseP stdNoise (Ioi 0)) noiseP := by
    rw [show Φ = fun _ : NoiseSpace => φ from rfl, MeasurableSpace.comap_const]
    exact indep_bot_left _
  have hi : IndepFun X Z noiseP := indep_of_indep_of_le
    (isIsonormalPair_stdNoise.indep_comap_sup_windowSigma Φ measurable_const hind s hs)
    hXp.comap_le hZp.comap_le
  have hprod := hi.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable
  have hZmap : noiseP.map Z = linLaw M :=
    (isIsonormalPair_stdNoise.zRestart_linearObject M s hM hs).2.2
  have hXmap : noiseP.map X = sheKernel p M s φ :=
    isIsonormalPair_stdNoise.map_timeSlice_shePsiExt p M s hp hM hs φ
  rw [hZmap, hXmap] at hprod
  have hnoise := measurable_linearObject_ambient isIsonormalPair_stdNoise M hM
  have hφ : Measurable (fun z => shePsiExt p M φ z) :=
    (measurable_shePsiExt p M hp hM).comp measurable_prodMk_left
  have hpath : pathKernel p M φ = noiseP.map (sheSol p M stdNoise Φ) := by
    rw [pathKernel, linLaw, Measure.map_map hφ hnoise]
    rfl
  rw [hpath, Measure.map_map (continuous_stShift s 0).measurable
    (isIsonormalPair_stdNoise.measurable_sheSol p M hp hM Φ measurable_const),
    shePathLaw, ← hprod, Measure.map_map (measurable_shePsiExt p M hp hM) (hX.prodMk hZ)]
  exact Measure.map_congr (isIsonormalPair_stdNoise.sheSol_restart p M s hp hM hs Φ)

private theorem time_stationary (p M s : ℝ) (hp : 1 < p) (hM : 0 < M)
    (hinv : ∀ t, 0 ≤ t → (sheKernel p M t).Invariant (gibbs p M)) (hs : 0 ≤ s) :
    (shePathLaw p M (gibbs p M)).map (stShift s 0) = shePathLaw p M (gibbs p M) := by
  rw [pathLaw_bind p M hp hM, Measure.map_bind
    (measurable_pathKernel p M hp hM).aemeasurable (continuous_stShift s 0).measurable.aemeasurable]
  have he : (fun φ => (pathKernel p M φ).map (stShift s 0)) =
      fun φ => shePathLaw p M (sheKernel p M s φ) := funext (restart_pathKernel p M s hp hM hs)
  rw [he]
  simp_rw [pathLaw_bind p M hp hM]
  rw [← Measure.bind_bind (sheKernel p M s).measurable.aemeasurable
    (measurable_pathKernel p M hp hM).aemeasurable, hinv s hs]

private theorem space_stationary (p M a : ℝ) (hp : 1 < p) (hM : 0 < M) :
    (shePathLaw p M (gibbs p M)).map (stShift 0 a) = shePathLaw p M (gibbs p M) := by
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  let : IsProbabilityMeasure (gibbs p M) := (gibbs_characterization p M hp hM).1
  let T : C(ℝ, ℂ) → C(ℝ, ℂ) := fun φ => φ.comp (ContinuousMap.addRight a)
  let Z := fun ω => stShift 0 a (linearObject M stdNoise ω)
  have hT : Measurable T := (ContinuousMap.continuous_precomp (ContinuousMap.addRight a)).measurable
  have hz := measurable_linearObject_ambient isIsonormalPair_stdNoise M hM
  have hZ : Measurable Z := (continuous_stShift 0 a).measurable.comp hz
  have hTl : (gibbs p M).map T = gibbs p M := map_translate_gibbs p M hp hM a
  have hZl : noiseP.map Z = linLaw M := by
    rw [show Z = stShift 0 a ∘ linearObject M stdNoise from rfl,
      ← Measure.map_map (continuous_stShift 0 a).measurable hz]
    exact map_stShift_linLaw M a hM
  have hpair := Measure.map_prod_map (gibbs p M) noiseP measurable_id hz
  rw [Measure.map_id, show noiseP.map (linearObject M stdNoise) = linLaw M from rfl] at hpair
  have hpair' := Measure.map_prod_map (gibbs p M) noiseP hT hZ
  rw [hTl, hZl] at hpair'
  have hm : Measurable (fun q : C(ℝ, ℂ) × NoiseSpace => shePsiExt p M q.1
      (linearObject M stdNoise q.2)) :=
    (measurable_shePsiExt p M hp hM).comp (measurable_fst.prodMk (hz.comp measurable_snd))
  calc
    _ = ((gibbs p M).prod noiseP).map (fun q => stShift 0 a
        (shePsiExt p M q.1 (linearObject M stdNoise q.2))) := by
      rw [shePathLaw, hpair, Measure.map_map (measurable_shePsiExt p M hp hM)
        (measurable_id.prodMap hz)]
      change (((gibbs p M).prod noiseP).map
        (fun q => shePsiExt p M q.1 (linearObject M stdNoise q.2))).map (stShift 0 a) = _
      rw [Measure.map_map (continuous_stShift 0 a).measurable hm]
      rfl
    _ = ((gibbs p M).prod noiseP).map (fun q => shePsiExt p M (T q.1) (Z q.2)) := by
      apply Measure.map_congr
      exact ae_of_all _ fun q => sheSol_translate p M a hp hM (fun _ => q.1) q.2
    _ = _ := by
      rw [shePathLaw, hpair', Measure.map_map (measurable_shePsiExt p M hp hM) (hT.prodMap hZ)]
      rfl

/-- Prop. S6.4 (stationarity of path windows, given invariance). -/
theorem map_stShift_shePathLaw (p M s a : ℝ) (hp : 1 < p) (hM : 0 < M)
    (hinv : ∀ t, 0 ≤ t → (sheKernel p M t).Invariant (gibbs p M)) (hs : 0 ≤ s) :
    (shePathLaw p M (gibbs p M)).map (stShift s a) = shePathLaw p M (gibbs p M) := by
  have heq : stShift s a = stShift 0 a ∘ stShift s 0 := by
    funext ψ
    ext q
    change ψ (s + max q.1 0, a + q.2) =
      ψ (s + max (0 + max q.1 0) 0, 0 + (a + q.2))
    rw [zero_add, zero_add, max_assoc, max_self]
  rw [heq, ← Measure.map_map (continuous_stShift 0 a).measurable
    (continuous_stShift s 0).measurable, time_stationary p M s hp hM hinv hs,
    space_stationary p M a hp hM]

/-- Cor. S6.5(a): window suprema are stationary in law. -/
theorem shePathLaw_iSup_shift (p M s a : ℝ) (hp : 1 < p) (hM : 0 < M)
    (hinv : ∀ t, 0 ≤ t → (sheKernel p M t).Invariant (gibbs p M)) (hs : 0 ≤ s)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hK0 : K ⊆ Set.Ici 0 ×ˢ Set.univ) (r : ℝ≥0∞) :
    shePathLaw p M (gibbs p M) {ψ | r ≤ ⨆ q ∈ (fun q : ℝ × ℝ ↦ (q.1 + s, q.2 + a)) '' K, ‖ψ q‖ₑ} =
      shePathLaw p M (gibbs p M) {ψ | r ≤ ⨆ q ∈ K, ‖ψ q‖ₑ} := by
  have _ := hK
  have hm : MeasurableSet {ψ : C(ℝ × ℝ, ℂ) | r ≤ ⨆ q ∈ K, ‖ψ q‖ₑ} :=
    measurableSet_le measurable_const (measurable_window_sup K)
  have heq : (stShift s a) ⁻¹' {ψ : C(ℝ × ℝ, ℂ) | r ≤ ⨆ q ∈ K, ‖ψ q‖ₑ} =
      {ψ : C(ℝ × ℝ, ℂ) | r ≤ ⨆ q ∈ (fun q : ℝ × ℝ => (q.1 + s, q.2 + a)) '' K, ‖ψ q‖ₑ} := by
    ext ψ
    change (r ≤ ⨆ q ∈ K, ‖stShift s a ψ q‖ₑ) ↔ _
    have hsup : (⨆ q ∈ K, ‖stShift s a ψ q‖ₑ) =
        ⨆ q ∈ (fun q : ℝ × ℝ => (q.1 + s, q.2 + a)) '' K, ‖ψ q‖ₑ := by
      rw [iSup_image]
      apply iSup_congr
      intro q
      apply iSup_congr
      intro hq
      change ‖ψ (s + max q.1 0, a + q.2)‖ₑ = ‖ψ (q.1 + s, q.2 + a)‖ₑ
      rw [max_eq_left (hK0 hq).1, add_comm s q.1, add_comm a q.2]
    rw [hsup]
    rfl
  rw [← heq, ← Measure.map_apply (continuous_stShift s a).measurable hm,
    map_stShift_shePathLaw p M s a hp hM hinv hs]

private theorem barrier_tail_imp (B A : ℝ) (hB : 0 < B) (hA : 0 ≤ A)
    {S Z : ℝ≥0∞} (hS : S ≤ ENNReal.ofReal B * (1 + Z))
    (hthr : ENNReal.ofReal (B * (1 + A)) ≤ S) : ENNReal.ofReal A ≤ Z := by
  rw [ENNReal.ofReal_mul hB.le, ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one] at hthr
  have hm := hthr.trans hS
  rw [mul_comm (ENNReal.ofReal B) (1 + ENNReal.ofReal A),
    mul_comm (ENNReal.ofReal B) (1 + Z)] at hm
  have ha := (ENNReal.mul_le_mul_iff_left (ne_of_gt (ENNReal.ofReal_pos.mpr hB))
    ENNReal.ofReal_ne_top).mp hm
  exact (ENNReal.add_le_add_iff_left (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).mp ha

private theorem linLaw_box_tail (M lam : ℝ) (hM : 1 ≤ M) (hlam : 1 ≤ lam) :
    linLaw M {z | ENNReal.ofReal (4 * Real.exp 1 * chainC0 * Real.sqrt lam) ≤
      ⨆ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, ‖z q‖ₑ} ≤
        ENNReal.ofReal (4 * Real.exp (-lam)) := by
  have hMp : 0 < M := by linarith
  have hbox := (isIsonormalPair_stdNoise.linearObject_box M hMp 0 (-2) (by norm_num)
    1 4 (by norm_num) (by norm_num)).2 lam hlam
  have hlin : linA M = 16 := by
    rw [linA, max_eq_left (inv_le_one_of_one_le₀ hM), mul_one]
  have he : Real.exp 1 * chainC0 * Real.sqrt (linA M * lam) =
      4 * Real.exp 1 * chainC0 * Real.sqrt lam := by
    rw [hlin, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
    have hh : Real.sqrt (16 : ℝ) = 4 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 16 by norm_num), Real.sqrt_nonneg (16 : ℝ)]
    rw [hh]
    ring
  rw [he] at hbox
  have hE : MeasurableSet {z : C(ℝ × ℝ, ℂ) |
      ENNReal.ofReal (4 * Real.exp 1 * chainC0 * Real.sqrt lam) ≤
        ⨆ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, ‖z q‖ₑ} :=
    measurableSet_le measurable_const (measurable_window_sup _)
  rw [linLaw, Measure.map_apply (measurable_linearObject_ambient isIsonormalPair_stdNoise M hMp) hE]
  simpa only [Nat.cast_one, Nat.cast_ofNat, zero_add, show (-2 : ℝ) + 4 = 2 by norm_num,
    one_mul, Set.preimage_ofPred_eq] using hbox

/-- Cor. S6.5(b) (the unit-box tail for Corollary 3.6; no invariance, any datum law, `M ≥ 1`). -/
theorem shePathLaw_unit_box_tail (p M : ℝ) (hp : 1 < p) (hM : 1 ≤ M) (ρ : Measure C(ℝ, ℂ))
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ φ ∂ρ, φ ∈ perSet M) (lam : ℝ) (hlam : 1 ≤ lam) :
    shePathLaw p M ρ {ψ | ENNReal.ofReal ((barrierCp p + 1) *
        (1 + 4 * Real.exp 1 * chainC0 * Real.sqrt lam)) ≤
          ⨆ q ∈ Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, ‖ψ q‖ₑ} ≤
      ENNReal.ofReal (4 * Real.exp (-lam)) := by
  have hMp : 0 < M := by linarith
  let : IsProbabilityMeasure (linLaw M) := linLaw_probability M hMp
  let A := 4 * Real.exp 1 * chainC0 * Real.sqrt lam
  let B := barrierCp p + 1
  let U : Set C(ℝ × ℝ, ℂ) := {ψ | ENNReal.ofReal (B * (1 + A)) ≤
    ⨆ q ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖ψ q‖ₑ}
  let E : Set C(ℝ × ℝ, ℂ) := {z | ENNReal.ofReal A ≤
    ⨆ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, ‖z q‖ₑ}
  have hA : 0 ≤ A := by dsimp only [A, chainC0]; positivity
  have hB : 0 < B := by
    have hh : (4 : ℝ) ≤ barrierCp p := le_max_left _ _
    dsimp only [B]
    linarith
  have hU : MeasurableSet U := measurableSet_le measurable_const (measurable_window_sup _)
  have hφbound : ∀ᵐ φ ∂ρ, pathKernel p M φ U ≤ linLaw M E := by
    filter_upwards [hρ] with φ hφ
    have hmφ : Measurable (fun z => shePsiExt p M φ z) :=
      (measurable_shePsiExt p M hp hMp).comp measurable_prodMk_left
    rw [pathKernel, Measure.map_apply hmφ hU]
    apply measure_mono_ae
    filter_upwards [linLaw_ae M hMp] with z hz hmem
    have heq : shePsiExt p M φ z = shePsi p φ z := by
      rw [shePsiExt, ite_eq_left ⟨hφ, hz⟩]
    change ENNReal.ofReal (B * (1 + A)) ≤ _ at hmem
    dsimp only at hmem
    rw [heq] at hmem
    exact barrier_tail_imp B A hB hA (shePsi_interior_bound p M hp hMp φ hφ z hz) hmem
  change shePathLaw p M ρ U ≤ _
  rw [pathLaw_bind p M hp hMp,
    Measure.bind_apply hU (measurable_pathKernel p M hp hMp).aemeasurable]
  calc
    _ ≤ ∫⁻ _φ, linLaw M E ∂ρ := lintegral_mono_ae hφbound
    _ = linLaw M E := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := linLaw_box_tail M lam hM hlam

private def box (s a : ℝ) : Set (ℝ × ℝ) := Icc s (s + 1 / 2) ×ˢ Icc (a - 1) (a + 1)

private theorem image_box (s a : ℝ) :
    (fun q : ℝ × ℝ => (q.1 + s, q.2 + a)) '' box 0 0 = box s a := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases hr with ⟨ht, hx⟩
    constructor <;> constructor <;> dsimp only [box] at * <;> linarith [ht.1, ht.2, hx.1, hx.2]
  · intro hq
    refine ⟨(q.1 - s, q.2 - a), ?_, ?_⟩
    · rcases hq with ⟨ht, hx⟩
      constructor <;> constructor <;> dsimp only [box] at * <;> linarith [ht.1, ht.2, hx.1, hx.2]
    · ext <;> dsimp only <;> ring

private theorem shifted_box_tail (p M s a lam : ℝ) (hp : 1 < p) (hM : 1 ≤ M)
    (hinv : ∀ t, 0 ≤ t → (sheKernel p M t).Invariant (gibbs p M)) (hs : 0 ≤ s)
    (hlam : 1 ≤ lam) :
    shePathLaw p M (gibbs p M) {ψ | ENNReal.ofReal ((barrierCp p + 1) *
      (1 + 4 * Real.exp 1 * chainC0 * Real.sqrt lam)) ≤ ⨆ q ∈ box s a, ‖ψ q‖ₑ} ≤
        ENNReal.ofReal (4 * Real.exp (-lam)) := by
  have hMp : 0 < M := by linarith
  let : IsProbabilityMeasure (gibbs p M) := (gibbs_characterization p M hp hMp).1
  have hb := shePathLaw_unit_box_tail p M hp hM (gibbs p M)
    (ae_periodic_gibbs p M hp hMp) lam hlam
  have hcompact : IsCompact (box 0 0) := isCompact_Icc.prod isCompact_Icc
  have hnonneg : box 0 0 ⊆ Ici 0 ×ˢ (univ : Set ℝ) := fun q hq => ⟨hq.1.1, mem_univ _⟩
  have he1 := shePathLaw_iSup_shift p M s a hp hMp hinv hs (box 0 0) hcompact hnonneg
    (ENNReal.ofReal ((barrierCp p + 1) * (1 + 4 * Real.exp 1 * chainC0 * Real.sqrt lam)))
  have he2 := shePathLaw_iSup_shift p M (1 / 2) 0 hp hMp hinv (by norm_num)
    (box 0 0) hcompact hnonneg
    (ENNReal.ofReal ((barrierCp p + 1) * (1 + 4 * Real.exp 1 * chainC0 * Real.sqrt lam)))
  rw [image_box] at he1 he2
  rw [he1, ← he2]
  simpa only [box, add_zero, sub_zero, zero_sub, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    zero_add] using hb

private abbrev CoverIndex (T R : ℝ) := Fin (Nat.ceil (2 * T) + 1) × Fin (Nat.ceil (2 * R) + 1)

private def coverBox (T R : ℝ) (j : CoverIndex T R) : Set (ℝ × ℝ) :=
  box (j.1 / 2) (j.2 - R)

private theorem cover_mem (T R : ℝ) (_hT : 1 ≤ T) (_hR : 10 ≤ R)
    (q : ℝ × ℝ) (hq : q ∈ Icc 0 T ×ˢ Icc (-R) R) :
    ∃ j : CoverIndex T R, q ∈ coverBox T R j := by
  have hi : Nat.floor (2 * q.1) < Nat.ceil (2 * T) + 1 := by
    apply Nat.lt_succ_iff.mpr
    have hh := (Nat.floor_le (show 0 ≤ 2 * q.1 by linarith [hq.1.1])).trans
      ((mul_le_mul_of_nonneg_left hq.1.2 (by norm_num)).trans (Nat.le_ceil (2 * T)))
    exact_mod_cast hh
  have hj : Nat.floor (q.2 + R) < Nat.ceil (2 * R) + 1 := by
    apply Nat.lt_succ_iff.mpr
    have hh := (Nat.floor_le (show 0 ≤ q.2 + R by linarith [hq.2.1])).trans
      ((show q.2 + R ≤ 2 * R by linarith [hq.2.2]).trans (Nat.le_ceil (2 * R)))
    exact_mod_cast hh
  refine ⟨(⟨Nat.floor (2 * q.1), hi⟩, ⟨Nat.floor (q.2 + R), hj⟩), ?_⟩
  change q ∈ box ((Nat.floor (2 * q.1) : ℝ) / 2) ((Nat.floor (q.2 + R) : ℝ) - R)
  have hi1 := Nat.floor_le (show 0 ≤ 2 * q.1 by linarith [hq.1.1])
  have hi2 := Nat.lt_floor_add_one (2 * q.1)
  have hj1 := Nat.floor_le (show 0 ≤ q.2 + R by linarith [hq.2.1])
  have hj2 := Nat.lt_floor_add_one (q.2 + R)
  constructor <;> constructor <;> linarith

private theorem cover_card (T R : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R) :
    (Fintype.card (CoverIndex T R) : ℝ) ≤ 4 * (T + R) ^ 2 := by
  have hT0 : 0 ≤ 2 * T := by linarith
  have hR0 : 0 ≤ 2 * R := by linarith
  have ht := Nat.ceil_lt_add_one hT0
  have hr := Nat.ceil_lt_add_one hR0
  simp only [CoverIndex, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hh := mul_le_mul (show (Nat.ceil (2 * T) : ℝ) + 1 ≤ 2 * T + 2 by linarith)
    (show (Nat.ceil (2 * R) : ℝ) + 1 ≤ 2 * R + 2 by linarith) (by positivity)
    (show 0 ≤ 2 * T + 2 by linarith)
  nlinarith [sq_nonneg (T - R)]

private theorem window_sup_finite (K : Set (ℝ × ℝ)) (hK : IsCompact K) (ψ : C(ℝ × ℝ, ℂ)) :
    (⨆ q ∈ K, ‖ψ q‖ₑ) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ψ.continuous.continuousOn
  have hb : (⨆ q ∈ K, ‖ψ q‖ₑ) ≤ ENNReal.ofReal C := by
    refine iSup_le fun q => iSup_le fun hq => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC q hq)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb

private def windowNorm (K : Set (ℝ × ℝ)) (ψ : C(ℝ × ℝ, ℂ)) : ℝ :=
  (⨆ q ∈ K, ‖ψ q‖ₑ).toReal

private theorem windowNorm_nonneg (K : Set (ℝ × ℝ)) (ψ : C(ℝ × ℝ, ℂ)) :
    0 ≤ windowNorm K ψ := ENNReal.toReal_nonneg

private theorem windowNorm_event (K : Set (ℝ × ℝ)) (hK : IsCompact K) (u : ℝ) (_hu : 0 ≤ u) :
    {ψ : C(ℝ × ℝ, ℂ) | u ≤ |windowNorm K ψ|} = {ψ | ENNReal.ofReal u ≤ ⨆ q ∈ K, ‖ψ q‖ₑ} := by
  ext ψ
  change (u ≤ |windowNorm K ψ|) ↔ _
  rw [abs_of_nonneg (windowNorm_nonneg K ψ)]
  exact (ENNReal.ofReal_le_iff_le_toReal (window_sup_finite K hK ψ)).symm

private theorem pathLaw_probability (p M : ℝ) (hp : 1 < p) (hM : 0 < M)
    (ρ : Measure C(ℝ, ℂ)) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (shePathLaw p M ρ) := by
  let : IsProbabilityMeasure (linLaw M) := linLaw_probability M hM
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_shePsiExt p M hp hM).aemeasurable).mpr inferInstance

private theorem cover_event (T R u : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R)
    (ψ : C(ℝ × ℝ, ℂ)) (he : ENNReal.ofReal u ≤ ⨆ q ∈ Icc 0 T ×ˢ Icc (-R) R, ‖ψ q‖ₑ) :
    u ≤ ⨆ j : CoverIndex T R, |windowNorm (coverBox T R j) ψ| := by
  obtain ⟨q, hq, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show (Icc (0 : ℝ) T ×ˢ Icc (-R) R).Nonempty from
      ⟨(0, 0), by constructor <;> constructor <;> linarith⟩)
    ψ.continuous.norm.continuousOn
  have hsup : (⨆ q ∈ Icc 0 T ×ˢ Icc (-R) R, ‖ψ q‖ₑ) ≤ ENNReal.ofReal ‖ψ q‖ := by
    refine iSup_le fun r => iSup_le fun hr => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hmax hr)
  have huq := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (he.trans hsup)
  obtain ⟨j, hj⟩ := cover_mem T R hT hR q hq
  have hjfin := window_sup_finite (coverBox T R j) (isCompact_Icc.prod isCompact_Icc) ψ
  have hle : ‖ψ q‖ₑ ≤ ⨆ r ∈ coverBox T R j, ‖ψ r‖ₑ :=
    le_iSup_of_le q (le_iSup_of_le hj le_rfl)
  have hreal := ENNReal.toReal_mono hjfin hle
  simp only [enorm_eq_nnnorm, ENNReal.coe_toReal, coe_nnnorm] at hreal
  exact (huq.trans hreal).trans ((le_abs_self _).trans (le_ciSup (Finite.bddAbove_range
    (fun j : CoverIndex T R => |windowNorm (coverBox T R j) ψ|)) j))

private theorem maximum_cover_tail (p M T R lam : ℝ) (hp : 1 < p) (hM : 1 ≤ M)
    (hinv : ∀ t, 0 ≤ t → (sheKernel p M t).Invariant (gibbs p M)) (_hT : 1 ≤ T) (_hR : 10 ≤ R)
    (hlam : 0 < lam) :
    let H := (barrierCp p + 1) * (1 + 4 * Real.exp 1 * chainC0)
    shePathLaw p M (gibbs p M) {ψ |
      H * Real.sqrt (1 + Real.log (Fintype.card (CoverIndex T R)) + lam)
      ≤ ⨆ j : CoverIndex T R, |windowNorm (coverBox T R j) ψ|} ≤
        ENNReal.ofReal (4 * Real.exp (-lam)) := by
  let H := (barrierCp p + 1) * (1 + 4 * Real.exp 1 * chainC0)
  have hB : 0 < barrierCp p + 1 := by
    have hh : (4 : ℝ) ≤ barrierCp p := le_max_left _ _
    linarith
  have hd : 0 ≤ 4 * Real.exp 1 * chainC0 := by dsimp only [chainC0]; positivity
  have hH : 0 < H := mul_pos hB (by positivity)
  let β := H ^ (-2 : ℝ)
  have hβ : 0 < β := Real.rpow_pos_of_pos hH _
  have hcoef : β ^ (-1 / 2 : ℝ) = H := by
    dsimp only [β]
    rw [← Real.rpow_mul hH.le]
    norm_num
  have hMp : 0 < M := by linarith
  let : IsProbabilityMeasure (gibbs p M) := (gibbs_characterization p M hp hMp).1
  let : IsProbabilityMeasure (shePathLaw p M (gibbs p M)) := pathLaw_probability p M hp hMp _
  have hx (u : ℝ) (hu : 0 ≤ u) (j : CoverIndex T R) :
      shePathLaw p M (gibbs p M) {ψ | β ^ (-1 / 2 : ℝ) * (1 + u) ^ (1 / 2 : ℝ) ≤
        |windowNorm (coverBox T R j) ψ|} ≤ ENNReal.ofReal (4 * Real.exp (-1 * u)) := by
    rw [hcoef, ← Real.sqrt_eq_rpow,
      windowNorm_event (coverBox T R j) (isCompact_Icc.prod isCompact_Icc) _
      (mul_nonneg hH.le (Real.sqrt_nonneg _))]
    have hb := shifted_box_tail p M (j.1 / 2) (j.2 - R) (1 + u) hp hM hinv (by positivity)
      (by linarith)
    have hsm : 1 ≤ Real.sqrt (1 + u) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 + u by linarith), Real.sqrt_nonneg (1 + u)]
    have hthr : (barrierCp p + 1) * (1 + 4 * Real.exp 1 * chainC0 * Real.sqrt (1 + u)) ≤
        H * Real.sqrt (1 + u) := by
      dsimp only [H]
      nlinarith
    calc
      _ ≤ shePathLaw p M (gibbs p M) {ψ | ENNReal.ofReal ((barrierCp p + 1) *
          (1 + 4 * Real.exp 1 * chainC0 * Real.sqrt (1 + u))) ≤
            ⨆ q ∈ coverBox T R j, ‖ψ q‖ₑ} :=
        measure_mono fun ψ hψ => (ENNReal.ofReal_le_ofReal hthr).trans hψ
      _ ≤ ENNReal.ofReal (4 * Real.exp (-(1 + u))) := hb
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  have hm := maximum_tail_estimate (shePathLaw p M (gibbs p M))
    (fun j ψ => windowNorm (coverBox T R j) ψ) 1 4 β 1 2 (by norm_num) (by norm_num)
    hβ (by norm_num) (by norm_num) hx lam hlam
  simpa only [hcoef, inv_one, one_mul, neg_one_mul, ← Real.sqrt_eq_rpow] using hm

/-- `measure:cor-Ltx-bound` given invariance (stationarity, the unit-box tail and the frozen
`maximum_tail_estimate`), uniformly in `M ≥ 1` (Deviation 12 in `docs/ERRATA-AND-DEVIATIONS.md`). -/
theorem cor_Ltx_bound_of_invariant (p : ℝ) (hp : 1 < p) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ M : ℝ, 1 ≤ M →
      (∀ t, 0 ≤ t → (sheKernel p M t).Invariant (gibbs p M)) →
      ∀ T R lam : ℝ, 1 ≤ T → 10 ≤ R → 0 < lam →
        shePathLaw p M (gibbs p M) {ψ |
          ENNReal.ofReal (C * (Real.log (T + R) + lam) ^ (1 / 2 : ℝ)) ≤
          ⨆ q ∈ Set.Icc 0 T ×ˢ Set.Icc (-R) R, ‖ψ q‖ₑ} ≤
            ENNReal.ofReal (C * Real.exp (-c * lam)) := by
  let H := (barrierCp p + 1) * (1 + 4 * Real.exp 1 * chainC0)
  have hB : 0 < barrierCp p + 1 := by
    have hh : (4 : ℝ) ≤ barrierCp p := le_max_left _ _
    linarith
  have hH : 0 < H := by dsimp only [H, chainC0]; positivity
  let C := 3 * H + 4
  refine ⟨C, 1, by dsimp only [C]; linarith, zero_lt_one, ?_⟩
  intro M hM hinv T R lam hT hR hlam
  have hS : 0 < T + R := by linarith
  have hlS : 1 ≤ Real.log (T + R) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log hS]
    linarith [Real.exp_one_lt_three]
  have hcard : 0 < (Fintype.card (CoverIndex T R) : ℝ) := by positivity
  have hlN := Real.log_le_log hcard (cover_card T R hT hR)
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hS.ne'), Real.log_pow] at hlN
  norm_num only [Nat.cast_ofNat] at hlN
  have hl4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  have hsquare : 1 + Real.log (Fintype.card (CoverIndex T R)) + lam ≤
      9 * (Real.log (T + R) + lam) := by linarith
  have hsqrt : Real.sqrt (1 + Real.log (Fintype.card (CoverIndex T R)) + lam) ≤
      3 * Real.sqrt (Real.log (T + R) + lam) := by
    have hh := Real.sqrt_le_sqrt hsquare
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)] at hh
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 9 by norm_num), Real.sqrt_nonneg (9 : ℝ)]
    rwa [h9] at hh
  have hthreshold : H * Real.sqrt (1 + Real.log (Fintype.card (CoverIndex T R)) + lam) ≤
      C * Real.sqrt (Real.log (T + R) + lam) := by
    have hh := mul_le_mul_of_nonneg_left hsqrt hH.le
    dsimp only [C]
    nlinarith [Real.sqrt_nonneg (Real.log (T + R) + lam)]
  calc
    _ ≤ shePathLaw p M (gibbs p M) {ψ | H *
        Real.sqrt (1 + Real.log (Fintype.card (CoverIndex T R)) + lam) ≤
          ⨆ j : CoverIndex T R, |windowNorm (coverBox T R j) ψ|} := by
      apply measure_mono
      intro ψ hψ
      have he := cover_event T R (C * (Real.log (T + R) + lam) ^ (1 / 2 : ℝ)) hT hR ψ hψ
      exact hthreshold.trans (by simpa only [Real.sqrt_eq_rpow] using he)
    _ ≤ ENNReal.ofReal (4 * Real.exp (-lam)) := maximum_cover_tail p M T R lam hp hM hinv hT hR hlam
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C]
      rw [neg_one_mul]
      nlinarith [Real.exp_pos (-lam)]

end InfiniteVolume.Stochastic
