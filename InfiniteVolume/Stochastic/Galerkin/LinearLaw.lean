module

public import InfiniteVolume.Stochastic.Galerkin.GalerkinEquation
public import InfiniteVolume.Probability.GaussianFamily
public import InfiniteVolume.Stochastic.HeatSemigroup
import InfiniteVolume.Periodic.FreeField
import InfiniteVolume.Periodic.Measures
import InfiniteVolume.Periodic.Measurability
import InfiniteVolume.Probability.ComplexGaussian
import InfiniteVolume.GFF.Basic
import InfiniteVolume.GFF.Coefficients
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import InfiniteVolume.Stochastic.LinearRestart
import InfiniteVolume.Stochastic.NoiseWindow

/-!
# The law of the linear part

Lemma S9.1 of `docs/notes/stochastic-heat-langevin.md`: convergence of the projected linear objects,
the linear part `ℓ(t)` and its law `𝔤_L`, and the Gaussian `L^{2p}` bound of its high-mode block.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- `S(t)φ` as a continuous function (junk `0` if not continuous; it is for `φ ∈ X`). -/
def heatSlice (t : ℝ) (φ : C(ℝ, ℂ)) : C(ℝ, ℂ) := by
  classical
  exact if h : Continuous (heatSG 1 t ⇑φ) then ⟨_, h⟩ else 0

/-- The linear part `ℓ(t) = S(t)φ₀ + z_L(t)` on `Ω̄` (`0` for `φ₀ ∉ C_{per,L}`) (§9). -/
def linPart (L t : ℝ) (q : NoiseSpace × C(ℝ, ℂ)) : C(ℝ, ℂ) := by
  classical
  exact if q.2 ∈ perSet L then heatSlice t q.2 + timeSlice t (linearObject L stdNoise q.1) else 0

/-- `δ_N = ∑_{n ∉ 𝓘_N} λ_n⁻¹` (§II.0); junk `0` if not summable (never for `L > 0`). -/
def galDelta (L N : ℝ) : ℝ := ∑' k : ℤ, if k ∈ Periodic.modes L N then 0 else (jp (k / L) ^ 2)⁻¹

/-- `σ_N² = (2πL)⁻¹ δ_N` (§II.0). -/
def galSigma2 (L N : ℝ) : ℝ := (2 * Real.pi * L)⁻¹ * galDelta L N

private theorem summable_inv_lambda (L : ℝ) (hL : 0 < L) :
    Summable (fun k : ℤ => (jp ((k : ℝ) / L) ^ 2)⁻¹) := by
  have hs : Summable (fun k : ℤ => jp ((k : ℝ) / L) ^ (-(2 : ℝ))) := by
    apply ((Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).div_const
      (L ^ (-(2 : ℝ)))).of_norm_bounded_eventually
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by rw [jp]; positivity) _)]
    have hkn : (k : ℝ) / L ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hk) hL.ne'
    have hbase : |(k : ℝ) / L| ≤ jp ((k : ℝ) / L) := by
      rw [jp, ← Real.sqrt_sq_eq_abs ((k : ℝ) / L)]
      apply Real.sqrt_le_sqrt
      linarith only [sq_nonneg ((k : ℝ) / L)]
    have h := Real.rpow_le_rpow_of_nonpos (z := -(2 : ℝ)) (abs_pos.mpr hkn) hbase
      (by norm_num)
    rw [abs_div, abs_of_pos hL, Real.div_rpow (abs_nonneg _) hL.le] at h
    exact h
  convert hs using 1
  funext k
  rw [Real.rpow_neg (by rw [jp]; positivity), Real.rpow_two]

theorem tendsto_galDelta (L : ℝ) (hL : 0 < L) :
    Tendsto (fun j : ℕ ↦ galDelta L (2 ^ j)) atTop (𝓝 0) := by
  classical
  have hk (k : ℤ) : Tendsto (fun j : ℕ =>
      if k ∈ Periodic.modes L (2 ^ j) then 0 else (jp (k / L) ^ 2)⁻¹) atTop (𝓝 0) := by
    have he : ∀ᶠ j : ℕ in atTop, |(k : ℝ) / L| < (2 : ℝ) ^ j :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop _
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with j hj
    rw [ite_eq_left ((Periodic.mem_modes L (2 ^ j) hL k).mpr hj)]
  have hb : ∀ᶠ j : ℕ in atTop, ∀ k : ℤ,
      ‖if k ∈ Periodic.modes L (2 ^ j) then (0 : ℝ) else (jp (k / L) ^ 2)⁻¹‖ ≤
        (jp (k / L) ^ 2)⁻¹ := by
    apply Eventually.of_forall
    intro j k
    have hn : 0 ≤ (jp ((k : ℝ) / L) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    by_cases h : k ∈ Periodic.modes L (2 ^ j)
    · rw [ite_eq_left h, norm_zero]
      exact hn
    · rw [ite_eq_right h, Real.norm_eq_abs, abs_of_nonneg hn]
  simpa only [galDelta, tsum_zero] using
    tendsto_tsum_of_dominated_convergence (summable_inv_lambda L hL) hk hb

private def sliceLift (φ : C(ℝ, ℂ)) : C(ℝ × ℝ, ℂ) :=
  ⟨fun q => ((min (max q.1 0) 1 : ℝ) : ℂ) * φ q.2, by fun_prop⟩

private theorem continuous_sliceLift : Continuous sliceLift := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(ℝ, ℂ) × (ℝ × ℝ) =>
    ((min (max p.2.1 0) 1 : ℝ) : ℂ) * p.1 p.2.2)
  exact (by fun_prop : Continuous (fun p : C(ℝ, ℂ) × (ℝ × ℝ) =>
    ((min (max p.2.1 0) 1 : ℝ) : ℂ))).mul (continuous_eval.comp (continuous_fst.prodMk
    (continuous_snd.comp continuous_snd)))

private theorem sliceLift_mem (L : ℝ) (φ : C(ℝ, ℂ)) (hφ : φ ∈ perSet L) :
    sliceLift φ ∈ linSpace L := by
  refine ⟨?_, ?_, ?_⟩
  · intro t x
    simp only [sliceLift, ContinuousMap.coe_mk, max_eq_left (le_max_right t 0)]
  · intro t x
    change ((min (max t 0) 1 : ℝ) : ℂ) * φ (x + 2 * Real.pi * L) = _
    rw [hφ x]
    rfl
  · intro x
    simp [sliceLift]

private def sliceLiftPer (L : ℝ) (φ : perSet L) : linSpace L :=
  ⟨sliceLift φ.1, sliceLift_mem L φ.1 φ.2⟩

private theorem continuous_sliceLiftPer (L : ℝ) : Continuous (sliceLiftPer L) :=
  (continuous_sliceLift.comp continuous_subtype_val).subtype_mk _

private theorem sliceLift_at (φ : C(ℝ, ℂ)) (u x : ℝ) (hu : 1 ≤ u) :
    sliceLift φ (u, x) = φ x := by
  simp [sliceLift, max_eq_left (by linarith : 0 ≤ u), min_eq_right hu]

private theorem heatSG_eq_restart (L t x : ℝ) (hL : 0 < L) (φ : perSet L) :
    heatSG 1 t φ.1 x = φ.1 x - zRestart 1 (sliceLift φ.1) (max t 0, x) := by
  have h := (zRestart_spec L 1 hL (by norm_num)).2.2 _ (sliceLift_mem L φ.1 φ.2)
    (max t 0) (le_max_right _ _) x
  have hf : (fun y => sliceLift φ.1 (1, y)) = φ.1 := by
    funext y
    exact sliceLift_at φ.1 1 y le_rfl
  rw [sliceLift_at φ.1 (1 + max t 0) x (by linarith [le_max_right t 0]), hf] at h
  have he : heatSG 1 t φ.1 x = heatSG 1 (max t 0) φ.1 x := by
    by_cases ht : 0 < t
    · rw [max_eq_left ht.le]
    · simp [heatSG, ht, max_eq_right (le_of_not_gt ht)]
  rw [he, h]
  abel

private theorem continuous_heatSG_periodic (L : ℝ) (hL : 0 < L) :
    Continuous (fun q : perSet L × (ℝ × ℝ) => heatSG 1 q.2.1 q.1.1 q.2.2) := by
  have hr : Continuous (fun φ : perSet L => zRestart 1 (sliceLift φ.1)) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (zRestart_spec L 1 hL (by norm_num)).2.1).comp
      (continuous_sliceLiftPer L)
  have he : Continuous (fun q : perSet L × (ℝ × ℝ) => q.1.1 q.2.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))
  have hR : Continuous (fun q : perSet L × (ℝ × ℝ) =>
      zRestart 1 (sliceLift q.1.1) (max q.2.1 0, q.2.2)) :=
    continuous_eval.comp ((hr.comp continuous_fst).prodMk (by fun_prop))
  convert he.sub hR using 1
  funext q
  exact heatSG_eq_restart L q.2.1 q.2.2 hL q.1

private theorem measurableSet_perSet (L : ℝ) : MeasurableSet (perSet L) := by
  have hc : IsClosed (perSet L) := by
    change IsClosed {φ : C(ℝ, ℂ) | ∀ x, φ (x + 2 * Real.pi * L) = φ x}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (continuous_eval_const _) (continuous_eval_const _)
  exact hc.measurableSet

private theorem heatSlice_eval (L t x : ℝ) (hL : 0 < L) (φ : perSet L) :
    heatSlice t φ.1 x = heatSG 1 t φ.1 x := by
  have hc : Continuous (heatSG 1 t φ.1) :=
    (continuous_heatSG_periodic L hL).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  rw [heatSlice, dite_eq_left hc]
  rfl

private theorem measurable_linPart_eval (L : ℝ) (hL : 0 < L) :
    Measurable (fun r : (NoiseSpace × C(ℝ, ℂ)) × ℝ × ℝ => linPart L r.2.1 r.1 r.2.2) := by
  classical
  let A : Set ((NoiseSpace × C(ℝ, ℂ)) × ℝ × ℝ) := {r | r.1.2 ∈ perSet L}
  have hA : MeasurableSet A :=
    (measurableSet_perSet L).preimage (measurable_snd.comp measurable_fst)
  have hZ : Measurable (linearObject L stdNoise) :=
    (isIsonormalPair_stdNoise.measurable_linearObject L hL).1.mono
      (isIsonormalPair_stdNoise.windowSigma_le (Ioi 0)) le_rfl
  apply measurable_of_restrict_of_restrict_compl hA
  · let f : A → perSet L := fun r => ⟨r.1.1.2, r.2⟩
    have hf : Measurable f :=
      ((measurable_snd.comp measurable_fst).comp measurable_subtype_coe).subtype_mk
    have hq : Measurable (fun r : A => (f r, r.1.2)) :=
      hf.prodMk (measurable_snd.comp measurable_subtype_coe)
    have hh : Measurable (fun r : A => heatSG 1 r.1.2.1 r.1.1.2 r.1.2.2) :=
      (continuous_heatSG_periodic L hL).measurable.comp hq
    have hn : Measurable (fun r : A => linearObject L stdNoise r.1.1.1 r.1.2) :=
      continuous_eval.measurable.comp
        ((hZ.comp ((measurable_fst.comp measurable_fst).comp measurable_subtype_coe)).prodMk
          (measurable_snd.comp measurable_subtype_coe))
    have he : A.domRestrict (fun r => linPart L r.2.1 r.1 r.2.2) =
        (fun r : A => heatSG 1 r.1.2.1 r.1.1.2 r.1.2.2 +
          linearObject L stdNoise r.1.1.1 r.1.2) := by
      funext r
      have hr : r.1.1.2 ∈ perSet L := r.2
      change linPart L r.1.2.1 r.1.1 r.1.2.2 = _
      dsimp only [linPart]
      rw [ite_eq_left hr]
      change heatSlice r.1.2.1 r.1.1.2 r.1.2.2 + _ = _
      rw [heatSlice_eval L r.1.2.1 r.1.2.2 hL (f r)]
      rfl
    rw [he]
    exact hh.add hn
  · have he : Aᶜ.domRestrict (fun r => linPart L r.2.1 r.1 r.2.2) =
        (fun _ : {r // r ∉ A} => (0 : ℂ)) := by
      funext r
      have hr : r.1.1.2 ∉ perSet L := r.2
      change linPart L r.1.2.1 r.1.1 r.1.2.2 = 0
      dsimp only [linPart]
      rw [ite_eq_right hr]
      rfl
    rw [he]
    exact measurable_const

/-- Lemma S9.1(a): measurability of `ℓ`, and its coefficients on `Ω₀ × C_{per,L}`. -/
theorem linPart_spec (L : ℝ) (hL : 0 < L) :
    (∀ t, Measurable (linPart L t)) ∧
      Measurable (fun r : (NoiseSpace × C(ℝ, ℂ)) × ℝ × ℝ ↦ linPart L r.2.1 r.1 r.2.2) ∧
      ∀ᵐ ω ∂noiseP, ∀ φ₀ ∈ perSet L, ∀ t, 0 ≤ t → ∀ k : ℤ,
        Periodic.coeff L k (linPart L t (ω, φ₀)) =
        (Real.exp (-t * jp (k / L) ^ 2) : ℂ) * Periodic.coeff L k φ₀ + ouMode L stdNoise k ω t := by
  refine ⟨?_, measurable_linPart_eval L hL, ?_⟩
  · intro t
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact (measurable_linPart_eval L hL).comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  · filter_upwards [isIsonormalPair_stdNoise.coeff_linearObject L hL] with ω hω
    intro φ hφ t ht k
    have hf : (heatSlice t φ : ℝ → ℂ) = heatSG 1 t φ := by
      funext x
      exact heatSlice_eval L t x hL ⟨φ, hφ⟩
    rw [linPart, ite_eq_left hφ]
    change Periodic.coeff L k (⇑(heatSlice t φ) +
      ⇑(timeSlice t (linearObject L stdNoise ω))) = _
    rw [Periodic.coeff_add L k _ _ (heatSlice t φ).continuous
      (timeSlice t (linearObject L stdNoise ω)).continuous, hf,
      coeff_heatSG L t hL ht φ φ.continuous hφ k]
    exact congrArg ((Real.exp (-t * jp (k / L) ^ 2) : ℂ) * Periodic.coeff L k φ + ·)
      (hω t ht k)

private theorem infinitePi_pair_map {ι : Type*} [Countable ι]
    (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
      (fun p i => (p.1 i, p.2 i)) = Measure.infinitePi (fun i => (μ i).prod (ν i)) := by
  let δ : Fin 2 → ι → Measure ℝ := ![μ, ν]
  let : ∀ b i, IsProbabilityMeasure (δ b i) := by
    intro b i
    fin_cases b <;> dsimp [δ] <;> infer_instance
  let B := Measure.infinitePi (fun b => Measure.infinitePi (δ b))
  have hs : B.map (fun v => (v 0, v 1)) =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
    simpa only [B, Measure.infinitePi_eq_pi, δ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, MeasurableEquiv.piFinTwo_apply] using
      (measurePreserving_piFinTwo (fun b => Measure.infinitePi (δ b))).map_eq
  have hf : B.map (fun v (p : Fin 2 × ι) => v p.1 p.2) =
      Measure.infinitePi (fun p : Fin 2 × ι => δ p.1 p.2) :=
    Measure.infinitePi_map_curry_symm δ
  have ht : (Measure.infinitePi (fun p : Fin 2 × ι => δ p.1 p.2)).map
      (fun v (p : ι × Fin 2) => v (p.2, p.1)) =
      Measure.infinitePi (fun p : ι × Fin 2 => δ p.2 p.1) := by
    convert (Measure.infinitePi_map_piCongrLeft
      (fun p : ι × Fin 2 => δ p.2 p.1) (Equiv.prodComm (Fin 2) ι)) using 1
    congr 1
  have hc : (Measure.infinitePi (fun p : ι × Fin 2 => δ p.2 p.1)).map
      (fun v i b => v (i, b)) =
      Measure.infinitePi (fun i => Measure.infinitePi (fun b => δ b i)) :=
    Measure.infinitePi_map_curry (fun i b => δ b i)
  have hrows : B.map (fun v i b => v b i) =
      Measure.infinitePi (fun i => Measure.infinitePi (fun b => δ b i)) := by
    rw [← hc, ← ht, ← hf, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hp : (Measure.infinitePi (fun i => Measure.infinitePi (fun b => δ b i))).map
      (fun v i => (v i 0, v i 1)) = Measure.infinitePi (fun i => (μ i).prod (ν i)) := by
    calc
      _ = Measure.infinitePi (fun i =>
          (Measure.infinitePi (fun b => δ b i)).map (fun v => (v 0, v 1))) := by
        convert (Measure.infinitePi_map_pi (fun i => Measure.infinitePi (fun b => δ b i))
          (f := fun _ (v : Fin 2 → ℝ) => (v 0, v 1)) (fun _ => by fun_prop)) using 1
      _ = _ := by
        congr 1
        funext i
        simpa only [Measure.infinitePi_eq_pi, δ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, MeasurableEquiv.piFinTwo_apply] using
          (measurePreserving_piFinTwo (fun b => δ b i)).map_eq
  rw [← hs, Measure.map_map (by fun_prop) (by fun_prop), ← hp, ← hrows,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem stdComplex_coords :
    stdComplexGaussian.map (fun z (b : Bool) => reIm b z) =
      Measure.infinitePi (fun _ : Bool => gaussianReal 0 1) := by
  let Q := Measure.infinitePi (fun _ : Bool => gaussianReal 0 1)
  let f : (Bool → ℝ) → ℂ := fun v => ⟨v false, v true⟩
  have hm : Measurable f := by
    change Measurable (fun v : Bool → ℝ =>
      Complex.measurableEquivRealProd.symm (v false, v true))
    exact Complex.measurableEquivRealProd.symm.measurable.comp
      ((measurable_pi_apply false).prodMk (measurable_pi_apply true))
  have hu : Measurable (fun z (b : Bool) => reIm b z) := by
    apply measurable_pi_iff.mpr
    intro b
    cases b <;> dsimp only [reIm] <;> fun_prop
  have hpair : Q.map (fun v => (v false, v true)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    Measure.infinitePi_map_eval_prod (by decide : false ≠ true)
  have hf : Q.map f = stdComplexGaussian := by
    rw [stdComplexGaussian, ← hpair, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hinv : (fun v (b : Bool) => reIm b (f v)) = id := by
    funext v b
    cases b <;> rfl
  rw [← hf, Measure.map_map hu hm]
  change Q.map (fun v b => reIm b (f v)) = Q
  rw [hinv, Measure.map_id]

private def realCoords (g : ℤ → ℂ) (q : ℤ × Bool) : ℝ := reIm q.2 (g q.1)
private theorem measurable_realCoords : Measurable realCoords := by
  apply measurable_pi_iff.mpr
  rintro ⟨k, b⟩
  cases b <;> dsimp only [realCoords, reIm] <;> fun_prop
private theorem realCoords_injective : Function.Injective realCoords := by
  intro f g h
  funext k
  apply Complex.ext
  · exact congrFun h (k, false)
  · exact congrFun h (k, true)
private theorem realCoords_embedding : MeasurableEmbedding realCoords := by
  have hc : Continuous realCoords := by
    apply continuous_pi
    rintro ⟨k, b⟩
    cases b
    · change Continuous (fun g : ℤ → ℂ => (g k).re)
      fun_prop
    · change Continuous (fun g : ℤ → ℂ => (g k).im)
      fun_prop
  exact hc.measurableEmbedding realCoords_injective

private theorem map_realCoords_std :
    (Measure.infinitePi fun _ : ℤ => stdComplexGaussian).map realCoords =
      Measure.infinitePi (fun _ : ℤ × Bool => gaussianReal 0 1) := by
  let f : (ℤ → ℂ) → ℤ → Bool → ℝ := fun g k b => reIm b (g k)
  have hm : Measurable f := by
    apply measurable_pi_iff.mpr
    intro k
    apply measurable_pi_iff.mpr
    intro b
    cases b <;> dsimp only [f, reIm] <;> fun_prop
  have hf : (Measure.infinitePi fun _ : ℤ => stdComplexGaussian).map f =
      Measure.infinitePi (fun _ : ℤ => Measure.infinitePi (fun _ : Bool => gaussianReal 0 1)) := by
    have hh : ∀ k : ℤ, Measurable (fun z (b : Bool) => reIm b z) := by
      intro k
      apply measurable_pi_iff.mpr
      intro b
      cases b <;> dsimp only [reIm] <;> fun_prop
    convert (Measure.infinitePi_map_pi (fun _ : ℤ => stdComplexGaussian) hh) using 1
    simp only [stdComplex_coords]
  rw [← Measure.infinitePi_map_curry_symm (fun (_ : ℤ) (_ : Bool) => gaussianReal 0 1),
    ← hf, Measure.map_map (by fun_prop) hm]
  rfl

private theorem gaussian_pair_sum (v w : ℝ≥0) (a b : ℝ) :
    ((gaussianReal 0 v).prod (gaussianReal 0 w)).map
      (fun p : ℝ × ℝ => a * p.1 + b * p.2) =
      gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * v +
        NNReal.mk (b ^ 2) (sq_nonneg b) * w) := by
  have hX : HasLaw (fun p : ℝ × ℝ => p.1) (gaussianReal 0 v)
      ((gaussianReal 0 v).prod (gaussianReal 0 w)) := measurePreserving_fst.hasLaw
  have hY : HasLaw (fun p : ℝ × ℝ => p.2) (gaussianReal 0 w)
      ((gaussianReal 0 v).prod (gaussianReal 0 w)) := measurePreserving_snd.hasLaw
  have hI : IndepFun (fun p : ℝ × ℝ => a * p.1) (fun p => b * p.2)
      ((gaussianReal 0 v).prod (gaussianReal 0 w)) :=
    indepFun_prod (by fun_prop) (by fun_prop)
  have he := gaussianReal_add_gaussianReal_of_indepFun hI (gaussianReal_const_mul hX a)
    (gaussianReal_const_mul hY b)
  simp only [mul_zero, zero_add] at he
  convert he using 1

private theorem gaussian_vectors_sum {ι : Type*} [Countable ι] (v w : ι → ℝ≥0)
    (a b : ι → ℝ) :
    ((Measure.infinitePi (fun i => gaussianReal 0 (v i))).prod
      (Measure.infinitePi (fun i => gaussianReal 0 (w i)))).map
      (fun p i => a i * p.1 i + b i * p.2 i) =
      Measure.infinitePi (fun i => gaussianReal 0
        (NNReal.mk (a i ^ 2) (sq_nonneg _) * v i + NNReal.mk (b i ^ 2) (sq_nonneg _) * w i)) := by
  let μ := fun i => gaussianReal 0 (v i)
  let ν := fun i => gaussianReal 0 (w i)
  have hmap := infinitePi_pair_map μ ν
  calc
    _ = (((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
        (fun p i => (p.1 i, p.2 i))).map (fun p i => a i * (p i).1 + b i * (p i).2) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [hmap]
      have hm : ∀ i, Measurable (fun p : ℝ × ℝ => a i * p.1 + b i * p.2) := by
        intro i
        fun_prop
      convert (Measure.infinitePi_map_pi (fun i => (μ i).prod (ν i)) hm) using 1
      congr 1
      funext i
      exact (gaussian_pair_sum (v i) (w i) (a i) (b i)).symm

private theorem continuous_scaled (L : ℝ) : Continuous (Periodic.scaledCoeffVec L) :=
  continuous_pi fun k => continuous_const.mul (Periodic.continuous_coeff L k)

private def initReal (L : ℝ) (φ : C(ℝ, ℂ)) := realCoords (Periodic.scaledCoeffVec L φ)
private def noiseReal (L t : ℝ) (ω : NoiseSpace) :=
  realCoords (Periodic.coeffVec L (timeSlice t (linearObject L stdNoise ω)))
private theorem measurable_initReal (L : ℝ) : Measurable (initReal L) := by
  apply measurable_realCoords.comp
  exact (continuous_scaled L).measurable
private theorem initReal_law (L : ℝ) (hL : 0 < L) :
    (gff L).map (initReal L) = Measure.infinitePi (fun _ : ℤ × Bool => gaussianReal 0 1) := by
  change (gff L).map (realCoords ∘ Periodic.scaledCoeffVec L) = _
  rw [← Measure.map_map measurable_realCoords
    (continuous_scaled L).measurable,
    Periodic.map_scaledCoeffVec_gff L hL]
  exact map_realCoords_std
private theorem measurable_noiseReal (L t : ℝ) (hL : 0 < L) : Measurable (noiseReal L t) := by
  have hZ : Measurable (linearObject L stdNoise) :=
    (isIsonormalPair_stdNoise.measurable_linearObject L hL).1.mono
      (isIsonormalPair_stdNoise.windowSigma_le (Ioi 0)) le_rfl
  have hS : Measurable (fun ω => timeSlice t (linearObject L stdNoise ω)) :=
    (ContinuousMap.continuous_precomp (Z := ℂ)
      ⟨fun x : ℝ => (t, x), by fun_prop⟩).measurable.comp hZ
  exact measurable_realCoords.comp ((Periodic.continuous_coeffVec L).measurable.comp hS)
private theorem noiseReal_law (L t : ℝ) (hL : 0 < L) (ht : 0 ≤ t) :
    noiseP.map (noiseReal L t) = Measure.infinitePi (fun q : ℤ × Bool => gaussianReal 0
      (Real.toNNReal ((1 - Real.exp (-2 * jp (q.1 / L) ^ 2 * t)) / jp (q.1 / L) ^ 2))) := by
  have he : noiseReal L t =ᵐ[noiseP] (fun ω (q : ℤ × Bool) =>
      reIm q.2 (ouMode L stdNoise q.1 ω t)) := by
    filter_upwards [isIsonormalPair_stdNoise.coeff_linearObject L hL] with ω hω
    funext q
    exact congrArg (reIm q.2) (hω t ht q.1)
  exact (Measure.map_congr he).trans (isIsonormalPair_stdNoise.map_ouMode L t hL ht)
private theorem stationary_variance (j t : ℝ) (hj : 0 < j) (ht : 0 ≤ t) :
    NNReal.mk (j ^ 2) (sq_nonneg j) * Real.toNNReal ((1 - Real.exp (-2 * j ^ 2 * t)) / j ^ 2) +
      NNReal.mk (Real.exp (-t * j ^ 2) ^ 2) (sq_nonneg _) * 1 = 1 := by
  have he : Real.exp (-t * j ^ 2) ^ 2 = Real.exp (-2 * j ^ 2 * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hn : 0 ≤ (1 - Real.exp (-2 * j ^ 2 * t)) / j ^ 2 := by
    apply div_nonneg _ (sq_nonneg j)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg j]))
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hn,
    NNReal.coe_one, mul_one, he]
  field_simp
  ring

private def combinedReal (L t : ℝ) (q : NoiseSpace × C(ℝ, ℂ)) (i : ℤ × Bool) : ℝ :=
  jp (i.1 / L) * noiseReal L t q.1 i + Real.exp (-t * jp (i.1 / L) ^ 2) * initReal L q.2 i
private theorem combinedReal_law (L t : ℝ) (hL : 0 < L) (ht : 0 ≤ t) :
    (noiseP.prod (gff L)).map (combinedReal L t) =
      Measure.infinitePi (fun _ : ℤ × Bool => gaussianReal 0 1) := by
  have := isProbabilityMeasure_noiseP
  have := isProbabilityMeasure_gff L hL
  let v : ℤ × Bool → ℝ≥0 := fun i => Real.toNNReal
    ((1 - Real.exp (-2 * jp (i.1 / L) ^ 2 * t)) / jp (i.1 / L) ^ 2)
  let a : ℤ × Bool → ℝ := fun i => jp (i.1 / L)
  let b : ℤ × Bool → ℝ := fun i => Real.exp (-t * jp (i.1 / L) ^ 2)
  have hm : Measurable (fun p : (ℤ × Bool → ℝ) × (ℤ × Bool → ℝ) =>
      fun i => a i * p.1 i + b i * p.2 i) := by
    apply measurable_pi_iff.mpr
    intro i
    fun_prop
  calc
    _ = ((noiseP.map (noiseReal L t)).prod ((gff L).map (initReal L))).map
        (fun p i => a i * p.1 i + b i * p.2 i) := by
      rw [Measure.map_prod_map noiseP (gff L) (measurable_noiseReal L t hL)
        (measurable_initReal L), Measure.map_map hm
          ((measurable_noiseReal L t hL).prodMap (measurable_initReal L))]
      rfl
    _ = Measure.infinitePi (fun i => gaussianReal 0
        (NNReal.mk (a i ^ 2) (sq_nonneg _) * v i + NNReal.mk (b i ^ 2) (sq_nonneg _) * 1)) := by
      rw [noiseReal_law L t hL ht, initReal_law L hL]
      exact gaussian_vectors_sum v (fun _ => 1) a b
    _ = _ := by
      congr 1
      funext i
      congr 1
      exact stationary_variance (jp (i.1 / L)) t (by rw [jp]; positivity) ht

private theorem linPart_real_ae (L t : ℝ) (hL : 0 < L) (ht : 0 ≤ t) :
    (fun q => realCoords (Periodic.scaledCoeffVec L (linPart L t q))) =ᵐ[noiseP.prod (gff L)]
      combinedReal L t := by
  have := isProbabilityMeasure_noiseP
  have := isProbabilityMeasure_gff L hL
  have hω := (measurePreserving_fst (μ := noiseP) (ν := gff L)).quasiMeasurePreserving.ae
    (linPart_spec L hL).2.2
  have hφ := (measurePreserving_snd (μ := noiseP) (ν := gff L)).quasiMeasurePreserving.ae
    (ae_periodic_gff L hL)
  have hn := (measurePreserving_fst (μ := noiseP) (ν := gff L)).quasiMeasurePreserving.ae
    (isIsonormalPair_stdNoise.coeff_linearObject L hL)
  filter_upwards [hω, hφ, hn] with q hω hφ hn
  funext i
  have he := hω q.2 hφ t ht i.1
  have hz : Periodic.coeff L i.1 (timeSlice t (linearObject L stdNoise q.1)) =
      ouMode L stdNoise i.1 q.1 t := by
    simpa only [timeSlice, ContinuousMap.coe_comp, ContinuousMap.coe_mk,
      Function.comp_def] using hn t ht i.1
  dsimp only [realCoords, Periodic.scaledCoeffVec, combinedReal, initReal, noiseReal,
    Periodic.coeffVec]
  rw [he, hz]
  cases i.2 <;> simp only [reIm, Bool.false_eq_true, ite_false, ite_true,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring

private theorem periodic_heatSlice (L t : ℝ) (hL : 0 < L) (φ : C(ℝ, ℂ))
    (hφ : φ ∈ perSet L) : Function.Periodic (heatSlice t φ) (2 * Real.pi * L) := by
  classical
  by_cases hc : Continuous (heatSG 1 t φ)
  · rw [heatSlice, dite_eq_left hc]
    change Function.Periodic (heatSG 1 t φ) _
    by_cases ht : 0 < t
    · exact (heatSG_periodic 1 t L hL ht φ φ.continuous hφ).1
    · intro x
      simp only [heatSG, ite_eq_right ht]
      exact hφ x
  · rw [heatSlice, dite_eq_right hc]
    intro x
    rfl
private theorem periodic_linPart (L t : ℝ) (hL : 0 < L) (q : NoiseSpace × C(ℝ, ℂ)) :
    Function.Periodic (linPart L t q) (2 * Real.pi * L) := by
  classical
  by_cases hφ : q.2 ∈ perSet L
  · rw [linPart, ite_eq_left hφ]
    intro x
    change heatSlice t q.2 (x + 2 * Real.pi * L) +
      linearObject L stdNoise q.1 (t, x + 2 * Real.pi * L) = _
    rw [periodic_heatSlice L t hL q.2 hφ x,
      (linearObject_mem_linSpace L stdNoise q.1).2.1 t x]
    rfl
  · rw [linPart, ite_eq_right hφ]
    intro x
    rfl

/-- Lemma S9.1(b): `Law ℓ(t) = 𝔤_L` (the case `F = 0` of Thm. S9). -/
theorem map_linPart (L t : ℝ) (hL : 0 < L) (ht : 0 ≤ t) :
    (noiseP.prod (gff L)).map (linPart L t) = gff L := by
  have hm := (linPart_spec L hL).1 t
  let ρ := (noiseP.prod (gff L)).map (linPart L t)
  have hs : ρ.map (Periodic.scaledCoeffVec L) =
      Measure.infinitePi (fun _ : ℤ => stdComplexGaussian) := by
    apply realCoords_embedding.map_injective
    calc
      _ = (noiseP.prod (gff L)).map
          (fun q => realCoords (Periodic.scaledCoeffVec L (linPart L t q))) := by
        rw [Measure.map_map measurable_realCoords (continuous_scaled L).measurable,
          Measure.map_map (measurable_realCoords.comp (continuous_scaled L).measurable) hm]
        rfl
      _ = (noiseP.prod (gff L)).map (combinedReal L t) :=
        Measure.map_congr (linPart_real_ae L t hL ht)
      _ = _ := (combinedReal_law L t hL ht).trans map_realCoords_std.symm
  apply Periodic.eq_of_map_coeffVec_eq L hL ρ (gff L)
  · have hP : MeasurableSet (perSet L) := by
      have hc : IsClosed (perSet L) := by
        change IsClosed {φ : C(ℝ, ℂ) | ∀ x, φ (x + 2 * Real.pi * L) = φ x}
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_eq (continuous_eval_const _)
          (continuous_eval_const _)
      exact hc.measurableSet
    exact (ae_map_iff hm.aemeasurable hP).mpr
      (Eventually.of_forall (periodic_linPart L t hL))
  · exact ae_periodic_gff L hL
  · let f : (ℤ → ℂ) → ℤ → ℂ := fun g k => g k / (jp (k / L) : ℂ)
    have hmf : Measurable f := by
      apply measurable_pi_iff.mpr
      intro k
      fun_prop
    have hinv : f ∘ Periodic.scaledCoeffVec L = Periodic.coeffVec L := by
      funext φ k
      have hj : (jp (k / L) : ℂ) ≠ 0 := by
        apply Complex.ofReal_ne_zero.mpr
        rw [jp]
        exact (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp [f, Periodic.scaledCoeffVec, Periodic.coeffVec]
      field_simp
    calc
      _ = (ρ.map (Periodic.scaledCoeffVec L)).map f := by
        rw [Measure.map_map hmf (continuous_scaled L).measurable, hinv]
      _ = ((gff L).map (Periodic.scaledCoeffVec L)).map f := by
        rw [hs, Periodic.map_scaledCoeffVec_gff L hL]
      _ = _ := by rw [Measure.map_map hmf (continuous_scaled L).measurable, hinv]

private theorem jp_pos (u : ℝ) : 0 < jp u := by rw [jp]; positivity
private theorem mode_norm_sq (L : ℝ) (hL : 0 < L) (k : ℤ) (x : ℝ) :
    ‖Periodic.mode L k x‖ ^ 2 = (2 * Real.pi * L)⁻¹ := by
  change ‖(((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp ((((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I)‖ ^ 2 = _
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num [Real.rpow_neg_one]
private theorem block_variance_bound (L N x : ℝ) (hL : 0 < L) (S : Finset ℤ)
    (hS : ∀ k ∈ S, k ∉ Periodic.modes L N) :
    (∑ k ∈ S, ‖Periodic.mode L k x / (jp (k / L) : ℂ)‖₊ ^ 2 : ℝ≥0) ≤
      Real.toNNReal (galSigma2 L N) := by
  have hs : Summable (fun k : ℤ =>
      if k ∈ Periodic.modes L N then (0 : ℝ) else (jp (k / L) ^ 2)⁻¹) := by
    apply Summable.of_nonneg_of_le _ _ (summable_inv_lambda L hL)
    · intro k
      split_ifs <;> positivity
    · intro k
      split_ifs
      · positivity
      · exact le_rfl
  have htail : ∑ k ∈ S, (jp (k / L) ^ 2)⁻¹ ≤ galDelta L N := by
    calc
      _ = ∑ k ∈ S, if k ∈ Periodic.modes L N then 0 else (jp (k / L) ^ 2)⁻¹ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [ite_eq_right (hS k hk)]
      _ ≤ _ := hs.sum_le_tsum S (fun k _ => by split_ifs <;> positivity)
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ (by
    unfold galSigma2 galDelta
    positivity)]
  simp only [NNReal.coe_sum, NNReal.coe_pow, coe_nnnorm, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (jp_pos _), div_pow, mode_norm_sq L hL]
  change (∑ k ∈ S, (2 * Real.pi * L)⁻¹ / jp (k / L) ^ 2) ≤ _
  rw [show (∑ k ∈ S, (2 * Real.pi * L)⁻¹ / jp (k / L) ^ 2) =
    (2 * Real.pi * L)⁻¹ * ∑ k ∈ S, (jp (k / L) ^ 2)⁻¹ by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rfl]
  exact mul_le_mul_of_nonneg_left htail (by positivity)

private theorem gaussMoment_nonneg (q : ℝ) (hq : 0 ≤ q) : 0 ≤ gaussAbsMoment q := by
  unfold gaussAbsMoment
  exact (div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by linarith))) (Real.sqrt_pos.mpr Real.pi_pos)).le

private theorem finite_block_moment (p L N x : ℝ) (hp : 1 < p) (hL : 0 < L)
    (S : Finset ℤ) (hS : ∀ k ∈ S, k ∉ Periodic.modes L N) :
    ∫⁻ φ, ‖∑ k ∈ S, Periodic.coeff L k φ * Periodic.mode L k x‖ₑ ^ (2 * p) ∂gff L ≤
      ENNReal.ofReal (2 ^ p * gaussAbsMoment (2 * p) * galSigma2 L N ^ p) := by
  have := isProbabilityMeasure_gff L hL
  let Q := Measure.infinitePi (fun _ : ℤ => stdComplexGaussian)
  let c : ℤ → ℂ := fun k => Periodic.mode L k x / (jp (k / L) : ℂ)
  let Z : (ℤ → ℂ) → ℂ := fun g => ∑ k ∈ S, c k * g k
  have hm : Measurable Z := by
    apply Finset.measurable_fun_sum
    intro k hk
    exact measurable_const.mul (measurable_pi_apply k)
  have he (φ : C(ℝ, ℂ)) : (∑ k ∈ S, Periodic.coeff L k φ * Periodic.mode L k x) =
      Z (Periodic.scaledCoeffVec L φ) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hj : (jp (k / L) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (jp_pos _).ne'
    dsimp [c, Periodic.scaledCoeffVec]
    field_simp
  have hl := lintegral_norm_rpow_le_of_re_im_gaussian Q Z hm (∑ k ∈ S, ‖c k‖₊ ^ 2)
    (map_re_sum_infinitePi S c).1 (map_re_sum_infinitePi S c).2 (2 * p) (by linarith)
  have hsc : Measurable (Periodic.scaledCoeffVec L) :=
    (continuous_pi fun k => continuous_const.mul (Periodic.continuous_coeff L k)).measurable
  calc
    _ = ∫⁻ φ, ‖Z (Periodic.scaledCoeffVec L φ)‖ₑ ^ (2 * p) ∂gff L := by
      apply lintegral_congr
      intro φ
      rw [he φ]
    _ = ∫⁻ g, ‖Z g‖ₑ ^ (2 * p) ∂Q := by
      change _ = ∫⁻ g, ‖Z g‖ₑ ^ (2 * p) ∂(Measure.infinitePi fun _ : ℤ => stdComplexGaussian)
      rw [← Periodic.map_scaledCoeffVec_gff L hL]
      have hF : Measurable (fun g : ℤ → ℂ => ‖Z g‖ₑ ^ (2 * p)) := by fun_prop
      exact (lintegral_map hF hsc).symm
    _ ≤ _ := hl
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hv := block_variance_bound L N x hL S hS
      have hG := gaussMoment_nonneg (2 * p) (by linarith)
      have hvr : ((∑ k ∈ S, ‖c k‖₊ ^ 2 : ℝ≥0) : ℝ) ≤ galSigma2 L N := by
        have h := NNReal.coe_le_coe.mpr hv
        have hσ : 0 ≤ galSigma2 L N := by unfold galSigma2 galDelta; positivity
        simpa only [c, Real.coe_toNNReal (galSigma2 L N) hσ] using h
      rw [show 2 * p / 2 = p by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (NNReal.coe_nonneg _) hvr (by linarith))
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hG)

private theorem proj_difference (L N R x : ℝ) (hL : 0 < L) (hNR : N ≤ R)
    (φ : C(ℝ, ℂ)) :
    Periodic.proj L R φ x - Periodic.proj L N φ x =
      ∑ k ∈ Periodic.modes L R \ Periodic.modes L N,
        Periodic.coeff L k φ * Periodic.mode L k x := by
  classical
  have hsub : Periodic.modes L N ⊆ Periodic.modes L R := by
    intro k hk
    exact (Periodic.mem_modes L R hL k).mpr
      (((Periodic.mem_modes L N hL k).mp hk).trans_le hNR)
  have he (T : ℝ) : Periodic.proj L T φ x =
      ∑ k ∈ Periodic.modes L T, Periodic.coeff L k φ * Periodic.mode L k x := by
    simp [Periodic.proj, Periodic.synthB, Periodic.modeB, smul_eq_mul]
  rw [he R, he N]
  exact (eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hsub)).symm

private theorem gff_tail_moment (p L N x : ℝ) (hp : 1 < p) (hL : 0 < L) :
    ∫⁻ φ, ‖Periodic.proj L N φ x - φ x‖ₑ ^ (2 * p) ∂gff L ≤
      ENNReal.ofReal (2 ^ p * gaussAbsMoment (2 * p) * galSigma2 L N ^ p) := by
  classical
  let f : ℕ → C(ℝ, ℂ) → ℝ≥0∞ := fun m φ =>
    ‖Periodic.proj L (2 ^ m) φ x - Periodic.proj L N φ x‖ₑ ^ (2 * p)
  have hm (m : ℕ) : Measurable (f m) := by
    have hc : Continuous (fun φ : C(ℝ, ℂ) =>
        Periodic.proj L (2 ^ m) φ x - Periodic.proj L N φ x) :=
      ((continuous_eval_const x).comp (Periodic.continuous_proj L (2 ^ m))).sub
        ((continuous_eval_const x).comp (Periodic.continuous_proj L N))
    change Measurable (fun φ : C(ℝ, ℂ) =>
      ‖Periodic.proj L (2 ^ m) φ x - Periodic.proj L N φ x‖ₑ ^ (2 * p))
    have hF : Continuous (fun z : ℂ => ‖z‖ₑ ^ (2 * p)) := by fun_prop
    exact (hF.comp hc).measurable
  have hl : (fun φ : C(ℝ, ℂ) => ‖Periodic.proj L N φ x - φ x‖ₑ ^ (2 * p)) =ᵐ[gff L]
      fun φ => liminf (fun m => f m φ) atTop := by
    filter_upwards [Periodic.ae_tendstoUniformly_proj L hL] with φ hφ
    have hp0 : 0 ≤ 2 * p := by linarith
    have hc : Continuous (fun y : ℂ => ‖y - Periodic.proj L N φ x‖ₑ ^ (2 * p)) := by
      fun_prop
    have hlim := (hc.tendsto (φ x)).comp (hφ.2.tendsto_at x)
    have hval : liminf (fun m => f m φ) atTop =
        ‖φ x - Periodic.proj L N φ x‖ₑ ^ (2 * p) := by
      simpa only [f, Function.comp_def] using hlim.liminf_eq
    rw [hval, enorm_sub_rev]
  have he : ∀ᶠ m : ℕ in atTop, N ≤ (2 : ℝ) ^ m :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop N
  have hb : ∀ᶠ m : ℕ in atTop, ∫⁻ φ, f m φ ∂gff L ≤
      ENNReal.ofReal (2 ^ p * gaussAbsMoment (2 * p) * galSigma2 L N ^ p) := by
    filter_upwards [he] with m hm
    have hS : ∀ k ∈ Periodic.modes L (2 ^ m) \ Periodic.modes L N,
        k ∉ Periodic.modes L N := fun k hk => (Finset.mem_sdiff.mp hk).2
    have h := finite_block_moment p L N x hp hL _ hS
    convert h using 1
    apply lintegral_congr
    intro φ
    rw [← proj_difference L N (2 ^ m) x hL hm φ]
  calc
    _ = ∫⁻ φ, liminf (fun m => f m φ) atTop ∂gff L := lintegral_congr_ae hl
    _ ≤ liminf (fun m => ∫⁻ φ, f m φ ∂gff L) atTop := lintegral_liminf_le hm
    _ ≤ _ := Filter.liminf_le_of_frequently_le' hb.frequently

/-- Lemma S9.1(c): `𝔼|Π_N ℓ(t)(x) - ℓ(t)(x)|^{2p} ≤ C'_p σ_N^{2p}`, `C'_p = 2^p c^G_{2p}`. -/
theorem lintegral_proj_sub_linPart_le (p L N t x : ℝ) (hp : 1 < p) (hL : 0 < L) (hN : 0 < N)
    (ht : 0 ≤ t) :
    ∫⁻ q,
      ‖Periodic.proj L N (linPart L t q) x - linPart L t q x‖ₑ ^ (2 * p) ∂(noiseP.prod (gff L)) ≤
      ENNReal.ofReal (2 ^ p * gaussAbsMoment (2 * p) * galSigma2 L N ^ p) := by
  have _ := hN
  have hc : Continuous (fun φ : C(ℝ, ℂ) => Periodic.proj L N φ x - φ x) :=
    ((continuous_eval_const x).comp (Periodic.continuous_proj L N)).sub (continuous_eval_const x)
  have hm : Measurable (fun φ : C(ℝ, ℂ) => ‖Periodic.proj L N φ x - φ x‖ₑ ^ (2 * p)) := by
    have hF : Continuous (fun z : ℂ => ‖z‖ₑ ^ (2 * p)) := by fun_prop
    exact (hF.comp hc).measurable
  calc
    _ = ∫⁻ φ, ‖Periodic.proj L N φ x - φ x‖ₑ ^ (2 * p) ∂gff L := by
      conv_rhs => rw [← map_linPart L t hL ht]
      exact (lintegral_map hm ((linPart_spec L hL).1 t)).symm
    _ ≤ _ := gff_tail_moment p L N x hp hL

end InfiniteVolume.Stochastic
