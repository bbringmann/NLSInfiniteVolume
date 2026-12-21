module

public import InfiniteVolume.Stochastic.RandomPDE

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import InfiniteVolume.Stochastic.NoiseWindow

/-!
# The stochastic solution map

Measurability, adaptedness, restart, and spatial equivariance (Lemma S6.2).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- Def. S6.1: the solution `ψ = Ψ_M(Φ, z_M[W])` of (eq-psiL) with `β = 0` (extended map). -/
def sheSol {Ω : Type*} (p M : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (Φ : Ω → C(ℝ, ℂ)) (ω : Ω) :
    C(ℝ × ℝ, ℂ) :=
  shePsiExt p M (Φ ω) (linearObject M W ω)

/-- The past σ-algebras `ℱ_s = σ(Φ) ∨ 𝒢_{(0,s)}` (Def. S6.1; for `s = 0`, `σ(Φ) ∨ 𝒩`). -/
@[instance_reducible]
def pastSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ)
    (Φ : Ω → C(ℝ, ℂ)) (s : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap Φ inferInstance ⊔ windowSigma P W (Set.Ioo 0 s)

private theorem timeStop_linSpace (M s : ℝ) (hs : 0 ≤ s) (z : C(ℝ × ℝ, ℂ))
    (hz : z ∈ linSpace M) : timeStop s z ∈ linSpace M := by
  refine ⟨?_, ?_, ?_⟩
  · intro t x
    change z (min t s, x) = z (min (max t 0) s, x)
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht]
    · have ht0 : t ≤ 0 := (lt_of_not_ge ht).le
      rw [min_eq_left (ht0.trans hs), max_eq_right ht0, min_eq_left hs]
      simpa only [max_eq_right ht0] using hz.1 t x
  · intro t x
    exact hz.2.1 (min t s) x
  · intro x
    change z (min 0 s, x) = 0
    rw [min_eq_left hs]
    exact hz.2.2 x

private theorem timeStop_shePsiExt (p M s : ℝ) (hp : 1 < p) (hM : 0 < M) (hs : 0 < s)
    (φ : C(ℝ, ℂ)) (z : C(ℝ × ℝ, ℂ)) (hz : z ∈ linSpace M) :
    timeStop s (shePsiExt p M φ z) = timeStop s (shePsiExt p M φ (timeStop s z)) := by
  have hzs := timeStop_linSpace M s hs.le z hz
  by_cases hφ : φ ∈ perSet M
  · simp only [shePsiExt, hφ, hz, hzs, and_self, ↓reduceIte]
    ext q
    change shePsi p φ z (min q.1 s, q.2) = shePsi p φ (timeStop s z) (min q.1 s, q.2)
    have hpath := (shePsi_spec p M hp hM φ hφ z hz).1
    have hpaths := (shePsi_spec p M hp hM φ hφ (timeStop s z) hzs).1
    rw [hpath.1 (min q.1 s) q.2, hpaths.1 (min q.1 s) q.2]
    apply shePsi_eqOn p M s hp hM hs φ hφ z (timeStop s z) hz hzs
      (fun t ht x => by change z (t, x) = z (min t s, x); rw [min_eq_left ht.2])
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) hs.le⟩
  · simp only [shePsiExt, hφ, false_and, ↓reduceIte]

private theorem timeStop_zero_shePsiExt (p M : ℝ) (hp : 1 < p) (hM : 0 < M)
    (φ : C(ℝ, ℂ)) (z : C(ℝ × ℝ, ℂ)) (hz : z ∈ linSpace M) :
    timeStop 0 (shePsiExt p M φ z) = constPath φ := by
  by_cases hφ : φ ∈ perSet M
  · rw [shePsiExt, ite_eq_left ⟨hφ, hz⟩]
    ext q
    change shePsi p φ z (min q.1 0, q.2) = φ q.2
    have hspec := shePsi_spec p M hp hM φ hφ z hz
    rw [hspec.1.1 (min q.1 0) q.2, max_eq_right (min_le_right _ _)]
    exact congrArg (fun f : C(ℝ, ℂ) => f q.2) hspec.2.1
  · simp only [shePsiExt, hφ, false_and, ↓reduceIte]
    rfl

private theorem continuous_timeStop (s : ℝ) : Continuous (timeStop s) :=
  ContinuousMap.continuous_precomp ⟨fun q : ℝ × ℝ => (min q.1 s, q.2), by fun_prop⟩

private theorem continuous_constPath : Continuous (constPath : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)) :=
  ContinuousMap.continuous_precomp ⟨Prod.snd, continuous_snd⟩

section SolutionMap

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}

/-- Lemma S6.2(a): measurability of the solution. -/
theorem IsIsonormalPair.measurable_sheSol (hW : IsIsonormalPair P W) (p M : ℝ) (hp : 1 < p)
    (hM : 0 < M) (Φ : Ω → C(ℝ, ℂ)) (hΦ : Measurable Φ) : Measurable (sheSol p M W Φ) := by
  have hz : Measurable (linearObject M W) := (hW.measurable_linearObject M hM).1.mono
    (hW.windowSigma_le _) le_rfl
  exact (measurable_shePsiExt p M hp hM).comp (hΦ.prodMk hz)

/-- Lemma S6.2(b) (adaptedness): `ψ|_{[0,s] × ℝ}` is `ℱ_s`-measurable. -/
theorem IsIsonormalPair.measurable_timeStop_sheSol (hW : IsIsonormalPair P W) (p M s : ℝ)
    (hp : 1 < p) (hM : 0 < M) (hs : 0 ≤ s) (Φ : Ω → C(ℝ, ℂ)) (hΦ : Measurable Φ) :
    Measurable[pastSigma P W Φ s] fun ω ↦ timeStop s (sheSol p M W Φ ω) := by
  have _ := hΦ
  have hΦpast : Measurable[pastSigma P W Φ s] Φ :=
    measurable_iff_comap_le.mpr le_sup_left
  by_cases hs0 : s = 0
  · subst s
    have heq : (fun ω => timeStop 0 (sheSol p M W Φ ω)) = fun ω => constPath (Φ ω) := by
      funext ω
      exact timeStop_zero_shePsiExt p M hp hM (Φ ω) (linearObject M W ω)
        (linearObject_mem_linSpace M W ω)
    rw [heq]
    exact continuous_constPath.measurable.comp hΦpast
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hzpast : Measurable[pastSigma P W Φ s] (fun ω => timeStop s (linearObject M W ω)) :=
      (hW.measurable_timeStop_linearObject M s hM hspos).mono le_sup_right le_rfl
    have hm := (continuous_timeStop s).measurable.comp
      ((measurable_shePsiExt p M hp hM).comp (hΦpast.prodMk hzpast))
    have heq : (fun ω => timeStop s (sheSol p M W Φ ω)) =
        fun ω => timeStop s (shePsiExt p M (Φ ω) (timeStop s (linearObject M W ω))) := by
      funext ω
      exact timeStop_shePsiExt p M s hp hM hspos (Φ ω) (linearObject M W ω)
        (linearObject_mem_linSpace M W ω)
    rw [heq]
    exact hm

/-- Lemma S6.2(c) (restart): `ψ(s + ·) = Ψ_M(ψ(s), z_M[θ_s W])` almost surely (for every datum:
off `C_{per,M}` both sides are the constant path). -/
theorem IsIsonormalPair.sheSol_restart (hW : IsIsonormalPair P W) (p M s : ℝ) (hp : 1 < p)
    (hM : 0 < M) (hs : 0 ≤ s) (Φ : Ω → C(ℝ, ℂ)) :
    ∀ᵐ ω ∂P, stShift s 0 (sheSol p M W Φ ω) =
      shePsiExt p M (timeSlice s (sheSol p M W Φ ω)) (linearObject M (shiftNoise s W) ω) := by
  filter_upwards [(hW.zRestart_linearObject M s hM hs).1] with ω hnoise
  have hz := linearObject_mem_linSpace M W ω
  have hzs := linearObject_mem_linSpace M (shiftNoise s W) ω
  by_cases hφ : Φ ω ∈ perSet M
  · have heq : sheSol p M W Φ ω = shePsi p (Φ ω) (linearObject M W ω) := by
      unfold sheSol shePsiExt
      rw [ite_eq_left ⟨hφ, hz⟩]
    rw [heq]
    have hφs : timeSlice s (shePsi p (Φ ω) (linearObject M W ω)) ∈ perSet M :=
      fun x => (shePsi_spec p M hp hM (Φ ω) hφ _ hz).1.2 s x
    rw [shePsiExt, ite_eq_left ⟨hφs, hzs⟩, ← hnoise]
    exact shePsi_restart p M hp hM (Φ ω) hφ _ hz s hs
  · have heq : sheSol p M W Φ ω = constPath (Φ ω) := by
      simp only [sheSol, shePsiExt, hφ, false_and, ↓reduceIte]
    rw [heq]
    have hslice : timeSlice s (constPath (Φ ω)) = Φ ω := by ext x; rfl
    rw [hslice]
    simp only [shePsiExt, hφ, false_and, ↓reduceIte]
    ext q
    change Φ ω (0 + q.2) = Φ ω q.2
    rw [zero_add]

/-- Lemma S6.2(d) (equivariance), for every datum and every `ω`. -/
theorem sheSol_translate (p M a : ℝ) (hp : 1 < p) (hM : 0 < M) (Φ : Ω → C(ℝ, ℂ)) (ω : Ω) :
    stShift 0 a (sheSol p M W Φ ω) =
      shePsiExt p M ((Φ ω).comp (ContinuousMap.addRight a)) (stShift 0 a (linearObject M W ω)) := by
  let z := linearObject M W ω
  have hz := linearObject_mem_linSpace M W ω
  have hzs : stShift 0 a z ∈ linSpace M := by
    refine ⟨?_, ?_, ?_⟩
    · intro t x
      change z (0 + max t 0, a + x) = z (0 + max (max t 0) 0, a + x)
      rw [max_assoc, max_self]
    · intro t x
      change z (0 + max t 0, a + (x + 2 * Real.pi * M)) = z (0 + max t 0, a + x)
      rw [← add_assoc]
      exact hz.2.1 _ _
    · intro x
      change z (0 + max 0 0, a + x) = 0
      simpa only [max_self, zero_add] using hz.2.2 (a + x)
  by_cases hφ : Φ ω ∈ perSet M
  · have hφ' : (Φ ω).comp (ContinuousMap.addRight a) ∈ perSet M := hφ.add_const a
    change stShift 0 a (shePsiExt p M (Φ ω) z) = _
    rw [shePsiExt, ite_eq_left ⟨hφ, hz⟩, shePsiExt, ite_eq_left ⟨hφ', hzs⟩]
    exact shePsi_translate p M a hp hM (Φ ω) hφ z hz
  · have hφ' : (Φ ω).comp (ContinuousMap.addRight a) ∉ perSet M := by
      intro h
      apply hφ
      intro x
      have hh := h (x - a)
      change Φ ω (x - a + 2 * Real.pi * M + a) = Φ ω (x - a + a) at hh
      rw [show x - a + 2 * Real.pi * M + a = x + 2 * Real.pi * M by ring,
        sub_add_cancel] at hh
      exact hh
    change stShift 0 a (shePsiExt p M (Φ ω) z) = _
    simp only [shePsiExt, hφ, hφ', false_and, ↓reduceIte]
    ext q
    change Φ ω (a + q.2) = Φ ω (q.2 + a)
    rw [add_comm]

end SolutionMap

/-- The past σ-algebras lie below the ambient σ-algebra. -/
theorem IsIsonormalPair.pastSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (Φ : Ω → C(ℝ, ℂ))
    (hΦ : Measurable Φ) (s : ℝ) : pastSigma P W Φ s ≤ mΩ := by
  exact sup_le hΦ.comap_le (hW.windowSigma_le _)

end InfiniteVolume.Stochastic
