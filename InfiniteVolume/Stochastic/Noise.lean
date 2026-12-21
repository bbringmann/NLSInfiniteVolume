/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Modified for the NLSInfiniteVolume project (2026): adapted from RegularityStructures
(commit 280380b), files Phi43/Stochastic/WhiteNoiseLinearity.lean,
Phi43/Stochastic/WhiteNoiseL2.lean, Phi43/Stochastic/WhiteNoiseCovariance.lean,
GlobalPhi43/Markov/WhiteNoiseIndependence.lean; see
THIRD_PARTY/RegularityStructures/RECORD.md.
-/
module

public import InfiniteVolume.Probability.GaussianFamily
public import InfiniteVolume.Probability.Isonormal
public import InfiniteVolume.Probability.ConditionalMarkov

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Data.Fin.VecNotation

/-!
# Space-time white noise as an isonormal pair

Definition S1.1 and Lemma S1.2 of `docs/notes/stochastic-heat-langevin.md`: the canonical isonormal
pair on `L²([0,∞) × ℝ) ⊕ L²([0,∞) × ℝ)`, the complex noise `ζ = W₁ + iW₂` with `E|ζ(h)|² = 2‖h‖²`,
almost-sure linearity, the covariance identities, independence of real and imaginary parts, and the
periodic noises (Lemma S1.7). The time windows and shifts are in `NoiseWindow`, Wiener–Fubini is in
`WienerFubini`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- Lebesgue measure on `(0, ∞) × ℝ`; the noise Hilbert space is
`H = L²(stMeasure)` (§1.1, §C.1). -/
def stMeasure : Measure (ℝ × ℝ) := volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)

/-- Def. S1.1: an *isonormal pair* `W = (W₁, W₂) = (W false, W true)` on `H = L²(stMeasure)`. As in
RS (`IsWhiteNoise`), the family is indexed by all functions and the conditions are imposed on the
square-integrable ones: the values form a centred Gaussian process with covariance
`𝔼[W_j(h) W_{j'}(g)] = δ_{jj'} ⟨h, g⟩_H`. -/
structure IsIsonormalPair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  measurable : ∀ j h, MemLp h 2 stMeasure → Measurable (W j h)
  isGaussianProcess :
    IsGaussianProcess (fun q : Bool × {h : ℝ × ℝ → ℝ // MemLp h 2 stMeasure} ↦ W q.1 q.2.1) P
  integral_eq_zero : ∀ j h, MemLp h 2 stMeasure → ∫ ω, W j h ω ∂P = 0
  integral_mul : ∀ j j' h g, MemLp h 2 stMeasure → MemLp g 2 stMeasure →
    ∫ ω, W j h ω * W j' g ω ∂P = if j = j' then ∫ z, h z * g z ∂stMeasure else 0

/-- The complex noise of a real kernel: `ζ(h) = W₁(h) + i W₂(h)` (Def. S1.1, `h` real). -/
def rnoise {Ω : Type*} (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (h : ℝ × ℝ → ℝ) (ω : Ω) : ℂ :=
  ⟨W false h ω, W true h ω⟩

/-- The complex noise of a complex kernel `h₁ + i h₂`:
`ζ(h₁ + i h₂) = W₁(h₁) - W₂(h₂) + i(W₂(h₁) + W₁(h₂))` (Def. S1.1). -/
def cnoise {Ω : Type*} (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (h₁ h₂ : ℝ × ℝ → ℝ) (ω : Ω) : ℂ :=
  ⟨W false h₁ ω - W true h₂ ω, W true h₁ ω + W false h₂ ω⟩

/-- The canonical noise space: i.i.d. standard Gaussian coordinates indexed by `Bool × ℕ`. -/
abbrev NoiseSpace : Type := Bool × ℕ → ℝ

/-- The canonical noise measure. -/
def noiseP : Measure NoiseSpace := Measure.infinitePi fun _ : Bool × ℕ ↦ gaussianReal 0 1

/-- The canonical isonormal pair on `(NoiseSpace, noiseP)` (junk `0` if there were none; there
is one, `isIsonormalPair_stdNoise`). All volumes are driven by this one noise (§0.2, item 1). -/
def stdNoise : Bool → (ℝ × ℝ → ℝ) → NoiseSpace → ℝ := by
  classical
  exact if h : ∃ W, IsIsonormalPair noiseP W then h.choose else fun _ _ _ ↦ 0

/-- The time window σ-algebra `𝒢_I = σ(W_j(h) : supp h ⊆ I × ℝ) ∨ 𝒩` (Def. S1.3; RS
`noiseWindowSigma`): `𝒢_{(a,b)}` is `I = Ioo a b`, `𝒢_{(s,∞)}` is `I = Ioi s`, `𝒢_∞` is
`I = Ioi 0`. -/
@[instance_reducible]
def windowSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (I : Set ℝ) : MeasurableSpace Ω :=
  nullSigma P ⊔ ⨆ (j : Bool) (h : ℝ × ℝ → ℝ)
    (_ : MemLp h 2 stMeasure ∧ Function.support h ⊆ I ×ˢ Set.univ),
      MeasurableSpace.comap (W j h) inferInstance

/-- `(T_s h)(r, y) = h(r - s, y) 1_{r > s}` (Def. S1.3). -/
def timeShift (s : ℝ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := if s < z.1 then h (z.1 - s, z.2) else 0

/-- `θ_s W = (W₁ ∘ T_s, W₂ ∘ T_s)` (Def. S1.3). -/
def shiftNoise {Ω : Type*} (s : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) :
    Bool → (ℝ × ℝ → ℝ) → Ω → ℝ :=
  fun j h ↦ W j (timeShift s h)

/-- `J_M h = h 1_{[-πM, πM)}(y)` (Def. S1.6 in the form of §C.5). -/
def fundRestrict (M : ℝ) (h : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (Set.univ ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)).indicator h

/-- The periodic noise `ζ_M(h) = ζ(J_M h)` (Def. S1.6). -/
def perNoise {Ω : Type*} (M : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (h₁ h₂ : ℝ × ℝ → ℝ)
    (ω : Ω) : ℂ :=
  cnoise W (fundRestrict M h₁) (fundRestrict M h₂) ω

/-- The periodization `P_M h(r, y) = ∑_m h(r, y + 2πmM)` (Def. S1.6). Junk: `0` where the sum is
not summable (never for kernels with bounded support in `y`). -/
def periodizeST (M : ℝ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑' m : ℤ, h (z.1, z.2 + 2 * Real.pi * m * M)

private structure L2SeparableData : Type where
  unit : Unit
  sep : TopologicalSpace.SeparableSpace (Lp ℝ 2 stMeasure)

private noncomputable def l2SeparableData : L2SeparableData := by
  letI : SFinite stMeasure := by unfold stMeasure; infer_instance
  letI : IsSeparable stMeasure := inferInstance
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact ⟨(), inferInstance⟩

private structure IsonormalPairData : Type where
  W : Bool → (ℝ × ℝ → ℝ) → NoiseSpace → ℝ
  hW : IsIsonormalPair noiseP W

private theorem l2_inner_eq_integral (h g : ℝ × ℝ → ℝ)
    (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure) :
    ⟪hh.toLp h, hg.toLp g⟫_ℝ = ∫ z, h z * g z ∂stMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp, hg.coeFn_toLp] with z hh' hg'
  simp [hh', hg', mul_comm]

private noncomputable def exists_stdNoisePair :
    IsonormalPairData := by
  classical
  letI : TopologicalSpace.SeparableSpace (Lp ℝ 2 stMeasure) := l2SeparableData.sep
  let H := WithLp 2 (Lp ℝ 2 stMeasure × Lp ℝ 2 stMeasure)
  letI : NormedAddCommGroup H := inferInstance
  letI : InnerProductSpace ℝ H := inferInstance
  letI : CompleteSpace H := inferInstance
  letI : TopologicalSpace.SeparableSpace H := inferInstance
  let hXexists :=
    InfiniteVolume.exists_isonormal_infinitePi (H := H) (ι := Bool × ℕ)
  let X : H → NoiseSpace → ℝ := Classical.choose hXexists
  have hXspec := Classical.choose_spec hXexists
  rcases hXspec with ⟨hXm, hXgp, hX0, hXcov⟩
  let emb (j : Bool) (h : {h : ℝ × ℝ → ℝ // MemLp h 2 stMeasure}) : H :=
    if j then WithLp.toLp 2 (0, h.2.toLp h.1)
    else WithLp.toLp 2 (h.2.toLp h.1, 0)
  let W : Bool → (ℝ × ℝ → ℝ) → NoiseSpace → ℝ := fun j h ω =>
    if hh : MemLp h 2 stMeasure then X (emb j ⟨h, hh⟩) ω else 0
  have hW : IsIsonormalPair noiseP W := by
    refine ⟨by dsimp [noiseP]; infer_instance, ?_, ?_, ?_, ?_⟩
    · intro j h hh
      simp only [W, dite_eq_left hh]
      exact hXm _
    · convert hXgp.comp_right
        (fun q : Bool × {h : ℝ × ℝ → ℝ // MemLp h 2 stMeasure} => emb q.1 q.2) using 1
      · ext q
        simp only [W, dite_eq_left q.2.2]
        rfl
      · rfl
    · intro j h hh
      simp only [W, dite_eq_left hh]
      exact hX0 _
    · intro j j' h g hh hg
      simp only [W, dite_eq_left hh, dite_eq_left hg]
      change (∫ ω, X (emb j ⟨h, hh⟩) ω * X (emb j' ⟨g, hg⟩) ω ∂
        (Measure.infinitePi fun _ : Bool × ℕ => gaussianReal 0 1)) = _
      rw [hXcov]
      rw [WithLp.prod_inner_apply]
      cases j <;> cases j'
      · change ⟪hh.toLp h, hg.toLp g⟫_ℝ + ⟪(0 : Lp ℝ 2 stMeasure), 0⟫_ℝ = _
        simp only [inner_zero_left, add_zero]
        exact l2_inner_eq_integral h g hh hg
      · change ⟪hh.toLp h, (0 : Lp ℝ 2 stMeasure)⟫_ℝ +
          ⟪(0 : Lp ℝ 2 stMeasure), hg.toLp g⟫_ℝ = 0
        simp only [inner_zero_right, inner_zero_left, add_zero]
      · change ⟪(0 : Lp ℝ 2 stMeasure), hg.toLp g⟫_ℝ +
          ⟪hh.toLp h, (0 : Lp ℝ 2 stMeasure)⟫_ℝ = 0
        simp only [inner_zero_left, inner_zero_right, add_zero]
      · change ⟪(0 : Lp ℝ 2 stMeasure), 0⟫_ℝ + ⟪hh.toLp h, hg.toLp g⟫_ℝ = _
        simp only [inner_zero_left, zero_add]
        exact l2_inner_eq_integral h g hh hg
  exact ⟨W, hW⟩

/-- SF3 for the pair: construct two independent isonormal processes on `L²(stMeasure)`. -/
theorem isIsonormalPair_stdNoise : IsIsonormalPair noiseP stdNoise := by
  classical
  have hExists : ∃ W, IsIsonormalPair noiseP W :=
    ⟨exists_stdNoisePair.W, exists_stdNoisePair.hW⟩
  change IsIsonormalPair noiseP
    (if h : ∃ W, IsIsonormalPair noiseP W then h.choose else fun _ _ _ ↦ 0)
  rw [dite_eq_left hExists]
  exact hExists.choose_spec

/-- The canonical noise measure is a probability measure. -/
theorem isProbabilityMeasure_noiseP : IsProbabilityMeasure noiseP := by
  dsimp [noiseP]
  infer_instance

private theorem ae_eq_zero_of_integral_sq_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (_hf : Measurable f)
    (hfi : Integrable (fun ω => f ω ^ 2) P) (hzero : ∫ ω, f ω ^ 2 ∂P = 0) :
    f =ᵐ[P] 0 := by
  have hsq : (fun ω => f ω ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (f ω)) hfi).mp hzero
  filter_upwards [hsq] with ω hω
  exact sq_eq_zero_iff.mp (by simpa using hω)

private theorem integral_linear_sq_eq_covariance_sum {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ι : Type*} [Fintype ι] {f : ι → α → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (a : ι → ℝ) :
    ∫ z, (∑ i, a i * f i z) ^ 2 ∂μ =
      ∑ i, ∑ j, a i * a j * ∫ z, f i z * f j z ∂μ := by
  have hpt : ∀ z, (∑ i, a i * f i z) ^ 2 =
      ∑ i, ∑ j, a i * a j * (f i z * f j z) := by
    intro z
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hpt]
  change ∫ z, ∑ i, ∑ j, a i * a j * ((f i * f j) z) ∂μ = _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hf i).integrable_mul (hf j)).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ((hf i).integrable_mul (hf j)).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  simp only [Pi.mul_apply]

private theorem IsIsonormalPair.memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (j : Bool)
    (h : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) : MemLp (W j h) 2 P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval (j, ⟨h, hh⟩)).memLp_two

private theorem integral_mul_linear_combo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g u v : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) (a b c d : ℝ) :
    ∫ ω, (a * f ω + b * g ω) * (c * u ω + d * v ω) ∂P =
      a * c * (∫ ω, f ω * u ω ∂P) + a * d * (∫ ω, f ω * v ω ∂P) +
        b * c * (∫ ω, g ω * u ω ∂P) + b * d * (∫ ω, g ω * v ω ∂P) := by
  have hfu := hf.integrable_mul hu
  have hfv := hf.integrable_mul hv
  have hgu := hg.integrable_mul hu
  have hgv := hg.integrable_mul hv
  calc
    _ = ∫ ω, (a * c) * (f ω * u ω) + (a * d) * (f ω * v ω) +
        (b * c) * (g ω * u ω) + (b * d) * (g ω * v ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [] with ω
      ring
    _ = (∫ ω, (a * c) * (f ω * u ω) ∂P) +
        (∫ ω, (a * d) * (f ω * v ω) ∂P) +
          (∫ ω, (b * c) * (g ω * u ω) ∂P) +
            (∫ ω, (b * d) * (g ω * v ω) ∂P) := by
      have h12 : Integrable (fun ω => (a * c) * (f ω * u ω) +
          (a * d) * (f ω * v ω)) P := (hfu.const_mul _).add (hfv.const_mul _)
      have h123 : Integrable (fun ω => (a * c) * (f ω * u ω) +
          (a * d) * (f ω * v ω) + (b * c) * (g ω * u ω)) P :=
        h12.add (hgu.const_mul _)
      calc
        _ = (∫ ω, (a * c) * (f ω * u ω) + (a * d) * (f ω * v ω) +
            (b * c) * (g ω * u ω) ∂P) + (∫ ω, (b * d) * (g ω * v ω) ∂P) :=
          integral_add h123 (hgv.const_mul _)
        _ = ((∫ ω, (a * c) * (f ω * u ω) + (a * d) * (f ω * v ω) ∂P) +
            (∫ ω, (b * c) * (g ω * u ω) ∂P)) + (∫ ω, (b * d) * (g ω * v ω) ∂P) := by
          congr 1
          exact integral_add' h12 (hgu.const_mul _)
        _ = _ := by
          exact congrArg (fun x : ℝ => x +
            (∫ ω, (b * c) * (g ω * u ω) ∂P) +
            (∫ ω, (b * d) * (g ω * v ω) ∂P))
            (integral_add' (hfu.const_mul _) (hfv.const_mul _))
    _ = _ := by
      simp only [integral_const_mul]

section Isonormal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}

/-- Lemma S1.2(a): almost-sure linearity. -/
theorem IsIsonormalPair.linear_ae (hW : IsIsonormalPair P W) (j : Bool) (a b : ℝ)
    (h g : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure) :
    W j (fun z ↦ a * h z + b * g z) =ᵐ[P] fun ω ↦ a * W j h ω + b * W j g ω := by
  let k : Fin 3 → ℝ × ℝ → ℝ := ![fun z => a * h z + b * g z, h, g]
  let c : Fin 3 → ℝ := ![1, -a, -b]
  let Y : Fin 3 → Ω → ℝ := fun i => W j (k i)
  have hk : ∀ i, MemLp (k i) 2 stMeasure := by
    intro i
    fin_cases i
    · exact (hh.const_mul a).add (hg.const_mul b)
    · exact hh
    · exact hg
  have hY : ∀ i, MemLp (Y i) 2 P := by
    intro i
    exact hW.memLp_two j (k i) (hk i)
  have hDmem : MemLp (fun ω => W j (k 0) ω -
      (a * W j h ω + b * W j g ω)) 2 P := by
    exact (hW.memLp_two j (k 0) (hk 0)).sub
      ((hW.memLp_two j h hh).const_mul a |>.add ((hW.memLp_two j g hg).const_mul b))
  have hDmeas : Measurable (fun ω => W j (k 0) ω -
      (a * W j h ω + b * W j g ω)) := by
    exact (hW.measurable j (k 0) (hk 0)).sub
      ((hW.measurable j h hh).const_mul a |>.add ((hW.measurable j g hg).const_mul b))
  have hKernelZero : ∀ z, (∑ i, c i * k i z) = 0 := by
    intro z
    norm_num [k, c, Fin.sum_univ_succ]
    ring
  have hYcov : ∀ i i', ∫ ω, Y i ω * Y i' ω ∂P =
      ∫ z, k i z * k i' z ∂stMeasure := by
    intro i i'
    simpa only [Y, ite_true] using hW.integral_mul j j (k i) (k i') (hk i) (hk i')
  have hzero : ∫ ω, (W j (k 0) ω -
      (a * W j h ω + b * W j g ω)) ^ 2 ∂P = 0 := by
    calc
      _ = ∫ ω, (∑ i, c i * Y i ω) ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [] with ω
        norm_num [Y, k, c, Fin.sum_univ_succ]
        ring
      _ = ∑ i, ∑ i', c i * c i' * ∫ ω, Y i ω * Y i' ω ∂P :=
        integral_linear_sq_eq_covariance_sum hY c
      _ = ∑ i, ∑ i', c i * c i' * ∫ z, k i z * k i' z ∂stMeasure := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
        rw [hYcov i i']
      _ = ∫ z, (∑ i, c i * k i z) ^ 2 ∂stMeasure :=
        (integral_linear_sq_eq_covariance_sum hk c).symm
      _ = 0 := by
        have hfun : (fun z => (∑ i, c i * k i z) ^ 2) = fun _ => 0 := by
          funext z
          rw [hKernelZero z]
          norm_num
        rw [hfun, integral_zero]
  have hDzero := ae_eq_zero_of_integral_sq_eq_zero hDmeas hDmem.integrable_sq hzero
  filter_upwards [hDzero] with ω hω
  have hω' : W j (fun z => a * h z + b * g z) ω -
      (a * W j h ω + b * W j g ω) = 0 := by
    change W j (fun z => a * h z + b * g z) ω -
      (a * W j h ω + b * W j g ω) = 0 at hω
    exact hω
  exact sub_eq_zero.mp hω'

/-- Lemma S1.2(a): kernels that agree `stMeasure`-a.e. give almost surely equal values. -/
theorem IsIsonormalPair.congr_ae (hW : IsIsonormalPair P W) (j : Bool) (h g : ℝ × ℝ → ℝ)
    (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure) (hhg : h =ᵐ[stMeasure] g) :
    W j h =ᵐ[P] W j g := by
  have hsub : h - g =ᵐ[stMeasure] 0 := by
    filter_upwards [hhg] with z hz
    simp [hz]
  have hsubMem : MemLp (h - g) 2 stMeasure := hh.sub hg
  have hlin := hW.linear_ae j 1 1 (h - g) g hsubMem hg
  have hzero : ∫ z, (h z - g z) ^ 2 ∂stMeasure = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hsub] with z hz
    have hz' : h z - g z = 0 := by simpa only [Pi.sub_apply, Pi.zero_apply] using hz
    rw [hz']
    norm_num
  have hcov := hW.integral_mul j j (h - g) (h - g) hsubMem hsubMem
  have hcov' : ∫ ω, W j (h - g) ω * W j (h - g) ω ∂P =
      ∫ z, (h - g) z * (h - g) z ∂stMeasure := by
    calc
      _ = if j = j then ∫ z, (h - g) z * (h - g) z ∂stMeasure else 0 := hcov
      _ = _ := by rw [ite_eq_left rfl]
  have hWzeroSq : ∫ ω, W j (h - g) ω ^ 2 ∂P = 0 := by
    calc
      _ = ∫ ω, W j (h - g) ω * W j (h - g) ω ∂P := by
        apply integral_congr_ae
        filter_upwards [] with ω
        ring
      _ = ∫ z, (h - g) z * (h - g) z ∂stMeasure := hcov'
      _ = ∫ z, (h z - g z) ^ 2 ∂stMeasure := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [Pi.sub_apply, pow_two]
      _ = 0 := hzero
  have hWzero := ae_eq_zero_of_integral_sq_eq_zero
    (hW.measurable j (h - g) hsubMem) (hW.memLp_two j (h - g) hsubMem).integrable_sq
    hWzeroSq
  filter_upwards [hlin, hWzero] with ω hl hz
  have heq : (fun z => (h - g) z + g z) = h := by
    funext z
    simp only [Pi.sub_apply]
    exact sub_add_cancel (h z) (g z)
  have hl' : W j h ω = W j (h - g) ω + W j g ω := by
    simpa only [heq, one_mul] using hl
  rw [hz] at hl'
  simp only [Pi.zero_apply, zero_add] at hl'
  exact hl'

/-- `ζ(h) = ζ(h + i0)` for real kernels. -/
theorem IsIsonormalPair.rnoise_ae_eq_cnoise (hW : IsIsonormalPair P W) (h : ℝ × ℝ → ℝ)
    (hh : MemLp h 2 stMeasure) : rnoise W h =ᵐ[P] cnoise W h 0 := by
  have _hhmem : MemLp h 2 stMeasure := hh
  let zker : ℝ × ℝ → ℝ := 0
  have hzero : MemLp zker 2 stMeasure := by
    change MemLp (0 : (ℝ × ℝ) → ℝ) 2 stMeasure
    exact MemLp.zero
  have hWzero (j : Bool) : W j 0 =ᵐ[P] 0 := by
    have hmem := hW.memLp_two j zker hzero
    have hcov := hW.integral_mul j j zker zker hzero hzero
    have hsq : ∫ ω, W j 0 ω ^ 2 ∂P = 0 := by
      calc
        _ = ∫ ω, W j 0 ω * W j 0 ω ∂P := by
          apply integral_congr_ae
          filter_upwards [] with ω
          ring
        _ = if j = j then ∫ z, zker z * zker z ∂stMeasure else 0 := hcov
        _ = 0 := by rw [ite_eq_left rfl]; simp [zker]
    exact ae_eq_zero_of_integral_sq_eq_zero
      (hW.measurable j zker hzero) hmem.integrable_sq hsq
  filter_upwards [hWzero false, hWzero true] with ω h0 h1
  apply Complex.ext
  · simp [rnoise, cnoise, h0, h1]
  · simp [rnoise, cnoise, h0, h1]

/-- Lemma S1.2(b): `𝔼[ζ(h) conj ζ(g)] = 2⟨h, g⟩` and `𝔼[ζ(h)ζ(g)] = 0` (complex kernels). -/
theorem IsIsonormalPair.integral_cnoise_mul (hW : IsIsonormalPair P W)
    (h₁ h₂ g₁ g₂ : ℝ × ℝ → ℝ) (hh₁ : MemLp h₁ 2 stMeasure)
    (hh₂ : MemLp h₂ 2 stMeasure) (hg₁ : MemLp g₁ 2 stMeasure)
    (hg₂ : MemLp g₂ 2 stMeasure) :
    ∫ ω, cnoise W h₁ h₂ ω * starRingEnd ℂ (cnoise W g₁ g₂ ω) ∂P =
        2 * (⟨∫ z, h₁ z * g₁ z + h₂ z * g₂ z ∂stMeasure,
          ∫ z, h₂ z * g₁ z - h₁ z * g₂ z ∂stMeasure⟩ : ℂ) ∧
      ∫ ω, cnoise W h₁ h₂ ω * cnoise W g₁ g₂ ω ∂P = 0 := by
  let r₁ : Ω → ℝ := fun ω => W false h₁ ω - W true h₂ ω
  let i₁ : Ω → ℝ := fun ω => W true h₁ ω + W false h₂ ω
  let r₂ : Ω → ℝ := fun ω => W false g₁ ω - W true g₂ ω
  let i₂ : Ω → ℝ := fun ω => W true g₁ ω + W false g₂ ω
  let a : ℝ := ∫ z, h₁ z * g₁ z ∂stMeasure
  let b : ℝ := ∫ z, h₂ z * g₂ z ∂stMeasure
  let c : ℝ := ∫ z, h₂ z * g₁ z ∂stMeasure
  let d : ℝ := ∫ z, h₁ z * g₂ z ∂stMeasure
  have hr₁ : MemLp r₁ 2 P := by
    exact (hW.memLp_two false h₁ hh₁).sub (hW.memLp_two true h₂ hh₂)
  have hi₁ : MemLp i₁ 2 P := by
    exact (hW.memLp_two true h₁ hh₁).add (hW.memLp_two false h₂ hh₂)
  have hr₂ : MemLp r₂ 2 P := by
    exact (hW.memLp_two false g₁ hg₁).sub (hW.memLp_two true g₂ hg₂)
  have hi₂ : MemLp i₂ 2 P := by
    exact (hW.memLp_two true g₁ hg₁).add (hW.memLp_two false g₂ hg₂)
  have h00 : ∫ ω, W false h₁ ω * W false g₁ ω ∂P = a := by
    simpa [a] using hW.integral_mul false false h₁ g₁ hh₁ hg₁
  have h11 : ∫ ω, W true h₂ ω * W true g₂ ω ∂P = b := by
    simpa [b] using hW.integral_mul true true h₂ g₂ hh₂ hg₂
  have h10 : ∫ ω, W true h₂ ω * W false g₁ ω ∂P = 0 := by
    simpa using hW.integral_mul true false h₂ g₁ hh₂ hg₁
  have h01 : ∫ ω, W false h₁ ω * W true g₂ ω ∂P = 0 := by
    simpa using hW.integral_mul false true h₁ g₂ hh₁ hg₂
  have h11' : ∫ ω, W true h₁ ω * W true g₁ ω ∂P = a := by
    simpa [a] using hW.integral_mul true true h₁ g₁ hh₁ hg₁
  have h00' : ∫ ω, W false h₂ ω * W false g₂ ω ∂P = b := by
    simpa [b] using hW.integral_mul false false h₂ g₂ hh₂ hg₂
  have h01' : ∫ ω, W true h₁ ω * W false g₂ ω ∂P = 0 := by
    simpa using hW.integral_mul true false h₁ g₂ hh₁ hg₂
  have h10' : ∫ ω, W false h₂ ω * W true g₁ ω ∂P = 0 := by
    simpa using hW.integral_mul false true h₂ g₁ hh₂ hg₁
  have h00'' : ∫ ω, W false h₁ ω * W false g₂ ω ∂P = d := by
    simpa [d] using hW.integral_mul false false h₁ g₂ hh₁ hg₂
  have h11'' : ∫ ω, W true h₂ ω * W true g₁ ω ∂P = c := by
    simpa [c] using hW.integral_mul true true h₂ g₁ hh₂ hg₁
  have h10'' : ∫ ω, W true h₁ ω * W false g₁ ω ∂P = 0 := by
    simpa using hW.integral_mul true false h₁ g₁ hh₁ hg₁
  have h01'' : ∫ ω, W false h₂ ω * W true g₂ ω ∂P = 0 := by
    simpa using hW.integral_mul false true h₂ g₂ hh₂ hg₂
  have h01'''' : ∫ ω, W false h₁ ω * W true g₁ ω ∂P = 0 := by
    simpa using hW.integral_mul false true h₁ g₁ hh₁ hg₁
  have h10'''' : ∫ ω, W true h₂ ω * W false g₂ ω ∂P = 0 := by
    simpa using hW.integral_mul true false h₂ g₂ hh₂ hg₂
  have h00''' : ∫ ω, W false h₂ ω * W false g₁ ω ∂P = c := by
    simpa [c] using hW.integral_mul false false h₂ g₁ hh₂ hg₁
  have h11''' : ∫ ω, W true h₁ ω * W true g₂ ω ∂P = d := by
    simpa [d] using hW.integral_mul true true h₁ g₂ hh₁ hg₂
  have h01''' : ∫ ω, W true h₁ ω * W false g₁ ω ∂P = 0 := by
    simpa using hW.integral_mul true false h₁ g₁ hh₁ hg₁
  have h10''' : ∫ ω, W false h₂ ω * W true g₂ ω ∂P = 0 := by
    simpa using hW.integral_mul false true h₂ g₂ hh₂ hg₂
  have hrr : ∫ ω, r₁ ω * r₂ ω ∂P = a + b := by
    have h := integral_mul_linear_combo (hW.memLp_two false h₁ hh₁)
        (hW.memLp_two true h₂ hh₂) (hW.memLp_two false g₁ hg₁)
        (hW.memLp_two true g₂ hg₂) 1 (-1) 1 (-1)
    rw [h00, h01, h10, h11] at h
    simpa [r₁, r₂, sub_eq_add_neg] using h
  have hii : ∫ ω, i₁ ω * i₂ ω ∂P = a + b := by
    have h := integral_mul_linear_combo (hW.memLp_two true h₁ hh₁)
        (hW.memLp_two false h₂ hh₂) (hW.memLp_two true g₁ hg₁)
        (hW.memLp_two false g₂ hg₂) 1 1 1 1
    rw [h11', h10', h01', h00'] at h
    simpa [i₁, i₂] using h
  have hri : ∫ ω, r₁ ω * i₂ ω ∂P = d - c := by
    have h := integral_mul_linear_combo (hW.memLp_two false h₁ hh₁)
        (hW.memLp_two true h₂ hh₂) (hW.memLp_two true g₁ hg₁)
        (hW.memLp_two false g₂ hg₂) 1 (-1) 1 1
    rw [h01'''', h00'', h11'', h10''''] at h
    simpa [r₁, i₂, sub_eq_add_neg] using h
  have hir : ∫ ω, i₁ ω * r₂ ω ∂P = c - d := by
    have h := integral_mul_linear_combo (hW.memLp_two true h₁ hh₁)
        (hW.memLp_two false h₂ hh₂) (hW.memLp_two false g₁ hg₁)
        (hW.memLp_two true g₂ hg₂) 1 1 1 (-1)
    rw [h01''', h00''', h11''', h10'''] at h
    calc
      _ = -d + c := by simpa [i₁, r₂, sub_eq_add_neg] using h
      _ = c - d := by ring
  have hA : ∫ z, h₁ z * g₁ z + h₂ z * g₂ z ∂stMeasure = a + b := by
    simpa [a, b] using
      (integral_add (hh₁.integrable_mul hg₁) (hh₂.integrable_mul hg₂))
  have hB : ∫ z, h₂ z * g₁ z - h₁ z * g₂ z ∂stMeasure = c - d := by
    simpa [c, d] using
      (integral_sub (hh₂.integrable_mul hg₁) (hh₁.integrable_mul hg₂))
  have hZ₁ : MemLp (cnoise W h₁ h₂) 2 P := by
    apply (memLp_re_im_iff).1
    exact ⟨by simpa [cnoise, r₁] using hr₁, by simpa [cnoise, i₁] using hi₁⟩
  have hZ₂ : MemLp (cnoise W g₁ g₂) 2 P := by
    apply (memLp_re_im_iff).1
    exact ⟨by simpa [cnoise, r₂] using hr₂, by simpa [cnoise, i₂] using hi₂⟩
  have hconj : Integrable
      (fun ω => cnoise W h₁ h₂ ω * starRingEnd ℂ (cnoise W g₁ g₂ ω)) P := by
    exact hZ₁.integrable_mul hZ₂.star
  have hprod : Integrable (fun ω => cnoise W h₁ h₂ ω * cnoise W g₁ g₂ ω) P :=
    hZ₁.integrable_mul hZ₂
  constructor
  · apply Complex.ext
    · calc
        Complex.re (∫ ω, cnoise W h₁ h₂ ω *
            starRingEnd ℂ (cnoise W g₁ g₂ ω) ∂P) =
            ∫ ω, (r₁ ω * r₂ ω + i₁ ω * i₂ ω) ∂P := by
          change RCLike.re (∫ ω, cnoise W h₁ h₂ ω *
            starRingEnd ℂ (cnoise W g₁ g₂ ω) ∂P) = _
          rw [← integral_re hconj]
          apply integral_congr_ae
          filter_upwards [] with ω
          simp [cnoise, r₁, i₁, r₂, i₂]
          ring
        _ = 2 * (a + b) := by
          calc
            _ = (∫ ω, r₁ ω * r₂ ω ∂P) + (∫ ω, i₁ ω * i₂ ω ∂P) := by
              simpa only [Pi.add_apply, Pi.mul_apply] using
                (integral_add (hr₁.integrable_mul hr₂) (hi₁.integrable_mul hi₂))
            _ = 2 * (a + b) := by rw [hrr, hii]; ring
        _ = Complex.re (2 * (⟨∫ z, h₁ z * g₁ z + h₂ z * g₂ z ∂stMeasure,
            ∫ z, h₂ z * g₁ z - h₁ z * g₂ z ∂stMeasure⟩ : ℂ)) := by
          simp [hA]
    · calc
        Complex.im (∫ ω, cnoise W h₁ h₂ ω *
            starRingEnd ℂ (cnoise W g₁ g₂ ω) ∂P) =
            ∫ ω, (i₁ ω * r₂ ω - r₁ ω * i₂ ω) ∂P := by
          change RCLike.im (∫ ω, cnoise W h₁ h₂ ω *
            starRingEnd ℂ (cnoise W g₁ g₂ ω) ∂P) = _
          rw [← integral_im hconj]
          apply integral_congr_ae
          filter_upwards [] with ω
          simp [cnoise, r₁, i₁, r₂, i₂]
          ring
        _ = 2 * (c - d) := by
          calc
            _ = (∫ ω, i₁ ω * r₂ ω ∂P) - (∫ ω, r₁ ω * i₂ ω ∂P) := by
              simpa only [Pi.sub_apply, Pi.mul_apply] using
                (integral_sub (hi₁.integrable_mul hr₂) (hr₁.integrable_mul hi₂))
            _ = 2 * (c - d) := by rw [hir, hri]; ring
        _ = Complex.im (2 * (⟨∫ z, h₁ z * g₁ z + h₂ z * g₂ z ∂stMeasure,
            ∫ z, h₂ z * g₁ z - h₁ z * g₂ z ∂stMeasure⟩ : ℂ)) := by
          simp [hB]
  · apply Complex.ext
    · calc
        Complex.re (∫ ω, cnoise W h₁ h₂ ω * cnoise W g₁ g₂ ω ∂P) =
            ∫ ω, (r₁ ω * r₂ ω - i₁ ω * i₂ ω) ∂P := by
          change RCLike.re (∫ ω, cnoise W h₁ h₂ ω * cnoise W g₁ g₂ ω ∂P) = _
          rw [← integral_re hprod]
          apply integral_congr_ae
          filter_upwards [] with ω
          simp [cnoise, r₁, i₁, r₂, i₂]
        _ = 0 := by
          calc
            _ = (∫ ω, r₁ ω * r₂ ω ∂P) - (∫ ω, i₁ ω * i₂ ω ∂P) := by
              simpa only [Pi.sub_apply, Pi.mul_apply] using
                (integral_sub (hr₁.integrable_mul hr₂) (hi₁.integrable_mul hi₂))
            _ = 0 := by rw [hrr, hii]; ring
        _ = Complex.re 0 := by simp
    · calc
        Complex.im (∫ ω, cnoise W h₁ h₂ ω * cnoise W g₁ g₂ ω ∂P) =
            ∫ ω, (r₁ ω * i₂ ω + i₁ ω * r₂ ω) ∂P := by
          change RCLike.im (∫ ω, cnoise W h₁ h₂ ω * cnoise W g₁ g₂ ω ∂P) = _
          rw [← integral_im hprod]
          apply integral_congr_ae
          filter_upwards [] with ω
          simp [cnoise, r₁, i₁, r₂, i₂]
        _ = 0 := by
          calc
            _ = (∫ ω, r₁ ω * i₂ ω ∂P) + (∫ ω, i₁ ω * r₂ ω ∂P) := by
              simpa only [Pi.add_apply, Pi.mul_apply] using
                (integral_add (hr₁.integrable_mul hi₂) (hi₁.integrable_mul hr₂))
            _ = 0 := by rw [hri, hir]; ring
        _ = Complex.im 0 := by simp

/-- Lemma S1.7(a): `ζ_M` is a periodic complex white noise (covariance on the fundamental
domain). -/
theorem IsIsonormalPair.integral_perNoise_mul (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (h₁ h₂ g₁ g₂ : ℝ × ℝ → ℝ) (hh₁ : MemLp (fundRestrict M h₁) 2 stMeasure)
    (hh₂ : MemLp (fundRestrict M h₂) 2 stMeasure) (hg₁ : MemLp (fundRestrict M g₁) 2 stMeasure)
    (hg₂ : MemLp (fundRestrict M g₂) 2 stMeasure) :
    ∫ ω, perNoise M W h₁ h₂ ω * starRingEnd ℂ (perNoise M W g₁ g₂ ω) ∂P =
        2 * (⟨∫ z in Set.univ ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M),
            h₁ z * g₁ z + h₂ z * g₂ z ∂stMeasure,
          ∫ z in Set.univ ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M),
            h₂ z * g₁ z - h₁ z * g₂ z ∂stMeasure⟩ : ℂ) ∧
      ∫ ω, perNoise M W h₁ h₂ ω * perNoise M W g₁ g₂ ω ∂P = 0 := by
  have _hM' : 0 < M := hM
  have hbase := hW.integral_cnoise_mul
    (fundRestrict M h₁) (fundRestrict M h₂) (fundRestrict M g₁) (fundRestrict M g₂)
    hh₁ hh₂ hg₁ hg₂
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ico
  have hA : ∫ z, fundRestrict M h₁ z * fundRestrict M g₁ z +
        fundRestrict M h₂ z * fundRestrict M g₂ z ∂stMeasure =
      ∫ z in S, h₁ z * g₁ z + h₂ z * g₂ z ∂stMeasure := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : z ∈ S <;> simp [fundRestrict, S, hz]
  have hB : ∫ z, fundRestrict M h₂ z * fundRestrict M g₁ z -
        fundRestrict M h₁ z * fundRestrict M g₂ z ∂stMeasure =
      ∫ z in S, h₂ z * g₁ z - h₁ z * g₂ z ∂stMeasure := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : z ∈ S <;> simp [fundRestrict, S, hz]
  constructor
  · simpa only [perNoise, hA, hB, S] using hbase.1
  · simpa only [perNoise] using hbase.2

/-- Lemma S1.2(b) for real kernels: `𝔼[ζ(h) conj ζ(g)] = 2⟨h, g⟩`, `𝔼[ζ(h)ζ(g)] = 0`. -/
theorem IsIsonormalPair.integral_rnoise_mul (hW : IsIsonormalPair P W) (h g : ℝ × ℝ → ℝ)
    (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure) :
    ∫ ω, rnoise W h ω * starRingEnd ℂ (rnoise W g ω) ∂P = 2 * ∫ z, h z * g z ∂stMeasure ∧
      ∫ ω, rnoise W h ω * rnoise W g ω ∂P = 0 := by
  let z : ℝ × ℝ → ℝ := 0
  have hz : MemLp z 2 stMeasure := by
    change MemLp (0 : (ℝ × ℝ) → ℝ) 2 stMeasure
    exact MemLp.zero
  have he : rnoise W h =ᵐ[P] cnoise W h z := hW.rnoise_ae_eq_cnoise h hh
  have he' : rnoise W g =ᵐ[P] cnoise W g z := hW.rnoise_ae_eq_cnoise g hg
  have hcov := hW.integral_cnoise_mul h z g z hh hz hg hz
  have hconj :
      (fun ω => rnoise W h ω * starRingEnd ℂ (rnoise W g ω)) =ᵐ[P]
        fun ω => cnoise W h z ω * starRingEnd ℂ (cnoise W g z ω) := by
    filter_upwards [he, he'] with ω hh' hg'
    rw [hh', hg']
  have hprod :
      (fun ω => rnoise W h ω * rnoise W g ω) =ᵐ[P]
        fun ω => cnoise W h z ω * cnoise W g z ω := by
    filter_upwards [he, he'] with ω hh' hg'
    rw [hh', hg']
  constructor
  · calc
      _ = ∫ ω, cnoise W h z ω * starRingEnd ℂ (cnoise W g z ω) ∂P :=
        integral_congr_ae hconj
      _ = 2 * (⟨∫ z, h z * g z ∂stMeasure, 0⟩ : ℂ) := by
        simpa [z] using hcov.1
      _ = 2 * ((∫ z, h z * g z ∂stMeasure : ℝ) : ℂ) := by
        apply congrArg (fun q : ℂ => (2 : ℂ) * q)
        apply Complex.ext
        · simp
        · simp
  · calc
      _ = ∫ ω, cnoise W h z ω * cnoise W g z ω ∂P :=
        integral_congr_ae hprod
      _ = 0 := hcov.2

/-- Lemma S1.2(c): `𝔼|ζ(h) - ζ(g)|² = 2‖h - g‖²`, hence `L²(P)`-continuity of the noise. -/
theorem IsIsonormalPair.lintegral_norm_rnoise_sub_sq (hW : IsIsonormalPair P W)
    (h g : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure) :
    ∫⁻ ω, ‖rnoise W h ω - rnoise W g ω‖ₑ ^ 2 ∂P = 2 * eLpNorm (h - g) 2 stMeasure ^ 2 := by
  let f : ℝ × ℝ → ℝ := h - g
  have hf : MemLp f 2 stMeasure := hh.sub hg
  have hfEq : f = fun z => h z + -g z := by
    funext z
    simp [f, sub_eq_add_neg]
  have hreal : W false f =ᵐ[P] fun ω => W false h ω + -W false g ω := by
    simpa only [hfEq, one_mul, neg_one_mul] using hW.linear_ae false 1 (-1) h g hh hg
  have himag : W true f =ᵐ[P] fun ω => W true h ω + -W true g ω := by
    simpa only [hfEq, one_mul, neg_one_mul] using hW.linear_ae true 1 (-1) h g hh hg
  have hnoise : (fun ω => rnoise W h ω - rnoise W g ω) =ᵐ[P]
      fun ω => rnoise W f ω := by
    filter_upwards [hreal, himag] with ω hRe hIm
    apply Complex.ext
    · simpa [rnoise, sub_eq_add_neg] using hRe.symm
    · simpa [rnoise, sub_eq_add_neg] using hIm.symm
  have hZmem : MemLp (rnoise W f) 2 P := by
    apply (memLp_re_im_iff).1
    exact ⟨hW.memLp_two false f hf, hW.memLp_two true f hf⟩
  have hNormInt : Integrable (fun ω => ‖rnoise W f ω‖ ^ 2) P :=
    hZmem.integrable_norm_pow (by norm_num)
  have hNormLin : ∫⁻ ω, ‖rnoise W f ω‖ₑ ^ 2 ∂P =
      ENNReal.ofReal (∫ ω, ‖rnoise W f ω‖ ^ 2 ∂P) := by
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (‖rnoise W f ω‖ ^ 2) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [] with ω
        simp
      _ = ENNReal.ofReal (∫ ω, ‖rnoise W f ω‖ ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hNormInt
          (Eventually.of_forall fun ω => sq_nonneg (‖rnoise W f ω‖))).symm
  have hCov := hW.integral_rnoise_mul f f hf hf
  have hComplex : ∫ ω, (‖rnoise W f ω‖ ^ 2 : ℂ) ∂P =
      2 * ((∫ z, f z * f z ∂stMeasure : ℝ) : ℂ) := by
    calc
      _ = ∫ ω, rnoise W f ω * starRingEnd ℂ (rnoise W f ω) ∂P := by
        apply integral_congr_ae
        filter_upwards [] with ω
        simp [Complex.mul_conj']
      _ = 2 * ((∫ z, f z * f z ∂stMeasure : ℝ) : ℂ) := hCov.1
  have hRealMoment : ∫ ω, ‖rnoise W f ω‖ ^ 2 ∂P =
      2 * ∫ z, f z * f z ∂stMeasure := by
    have hIntCast : Integrable (fun ω => (‖rnoise W f ω‖ ^ 2 : ℂ)) P := by
      convert hNormInt.ofReal using 1
      funext ω
      exact (Complex.ofReal_pow (‖rnoise W f ω‖) 2).symm
    calc
      _ = ∫ ω, Complex.re (‖rnoise W f ω‖ ^ 2 : ℂ) ∂P := by
        apply integral_congr_ae
        filter_upwards [] with ω
        simp [pow_two, Complex.mul_re]
      _ = Complex.re (∫ ω, (‖rnoise W f ω‖ ^ 2 : ℂ) ∂P) := integral_re hIntCast
      _ = Complex.re (2 * ((∫ z, f z * f z ∂stMeasure : ℝ) : ℂ)) :=
        congrArg Complex.re hComplex
      _ = 2 * ∫ z, f z * f z ∂stMeasure := by simp
  have hLpSq : eLpNorm f 2 stMeasure ^ 2 =
      ENNReal.ofReal (∫ z, f z * f z ∂stMeasure) := by
    calc
      _ = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂stMeasure := by
        simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := f) (p := 2)
          (by norm_num) hf.aestronglyMeasurable)
      _ = ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂stMeasure := by
        apply lintegral_congr_ae
        filter_upwards [] with z
        rw [Real.enorm_eq_ofReal_abs]
        calc
          _ = ENNReal.ofReal |f z| * ENNReal.ofReal |f z| := by rw [pow_two]
          _ = ENNReal.ofReal (|f z| * |f z|) :=
            (ENNReal.ofReal_mul (abs_nonneg (f z))).symm
          _ = ENNReal.ofReal (f z ^ 2) := by congr 1; nlinarith [sq_abs (f z)]
      _ = ENNReal.ofReal (∫ z, f z * f z ∂stMeasure) := by
        rw [(ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
          (Eventually.of_forall fun z => sq_nonneg (f z))).symm]
        congr 1
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [pow_two]
  have hnoiseNorm : (fun ω => ‖rnoise W h ω - rnoise W g ω‖ₑ ^ 2) =ᵐ[P]
      fun ω => ‖rnoise W f ω‖ₑ ^ 2 := by
    filter_upwards [hnoise] with ω hω
    rw [hω]
  calc
    _ = ∫⁻ ω, ‖rnoise W f ω‖ₑ ^ 2 ∂P := lintegral_congr_ae hnoiseNorm
    _ = ENNReal.ofReal (∫ ω, ‖rnoise W f ω‖ ^ 2 ∂P) := hNormLin
    _ = 2 * eLpNorm f 2 stMeasure ^ 2 := by
      rw [hRealMoment, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ENNReal.ofReal_ofNat, hLpSq]

/-- Lemma S1.2(d): the real and imaginary parts are independent real white noises. -/
theorem IsIsonormalPair.indepFun_re_im (hW : IsIsonormalPair P W) :
    IndepFun (fun ω (h : {h : ℝ × ℝ → ℝ // MemLp h 2 stMeasure}) ↦ W false h.1 ω)
      (fun ω (h : {h : ℝ × ℝ → ℝ // MemLp h 2 stMeasure}) ↦ W true h.1 ω) P := by
  let K := {h : ℝ × ℝ → ℝ // MemLp h 2 stMeasure}
  let X : K → Ω → ℝ := fun h ω => W false h.1 ω
  let Y : K → Ω → ℝ := fun h ω => W true h.1 ω
  have hproc : IsGaussianProcess (Sum.elim X Y) P := by
    convert hW.isGaussianProcess.comp_right (fun q : Sum K K =>
      match q with
      | .inl h => (false, h)
      | .inr h => (true, h)) using 1
    · funext q
      cases q <;> rfl
  apply hproc.indepFun_of_covariance_eq_zero
    (fun h => (hW.measurable false h.1 h.2).aemeasurable)
    (fun h => (hW.measurable true h.1 h.2).aemeasurable)
  intro h g
  have hm₁ := hW.integral_eq_zero false h.1 h.2
  have hm₂ := hW.integral_eq_zero true g.1 g.2
  have hp := hW.integral_mul false true h.1 g.1 h.2 g.2
  simp only [covariance, X, Y, hm₁, hm₂, sub_zero]
  simpa only [Bool.false_eq_true, ite_false] using hp

end Isonormal

end InfiniteVolume.Stochastic
