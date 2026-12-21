module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

import InfiniteVolume.Probability.GaussianFamily
import InfiniteVolume.Probability.PathLaws
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Standard Brownian motion and a piecewise Gronwall lemma

SF-D of `docs/notes/stochastic-heat-langevin.md` (standard Brownian motion on a Euclidean space as
a continuous Gaussian process) and Lemma S7.1: independent Gaussian increments, their moments, the
path law determined by the process, and the piecewise Gronwall inequality.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- SF-D: a standard Brownian motion on the Euclidean space `E` (clamped at negative times):
continuous paths with `B(0) = 0` for every `ω`, and the real processes `⟨B(·), u⟩` jointly centred
Gaussian with covariance `(s ∧ t)⟨u, u'⟩`. -/
structure IsStdBrownian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : Ω → C(ℝ, E)) :
    Prop where
  measurable : Measurable B
  zero : ∀ ω, B ω 0 = 0
  clamp : ∀ ω t, B ω t = B ω (max t 0)
  isGaussianProcess : IsGaussianProcess (fun q : ℝ × E ↦ fun ω ↦ ⟪B ω q.1, q.2⟫_ℝ) P
  integral_eq_zero : ∀ t u, ∫ ω, ⟪B ω t, u⟫_ℝ ∂P = 0
  integral_mul : ∀ s t u u', 0 ≤ s → 0 ≤ t →
    ∫ ω, ⟪B ω s, u⟫_ℝ * ⟪B ω t, u'⟫_ℝ ∂P = min s t * ⟪u, u'⟫_ℝ

end

end InfiniteVolume.Stochastic

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem isGaussianProcess_incrementFamily {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → C(ℝ, E)} (hB : IsStdBrownian P B) (s t : ι → ℝ) :
    IsGaussianProcess (fun i ω ↦ B ω (t i) - B ω (s i)) P := by
  classical
  let b := stdOrthonormalBasis ℝ E
  apply hB.isGaussianProcess.of_isGaussianProcess
  intro i
  let I : Finset (ℝ × E) := Finset.univ.biUnion fun k : Fin (Module.finrank ℝ E) =>
    {((s i, b k)), ((t i, b k))}
  let idxS (k : Fin (Module.finrank ℝ E)) : I :=
    ⟨(s i, b k), Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, by simp⟩⟩
  let idxT (k : Fin (Module.finrank ℝ E)) : I :=
    ⟨(t i, b k), Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, by simp⟩⟩
  let L : (I → ℝ) →L[ℝ] E :=
    ∑ k, (((ContinuousLinearMap.proj (idxT k) : (I → ℝ) →L[ℝ] ℝ) -
      (ContinuousLinearMap.proj (idxS k) : (I → ℝ) →L[ℝ] ℝ)).smulRight (b k))
  refine ⟨I, L, ?_⟩
  intro ω
  change B ω (t i) - B ω (s i) = L (I.restrict (fun q ↦ ⟪B ω q.1, q.2⟫_ℝ))
  simp only [L, idxS, idxT, sum_apply, ContinuousLinearMap.smulRight_apply,
    sub_apply, ContinuousLinearMap.proj_apply, Finset.restrict_def]
  calc
    B ω (t i) - B ω (s i) = ∑ k, ⟪b k, B ω (t i) - B ω (s i)⟫_ℝ • b k :=
      (b.sum_repr' _).symm
    _ = ∑ k, (⟪B ω (t i), b k⟫_ℝ - ⟪B ω (s i), b k⟫_ℝ) • b k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [inner_sub_right, real_inner_comm (b k) (B ω (t i)),
        real_inner_comm (b k) (B ω (s i))]

private theorem hasGaussianLaw_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → C(ℝ, E)} (hB : IsStdBrownian P B) (s t : ℝ) :
    HasGaussianLaw (fun ω ↦ B ω t - B ω s) P := by
  let hG := isGaussianProcess_incrementFamily hB (fun _ : Unit ↦ s) (fun _ ↦ t)
  simpa using hG.hasGaussianLaw_eval ()

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem covariance_brownian_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → C(ℝ, E)}
    (hB : IsStdBrownian P B) (s t s' t' : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : 0 ≤ s') (ht' : 0 ≤ t') (u v : E) :
    cov[(fun ω ↦ ⟪B ω t - B ω s, u⟫_ℝ), (fun ω ↦ ⟪B ω t' - B ω s', v⟫_ℝ); P] =
      (min t t' - min t s' - min s t' + min s s') * ⟪u, v⟫_ℝ := by
  let X (a : ℝ) (ω : Ω) := ⟪B ω a, u⟫_ℝ
  let Y (a : ℝ) (ω : Ω) := ⟪B ω a, v⟫_ℝ
  have hXm (a : ℝ) : HasGaussianLaw (X a) P := by
    exact hB.isGaussianProcess.hasGaussianLaw_eval (a, u)
  have hYm (a : ℝ) : HasGaussianLaw (Y a) P := by
    exact hB.isGaussianProcess.hasGaussianLaw_eval (a, v)
  have hcov (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      cov[X a, Y b; P] = min a b * ⟪u, v⟫_ℝ := by
    rw [covariance_eq_sub (hXm a).memLp_two (hYm b).memLp_two]
    simp only [X, Y, Pi.mul_apply]
    rw [hB.integral_mul a b u v ha hb, hB.integral_eq_zero a u, hB.integral_eq_zero b v]
    ring_nf
  rw [show (fun ω ↦ ⟪B ω t - B ω s, u⟫_ℝ) = (fun ω ↦ X t ω - X s ω) by
    funext ω
    rw [inner_sub_left],
    show (fun ω ↦ ⟪B ω t' - B ω s', v⟫_ℝ) = (fun ω ↦ Y t' ω - Y s' ω) by
    funext ω
    rw [inner_sub_left]]
  rw [covariance_fun_sub_fun_sub (hXm t).memLp_two (hXm s).memLp_two
    (hYm t').memLp_two (hYm s').memLp_two]
  rw [hcov t t' ht ht', hcov t s' ht hs', hcov s t' hs ht', hcov s s' hs hs']
  ring_nf

private theorem brownian_increment_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → C(ℝ, E)}
    (hB : IsStdBrownian P B) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (u : E) :
    Var[fun ω ↦ ⟪u, B ω t - B ω s⟫_ℝ; P] = |t - s| * ‖u‖ ^ 2 := by
  have hgauss := hasGaussianLaw_increment hB s t
  have hcov := covariance_brownian_increment hB s t s t hs ht hs ht u u
  have hfun : (fun ω ↦ ⟪B ω t - B ω s, u⟫_ℝ) =
      (fun ω ↦ ⟪u, B ω t - B ω s⟫_ℝ) := by
    funext ω
    exact real_inner_comm _ _
  rw [hfun] at hcov
  have hmeas : AEMeasurable (fun ω ↦ ⟪u, B ω t - B ω s⟫_ℝ) P := by
    have hmeas' : AEMeasurable
        ((innerSL ℝ u) ∘ (fun ω ↦ B ω t - B ω s)) P :=
      (innerSL ℝ u).continuous.measurable.aemeasurable.comp_aemeasurable hgauss.aemeasurable
    change AEMeasurable (fun ω ↦ (innerSL ℝ u) (B ω t - B ω s)) P at hmeas'
    convert hmeas' using 1
    ext ω
    simp only [innerSL_apply_apply]
  rw [← covariance_self hmeas]
  rw [hcov]
  have hmin : min t t - min t s - min s t + min s s = |t - s| := by
    rcases le_total s t with hst | hts
    · simp [min_eq_left hst, min_eq_right hst, abs_of_nonneg (sub_nonneg.mpr hst)]
    · simp [min_eq_right hts, min_eq_left hts, abs_of_nonpos (sub_nonpos.mpr hts)]
      ring_nf
  rw [hmin]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem brownian_increment_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → C(ℝ, E)} (hB : IsStdBrownian P B)
    (s t : ℝ) (u : E) : ∫ ω, ⟪u, B ω t - B ω s⟫_ℝ ∂P = 0 := by
  let X (a : ℝ) (ω : Ω) := ⟪B ω a, u⟫_ℝ
  have hXt := hB.isGaussianProcess.hasGaussianLaw_eval (t, u)
  have hXs := hB.isGaussianProcess.hasGaussianLaw_eval (s, u)
  have hfun : (fun ω ↦ ⟪u, B ω t - B ω s⟫_ℝ) = (fun ω ↦ X t ω - X s ω) := by
    funext ω
    rw [inner_sub_right, real_inner_comm (B ω t) u, real_inner_comm (B ω s) u]
  rw [hfun, integral_sub hXt.integrable hXs.integrable]
  simp [hB.integral_eq_zero]

private theorem brownian_increment_scaled_map_eq_stdGaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → C(ℝ, E)}
    (hB : IsStdBrownian P B) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (r : ℝ)
    (hr : r ^ 2 * |t - s| = 1) :
    P.map (fun ω ↦ r • (B ω t - B ω s)) = stdGaussian E := by
  let Y : Ω → E := fun ω ↦ B ω t - B ω s
  have hY := hasGaussianLaw_increment hB s t
  have hscaled := hY.fun_smul r
  have hmean (u : E) : ∫ ω, ⟪u, r • Y ω⟫_ℝ ∂P = 0 := by
    have heq : (fun ω ↦ ⟪u, r • Y ω⟫_ℝ) =
        (fun ω ↦ r * ⟪u, B ω t - B ω s⟫_ℝ) := by
      funext ω
      simp [Y, inner_smul_right]
    rw [heq, integral_const_mul, brownian_increment_integral_eq_zero hB s t u]
    simp
  have hvar (u : E) : Var[fun ω ↦ ⟪u, r • Y ω⟫_ℝ; P] = ‖u‖ ^ 2 := by
    have heq : (fun ω ↦ ⟪u, r • Y ω⟫_ℝ) =
        (fun ω ↦ r * ⟪u, B ω t - B ω s⟫_ℝ) := by
      funext ω
      simp [Y, inner_smul_right]
    rw [heq, variance_const_mul, brownian_increment_variance hB s t hs ht u]
    calc
      r ^ 2 * (|t - s| * ‖u‖ ^ 2) = (r ^ 2 * |t - s|) * ‖u‖ ^ 2 := by ring_nf
      _ = ‖u‖ ^ 2 := by rw [hr]; ring_nf
  apply Measure.ext_of_charFun
  ext u
  rw [hscaled.charFun_map_eq u, charFun_stdGaussian]
  rw [hmean u, hvar u]
  congr 1
  simp [neg_div]

private theorem brownian_increment_map_eq_scaledStdGaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → C(ℝ, E)}
    (hB : IsStdBrownian P B) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P.map (fun ω ↦ B ω t - B ω s) =
      (stdGaussian E).map (fun ξ ↦ Real.sqrt |t - s| • ξ) := by
  let Y : Ω → E := fun ω ↦ B ω t - B ω s
  have hY := hasGaussianLaw_increment hB s t
  apply Measure.ext_of_charFun
  ext u
  rw [hY.charFun_map_eq u, charFun_map_smul, charFun_stdGaussian,
    brownian_increment_integral_eq_zero hB s t u,
    brownian_increment_variance hB s t hs ht u]
  have hnorm : ‖Real.sqrt |t - s| • u‖ ^ 2 = |t - s| * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (abs_nonneg _)]
  rw [← Complex.ofReal_pow, hnorm]
  congr 1
  ring_nf
  simp

private theorem brownian_grid_increment_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → C(ℝ, E)}
    (hB : IsStdBrownian P B) (h : ℝ) (hh : 0 < h) :
    iIndepFun (fun (j : ℕ) (ω : Ω) ↦ B ω ((j + 1) * h) - B ω (j * h)) P := by
  let inc (j : ℕ) (ω : Ω) := B ω ((j + 1) * h) - B ω (j * h)
  have hG : IsGaussianProcess (fun (j : ℕ) ω ↦ B ω ((j + 1) * h) - B ω (j * h)) P :=
    isGaussianProcess_incrementFamily hB (fun j : ℕ ↦ j * h) (fun j : ℕ ↦ (j + 1) * h)
  let X : (j : ℕ) → Unit → Ω → E := fun j _ ω ↦
    B ω ((j + 1) * h) - B ω (j * h)
  have hJoint : IsGaussianProcess
      (fun p : (j : ℕ) × Unit ↦ X p.1 p.2) P := by
    change IsGaussianProcess
      ((fun j : ℕ => fun ω ↦ B ω ((j + 1) * h) - B ω (j * h)) ∘ Sigma.fst) P
    exact hG.comp_right Sigma.fst
  have hIndep : iIndepFun (fun j ω (_ : Unit) ↦ inc j ω) P := by
    apply hJoint.iIndepFun_of_covariance_inner
    · intro j _
      exact (hG.hasGaussianLaw_eval j).aemeasurable
    · intro j k hjk _ _ u v
      have hzero :
          min ((j + 1 : ℝ) * h) ((k + 1 : ℝ) * h) -
            min ((j + 1 : ℝ) * h) (k * h) -
              min (j * h) ((k + 1 : ℝ) * h) + min (j * h) (k * h) = 0 := by
        rcases lt_or_gt_of_ne hjk with hjk' | hkj'
        · have h01 : ((j + 1 : ℝ) * h) ≤ (k : ℝ) * h := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hjk') hh.le
          have h00 : (j : ℝ) * h ≤ (k : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt hjk') hh.le
          have h11 : ((j + 1 : ℝ) * h) ≤ ((k + 1 : ℝ) * h) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt hjk'))
              hh.le
          have h02 : (j : ℝ) * h ≤ ((k + 1 : ℝ) * h) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ k + 1 by omega)) hh.le
          simp only [min_eq_left h01, min_eq_left h00, min_eq_left h11, min_eq_left h02]
          ring_nf
        · have h01 : ((k + 1 : ℝ) * h) ≤ (j : ℝ) * h := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hkj') hh.le
          have h00 : (k : ℝ) * h ≤ (j : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt hkj') hh.le
          have h11 : ((k + 1 : ℝ) * h) ≤ ((j + 1 : ℝ) * h) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt hkj'))
              hh.le
          have h02 : (k : ℝ) * h ≤ ((j + 1 : ℝ) * h) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ j + 1 by omega)) hh.le
          simp only [min_eq_right h01, min_eq_right h00, min_eq_right h11, min_eq_right h02]
          ring_nf
      have hfunj : (fun ω ↦ ⟪B ω ((j + 1) * h) - B ω (j * h), u⟫_ℝ) =
          (fun ω ↦ ⟪u, inc j ω⟫_ℝ) := by
        funext ω
        exact real_inner_comm _ _
      have hfunk : (fun ω ↦ ⟪B ω ((k + 1) * h) - B ω (k * h), v⟫_ℝ) =
          (fun ω ↦ ⟪v, inc k ω⟫_ℝ) := by
        funext ω
        exact real_inner_comm _ _
      rw [← hfunj, ← hfunk]
      rw [covariance_brownian_increment hB (j * h) ((j + 1) * h) (k * h) ((k + 1) * h)
        (mul_nonneg (Nat.cast_nonneg j) hh.le)
        (mul_nonneg (add_nonneg (Nat.cast_nonneg j) (by norm_num)) hh.le)
        (mul_nonneg (Nat.cast_nonneg k) hh.le)
        (mul_nonneg (add_nonneg (Nat.cast_nonneg k) (by norm_num)) hh.le) u v]
      rw [hzero, zero_mul]
  have hind' := hIndep.comp (fun _ f ↦ f ()) (fun _ ↦ measurable_pi_apply ())
  change iIndepFun (fun j ω ↦ inc j ω) P
  exact hind'

/-- SF-D: Brownian increments over a grid of mesh `h` are independent, with law `N(0, h I_E)`. -/
theorem IsStdBrownian.increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → C(ℝ, E)} (hB : IsStdBrownian P B) (h : ℝ) (hh : 0 < h) :
    (∀ j : ℕ, P.map (fun ω ↦ h ^ (-(1 / 2 : ℝ)) • (B ω ((j + 1) * h) - B ω (j * h))) =
      stdGaussian E) ∧
      iIndepFun (fun (j : ℕ) (ω : Ω) ↦ B ω ((j + 1) * h) - B ω (j * h)) P := by
  constructor
  · intro j
    let r : ℝ := h ^ (-(1 / 2 : ℝ))
    have hs : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh.le
    have ht : 0 ≤ ((j + 1 : ℝ) * h) :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg j) (by norm_num)) hh.le
    have hdiff : ((j + 1 : ℝ) * h) - (j : ℝ) * h = h := by ring_nf
    have hr : r ^ 2 * |((j + 1 : ℝ) * h) - (j : ℝ) * h| = 1 := by
      rw [hdiff, abs_of_pos hh]
      dsimp [r]
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hh.le]
      norm_num
      rw [Real.rpow_neg_one]
      exact inv_mul_cancel₀ hh.ne'
    exact brownian_increment_scaled_map_eq_stdGaussian hB (j * h) ((j + 1) * h) hs ht r hr
  · exact brownian_grid_increment_indep hB h hh

/-- SF-D: `𝔼|B(t) - B(s)|^q = m^γ_q |t - s|^{q/2}`. -/
theorem IsStdBrownian.lintegral_norm_sub_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → C(ℝ, E)} (hB : IsStdBrownian P B) (s t q : ℝ) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hq : 0 < q) :
    ∫⁻ ω, ‖B ω t - B ω s‖ₑ ^ q ∂P =
      (∫⁻ ξ, ‖ξ‖ₑ ^ q ∂stdGaussian E) * ENNReal.ofReal (|t - s| ^ (q / 2)) := by
  let d : ℝ := |t - s|
  let r : ℝ := Real.sqrt d
  have hd : 0 ≤ d := abs_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrpow : r ^ q = d ^ (q / 2) := by
    dsimp [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd]
    congr 1
    ring_nf
  have hBm : Measurable B := hB.measurable
  have hEval (a : ℝ) : Measurable (fun ω ↦ B ω a) :=
    (ContinuousMap.measurable_eval (X := ℝ) (Y := E) a).comp hBm
  have hInc : Measurable (fun ω ↦ B ω t - B ω s) := (hEval t).sub (hEval s)
  have hNorm : Measurable (fun ξ : E ↦ ‖ξ‖ₑ ^ q) := by fun_prop
  have hpoint (ξ : E) : ‖r • ξ‖ₑ ^ q =
      ENNReal.ofReal (d ^ (q / 2)) * ‖ξ‖ₑ ^ q := by
    calc
      ‖r • ξ‖ₑ ^ q = (ENNReal.ofReal r * ‖ξ‖ₑ) ^ q := by
        congr 1
        rw [enorm_smul, Real.enorm_of_nonneg hr0]
      _ = ENNReal.ofReal (r ^ q) * ‖ξ‖ₑ ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
          ENNReal.ofReal_rpow_of_nonneg hr0 hq.le]
      _ = ENNReal.ofReal (d ^ (q / 2)) * ‖ξ‖ₑ ^ q := by rw [hrpow]
  calc
    ∫⁻ ω, ‖B ω t - B ω s‖ₑ ^ q ∂P =
        ∫⁻ ξ, ‖ξ‖ₑ ^ q ∂P.map (fun ω ↦ B ω t - B ω s) := by
      symm
      exact lintegral_map hNorm hInc
    _ = ∫⁻ ξ, ‖ξ‖ₑ ^ q ∂(stdGaussian E).map (fun ξ ↦ r • ξ) := by
      rw [brownian_increment_map_eq_scaledStdGaussian hB s t hs ht]
    _ = ∫⁻ ξ, ‖r • ξ‖ₑ ^ q ∂stdGaussian E := by
      rw [lintegral_map hNorm (by fun_prop)]
    _ = ENNReal.ofReal (d ^ (q / 2)) * ∫⁻ ξ, ‖ξ‖ₑ ^ q ∂stdGaussian E := by
      rw [lintegral_congr_ae (ae_of_all _ hpoint),
        lintegral_const_mul (ENNReal.ofReal (d ^ (q / 2))) hNorm]
    _ = (∫⁻ ξ, ‖ξ‖ₑ ^ q ∂stdGaussian E) * ENNReal.ofReal (|t - s| ^ (q / 2)) := by
      simp only [d]
      ring_nf

/-- SF-D: the law of a standard Brownian motion on `C(ℝ, E)` is determined. -/
theorem IsStdBrownian.map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {B : Ω → C(ℝ, E)} {B' : Ω' → C(ℝ, E)} (hB : IsStdBrownian P B) (hB' : IsStdBrownian P' B') :
    P.map B = P'.map B' := by
  classical
  let D : Set ℝ := Set.range fun q : ℚ => (q : ℝ)
  have hD : Dense D := by
    simpa [D, DenseRange] using Rat.denseRange_cast
  have hDc : D.Countable := Set.countable_range _
  let X : D × E → Ω → ℝ := fun q ω ↦ ⟪B ω (q.1 : ℝ), q.2⟫_ℝ
  let Y : D × E → Ω' → ℝ := fun q ω ↦ ⟪B' ω (q.1 : ℝ), q.2⟫_ℝ
  have hX : IsGaussianProcess X P := by
    change IsGaussianProcess
      ((fun q : ℝ × E => fun ω => ⟪B ω q.1, q.2⟫_ℝ) ∘ fun q : D × E => ((q.1 : ℝ), q.2)) P
    exact hB.isGaussianProcess.comp_right (fun q : D × E => ((q.1 : ℝ), q.2))
  have hY : IsGaussianProcess Y P' := by
    change IsGaussianProcess
      ((fun q : ℝ × E => fun ω => ⟪B' ω q.1, q.2⟫_ℝ) ∘ fun q : D × E => ((q.1 : ℝ), q.2)) P'
    exact hB'.isGaussianProcess.comp_right (fun q : D × E => ((q.1 : ℝ), q.2))
  have hXm (q : D × E) : Measurable (X q) := by
    dsimp [X]
    convert ((innerSL ℝ q.2).continuous.measurable).comp
      ((ContinuousMap.measurable_eval (X := ℝ) (Y := E) (q.1 : ℝ)).comp hB.measurable)
      using 1
    ext ω
    simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  have hYm (q : D × E) : Measurable (Y q) := by
    dsimp [Y]
    convert ((innerSL ℝ q.2).continuous.measurable).comp
      ((ContinuousMap.measurable_eval (X := ℝ) (Y := E) (q.1 : ℝ)).comp hB'.measurable)
      using 1
    ext ω
    simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  have hX0 (q : D × E) : ∫ ω, X q ω ∂P = 0 := by
    dsimp [X]
    rw [show (fun ω => ⟪B ω (q.1 : ℝ), q.2⟫_ℝ) =
      (fun ω => ⟪B ω (max (q.1 : ℝ) 0), q.2⟫_ℝ) by
        funext ω
        exact congrArg (fun z : E => ⟪z, q.2⟫_ℝ) (hB.clamp ω _)]
    exact hB.integral_eq_zero _ _
  have hY0 (q : D × E) : ∫ ω, Y q ω ∂P' = 0 := by
    dsimp [Y]
    rw [show (fun ω => ⟪B' ω (q.1 : ℝ), q.2⟫_ℝ) =
      (fun ω => ⟪B' ω (max (q.1 : ℝ) 0), q.2⟫_ℝ) by
        funext ω
        exact congrArg (fun z : E => ⟪z, q.2⟫_ℝ) (hB'.clamp ω _)]
    exact hB'.integral_eq_zero _ _
  have hcov (q r : D × E) :
      ∫ ω, X q ω * X r ω ∂P = ∫ ω, Y q ω * Y r ω ∂P' := by
    dsimp [X, Y]
    have hleft : (fun ω => ⟪B ω (q.1 : ℝ), q.2⟫_ℝ *
        ⟪B ω (r.1 : ℝ), r.2⟫_ℝ) =
        (fun ω => ⟪B ω (max (q.1 : ℝ) 0), q.2⟫_ℝ *
          ⟪B ω (max (r.1 : ℝ) 0), r.2⟫_ℝ) := by
      funext ω
      exact congrArg₂ (· * ·)
        (congrArg (fun z : E => ⟪z, q.2⟫_ℝ) (hB.clamp ω _))
        (congrArg (fun z : E => ⟪z, r.2⟫_ℝ) (hB.clamp ω _))
    have hright : (fun ω => ⟪B' ω (q.1 : ℝ), q.2⟫_ℝ *
        ⟪B' ω (r.1 : ℝ), r.2⟫_ℝ) =
        (fun ω => ⟪B' ω (max (q.1 : ℝ) 0), q.2⟫_ℝ *
          ⟪B' ω (max (r.1 : ℝ) 0), r.2⟫_ℝ) := by
      funext ω
      exact congrArg₂ (· * ·)
        (congrArg (fun z : E => ⟪z, q.2⟫_ℝ) (hB'.clamp ω _))
        (congrArg (fun z : E => ⟪z, r.2⟫_ℝ) (hB'.clamp ω _))
    rw [hleft, hright, hB.integral_mul _ _ _ _ (le_max_right _ _) (le_max_right _ _),
      hB'.integral_mul _ _ _ _ (le_max_right _ _) (le_max_right _ _)]
  have hscalar := InfiniteVolume.map_eq_of_isGaussianProcess P P' X Y hX hY hXm hYm hX0 hY0 hcov
  let R : ((D × E) → ℝ) → D → E := fun f d =>
    ∑ k : Fin (Module.finrank ℝ E), f (d, stdOrthonormalBasis ℝ E k) •
      stdOrthonormalBasis ℝ E k
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    intro d
    dsimp [R]
    fun_prop
  have hXfun : Measurable (fun ω q => X q ω) := measurable_pi_iff.mpr hXm
  have hYfun : Measurable (fun ω q => Y q ω) := measurable_pi_iff.mpr hYm
  have hRestr : P.map (fun (ω : Ω) (d : D) => B ω (d : ℝ)) =
      P'.map (fun (ω : Ω') (d : D) => B' ω (d : ℝ)) := by
    calc
      P.map (fun (ω : Ω) (d : D) => B ω (d : ℝ)) =
          P.map (fun ω => R (fun q => X q ω)) := by
        congr 1
        funext ω
        funext d
        dsimp [R, X]
        calc
          B ω (d : ℝ) = ∑ k : Fin (Module.finrank ℝ E),
              ⟪stdOrthonormalBasis ℝ E k, B ω (d : ℝ)⟫_ℝ • stdOrthonormalBasis ℝ E k :=
            ((stdOrthonormalBasis ℝ E).sum_repr' _).symm
          _ = ∑ k : Fin (Module.finrank ℝ E),
              ⟪B ω (d : ℝ), stdOrthonormalBasis ℝ E k⟫_ℝ • stdOrthonormalBasis ℝ E k := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [real_inner_comm]
      _ = P'.map (fun ω => R (fun q => Y q ω)) := by
        have hmapX : P.map (fun ω => R (fun q => X q ω)) =
            (P.map (fun ω q => X q ω)).map R := by
          symm
          exact Measure.map_map hR hXfun
        have hmapY : P'.map (fun ω => R (fun q => Y q ω)) =
            (P'.map (fun ω q => Y q ω)).map R := by
          symm
          exact Measure.map_map hR hYfun
        rw [hmapX, hscalar, hmapY]
      _ = P'.map (fun (ω : Ω') (d : D) => B' ω (d : ℝ)) := by
        congr 1
        funext ω
        funext d
        dsimp [R, Y]
        calc
          (∑ k : Fin (Module.finrank ℝ E),
              ⟪B' ω (d : ℝ), stdOrthonormalBasis ℝ E k⟫_ℝ • stdOrthonormalBasis ℝ E k) =
              ∑ k : Fin (Module.finrank ℝ E),
                ⟪stdOrthonormalBasis ℝ E k, B' ω (d : ℝ)⟫_ℝ • stdOrthonormalBasis ℝ E k := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [real_inner_comm]
          _ = B' ω (d : ℝ) := (stdOrthonormalBasis ℝ E).sum_repr' _
  have hEval : Measurable (fun (f : C(ℝ, E)) (d : D) => f (d : ℝ)) := by
    apply measurable_pi_iff.mpr
    intro d
    exact ContinuousMap.measurable_eval (X := ℝ) (Y := E) (d : ℝ)
  have hRestr' : (P.map B).map (fun (f : C(ℝ, E)) (d : D) => f (d : ℝ)) =
      (P'.map B').map (fun (f : C(ℝ, E)) (d : D) => f (d : ℝ)) := by
    rw [Measure.map_map hEval hB.measurable, Measure.map_map hEval hB'.measurable]
    exact hRestr
  exact InfiniteVolume.measure_eq_of_map_restrict_eq D hD hDc (P.map B) (P'.map B') hRestr'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Lemma S7.1 (Gronwall for piecewise `C¹` curves with a one-sided bound). -/
theorem gronwall_piecewise (T c : ℝ) (hT : 0 < T) (hc : 0 ≤ c) (S : Set ℝ) (hS : S.Countable)
    (u u' : ℝ → E) (ϖ : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc 0 T))
    (hder : ∀ t ∈ Set.Ioo 0 T \ S, HasDerivAt u (u' t) t)
    (hu' : IntervalIntegrable (fun t ↦ ‖u' t‖) volume 0 T)
    (hϖ : IntervalIntegrable ϖ volume 0 T) (hϖ0 : ∀ t, 0 ≤ ϖ t)
    (hineq : ∀ t ∈ Set.Ioo 0 T \ S, ⟪u t, u' t⟫_ℝ ≤ c * ‖u t‖ ^ 2 + ϖ t * ‖u t‖) :
    ∀ t ∈ Set.Icc 0 T,
      ‖u t‖ ≤ Real.exp (c * t) * ‖u 0‖ + ∫ s in (0 : ℝ)..t, Real.exp (c * (t - s)) * ϖ s := by
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  by_cases htt : t = 0
  · subst t
    simp
  have httpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htt)
  have hIntSubset : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht0, uIcc_of_le hT.le]
    exact Icc_subset_Icc (by rfl) htT
  have hϖt : IntervalIntegrable ϖ volume 0 t := hϖ.mono_set hIntSubset
  have hS0 : (insert 0 (insert T S)).Countable := hS.insert T |>.insert 0
  have hExpCont : ContinuousOn (fun s : ℝ => Real.exp (-c * s)) (Icc 0 T) := by
    fun_prop
  have hKernelCont : ContinuousOn (fun s : ℝ => Real.exp (c * (t - s))) (Icc 0 t) := by
    fun_prop
  have hExpContU : ContinuousOn (fun s : ℝ => Real.exp (-c * s)) (uIcc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hExpCont
  have hKernelContU : ContinuousOn (fun s : ℝ => Real.exp (c * (t - s))) (uIcc 0 t) := by
    simpa only [uIcc_of_le ht0] using hKernelCont
  have hWeightedInt : IntervalIntegrable (fun s => Real.exp (-c * s) * ϖ s) volume 0 t :=
    hϖt.continuousOn_mul (hExpContU.mono hIntSubset)
  have hKernelInt : IntervalIntegrable (fun s => Real.exp (c * (t - s)) * ϖ s) volume 0 t :=
    hϖt.continuousOn_mul hKernelContU
  have hregularized (ε : ℝ) (hε : 0 < ε) :
      ‖u t‖ ≤ Real.exp (c * t) * (‖u 0‖ + ε) +
        ∫ s in (0 : ℝ)..t, Real.exp (c * (t - s)) * ϖ s := by
    let N : ℝ → ℝ := fun s => Real.sqrt (‖u s‖ ^ 2 + ε ^ 2)
    let F : ℝ → ℝ := fun s => Real.exp (-c * s) * N s
    have hNcont : ContinuousOn N (Icc 0 T) := by
      dsimp [N]
      fun_prop
    have hFcont : ContinuousOn F (Icc 0 T) := by
      dsimp [F]
      fun_prop
    have hFintMajor : IntervalIntegrable (fun s => ‖u' s‖ + c * N s) volume 0 T := by
      exact hu'.add ((hNcont.intervalIntegrable_of_Icc (by linarith)).const_mul c)
    have hFderivFormula (s : ℝ) (hs : s ∈ Ioo 0 T \ S) : HasDerivAt F
        (Real.exp (-c * s) * (⟪u s, u' s⟫_ℝ / N s - c * N s)) s := by
      have hdu : HasDerivAt u (u' s) s := hder s hs
      have hnormsq : HasDerivAt (fun x : ℝ => ‖u x‖ ^ 2)
          (2 * ⟪u s, u' s⟫_ℝ) s := HasDerivAt.norm_sq hdu
      have harg : HasDerivAt (fun x : ℝ => ‖u x‖ ^ 2 + ε ^ 2)
          (2 * ⟪u s, u' s⟫_ℝ) s := hnormsq.add_const _
      have hNderiv : HasDerivAt N (⟪u s, u' s⟫_ℝ / N s) s := by
        dsimp [N]
        have hroot := HasDerivAt.sqrt harg (by positivity : ‖u s‖ ^ 2 + ε ^ 2 ≠ 0)
        convert hroot using 1
        field_simp
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-c * x))
          (Real.exp (-c * s) * (-c)) s := by
        convert (Real.hasDerivAt_exp (-c * s)).comp s (hasDerivAt_const_mul (-c)) using 1
        ext x
        congr 1
      dsimp [F]
      convert hexp.mul hNderiv using 1
      ring_nf
    have hFderivAE : ∀ᵐ s ∂volume.restrict (uIoc 0 T),
        ‖deriv F s‖ ≤ ‖u' s‖ + c * N s := by
      have hSae := hS0.ae_notMem volume
      filter_upwards [ae_restrict_of_ae hSae,
        ae_restrict_mem measurableSet_uIoc] with s hnot hmem
      have hsIcc : s ∈ Icc 0 T := by
        have hsIoc : s ∈ Ioc 0 T := by
          simpa only [uIoc_of_le hT.le] using hmem
        exact Ioc_subset_Icc_self hsIoc
      have hs0 : 0 < s := lt_of_le_of_ne hsIcc.1 (by
        intro h
        apply hnot
        simp [h])
      have hsT : s < T := lt_of_le_of_ne hsIcc.2 (by
        intro h
        apply hnot
        simp [h])
      have hsS : s ∉ S := by
        intro h
        apply hnot
        simp [h]
      have hs : s ∈ Ioo 0 T \ S := ⟨⟨hs0, hsT⟩, hsS⟩
      have hNsq : (N s) ^ 2 = ‖u s‖ ^ 2 + ε ^ 2 := by
        dsimp [N]
        exact Real.sq_sqrt (by positivity)
      have hNpos : 0 < N s := by
        dsimp [N]
        exact Real.sqrt_pos.2 (by positivity)
      have hNle : ‖u s‖ ≤ N s := by
        apply (sq_le_sq₀ (norm_nonneg _) (le_of_lt hNpos)).mp
        rw [hNsq]
        nlinarith [sq_nonneg ε]
      have hinner : |⟪u s, u' s⟫_ℝ / N s| ≤ ‖u' s‖ := by
        calc
          |⟪u s, u' s⟫_ℝ / N s| = |⟪u s, u' s⟫_ℝ| / N s := by
            rw [abs_div, abs_of_pos hNpos]
          _ ≤ ‖u' s‖ := (div_le_iff₀ hNpos).2 <| by
            calc
              |⟪u s, u' s⟫_ℝ| ≤ ‖u s‖ * ‖u' s‖ := abs_real_inner_le_norm _ _
              _ ≤ N s * ‖u' s‖ := mul_le_mul_of_nonneg_right hNle (norm_nonneg _)
              _ = ‖u' s‖ * N s := by ring_nf
      have hExpPos : 0 < Real.exp (-c * s) := Real.exp_pos _
      have hExpLe : Real.exp (-c * s) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [mul_nonneg hc (le_of_lt hs0)]
      have hNnonneg : 0 ≤ N s := le_of_lt hNpos
      have hderivF := hFderivFormula s hs
      have hderivEq := hderivF.deriv
      rw [hderivEq]
      have habs : |⟪u s, u' s⟫_ℝ / N s - c * N s| ≤
          ‖u' s‖ + c * N s := by
        calc
          |⟪u s, u' s⟫_ℝ / N s - c * N s| ≤
              |⟪u s, u' s⟫_ℝ / N s| + |c * N s| := abs_sub _ _
          _ = |⟪u s, u' s⟫_ℝ / N s| + c * N s := by
            rw [abs_of_nonneg (mul_nonneg hc hNnonneg)]
          _ ≤ ‖u' s‖ + c * N s := by gcongr
      calc
        ‖Real.exp (-c * s) * (⟪u s, u' s⟫_ℝ / N s - c * N s)‖ =
            Real.exp (-c * s) * |⟪u s, u' s⟫_ℝ / N s - c * N s| := by
          rw [norm_mul, Real.norm_of_nonneg hExpPos.le, Real.norm_eq_abs]
        _ ≤ 1 * (‖u' s‖ + c * N s) := mul_le_mul hExpLe habs
            (abs_nonneg _) (by positivity)
        _ = ‖u' s‖ + c * N s := one_mul _
    have hFderivSM : AEStronglyMeasurable (deriv F) (volume.restrict (uIoc 0 T)) :=
      (measurable_deriv F).aestronglyMeasurable
    have hFderivInt : IntervalIntegrable (deriv F) volume 0 T := by
      have hmajorNonneg (s : ℝ) : 0 ≤ ‖u' s‖ + c * N s :=
        add_nonneg (norm_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))
      have hbound : (fun s => ‖deriv F s‖) ≤ᵐ[volume.restrict (uIoc 0 T)]
          fun s => ‖‖u' s‖ + c * N s‖ := by
        filter_upwards [hFderivAE] with s hs
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hmajorNonneg s)] using hs
      exact hFintMajor.mono_fun hFderivSM hbound
    have hFcontT : ContinuousOn F (Icc 0 t) := hFcont.mono (Icc_subset_Icc (by rfl) htT)
    have hFderivIntT : IntervalIntegrable (deriv F) volume 0 t := hFderivInt.mono_set hIntSubset
    have hFderivT : ∀ s ∈ Ioo 0 t \ insert 0 (insert T S),
        HasDerivAt F (deriv F s) s := by
      intro s hs
      have hsST : s ∈ Ioo 0 T \ S := by
        refine ⟨⟨hs.1.1, lt_of_lt_of_le hs.1.2 htT⟩, ?_⟩
        intro hsS
        exact hs.2 (by simp [hsS])
      have hF' := hFderivFormula s hsST
      rw [hF'.deriv]
      exact hF'
    have hFderivUpper : ∀ᵐ s ∂volume.restrict (Icc 0 t),
        deriv F s ≤ Real.exp (-c * s) * ϖ s := by
      have hSae := (hS.insert T |>.insert 0).ae_notMem volume
      filter_upwards [ae_restrict_of_ae hSae,
        ae_restrict_mem measurableSet_Icc] with s hnot hmem
      have hs0 : 0 < s := lt_of_le_of_ne hmem.1 (by
        intro h
        apply hnot
        simp [h])
      have hsT : s < T := lt_of_le_of_ne (le_trans hmem.2 htT) (by
        intro h
        apply hnot
        simp [h])
      have hsS : s ∉ S := by
        intro h
        apply hnot
        simp [h]
      have hs : s ∈ Ioo 0 T \ S := ⟨⟨hs0, hsT⟩, hsS⟩
      have hNsq : (N s) ^ 2 = ‖u s‖ ^ 2 + ε ^ 2 := by
        dsimp [N]
        exact Real.sq_sqrt (by positivity)
      have hNpos : 0 < N s := by
        dsimp [N]
        exact Real.sqrt_pos.2 (by positivity)
      have hNle : ‖u s‖ ≤ N s := by
        apply (sq_le_sq₀ (norm_nonneg _) (le_of_lt hNpos)).mp
        rw [hNsq]
        nlinarith [sq_nonneg ε]
      have hratio : ⟪u s, u' s⟫_ℝ / N s ≤ c * N s + ϖ s := by
        apply (div_le_iff₀ hNpos).2
        calc
          ⟪u s, u' s⟫_ℝ ≤ c * ‖u s‖ ^ 2 + ϖ s * ‖u s‖ := hineq s hs
          _ ≤ c * N s ^ 2 + ϖ s * N s := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ε]) hc)
              (mul_le_mul_of_nonneg_left hNle (hϖ0 s))
          _ = (c * N s + ϖ s) * N s := by ring_nf
      have hderivF := hFderivFormula s hs
      rw [hderivF.deriv]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith
    have hFcontU : ContinuousOn F (uIcc 0 t) := by
      simpa only [uIcc_of_le ht0] using hFcontT
    have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le F (deriv F) ht0 hS0
      hFcontT hFderivT hFderivIntT
    have hmono := intervalIntegral.integral_mono_ae_restrict ht0 hFderivIntT hWeightedInt
      hFderivUpper
    have hFineq : F t ≤ F 0 + ∫ s in (0 : ℝ)..t, Real.exp (-c * s) * ϖ s := by
      rw [hFTC] at hmono
      linarith
    have hNineq : N t ≤ Real.exp (c * t) * N 0 +
        Real.exp (c * t) * ∫ s in (0 : ℝ)..t, Real.exp (-c * s) * ϖ s := by
      have hFineq' : Real.exp (-c * t) * N t ≤ N 0 +
          ∫ s in (0 : ℝ)..t, Real.exp (-c * s) * ϖ s := by
        simpa [F] using hFineq
      have hcancel : Real.exp (c * t) * (Real.exp (-c * t) * N t) = N t := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      calc
        N t = Real.exp (c * t) * (Real.exp (-c * t) * N t) := hcancel.symm
        _ ≤ Real.exp (c * t) *
            (N 0 + ∫ s in (0 : ℝ)..t, Real.exp (-c * s) * ϖ s) :=
          mul_le_mul_of_nonneg_left hFineq' (Real.exp_pos _).le
        _ = Real.exp (c * t) * N 0 +
            Real.exp (c * t) * ∫ s in (0 : ℝ)..t, Real.exp (-c * s) * ϖ s := by ring_nf
    have hconv : Real.exp (c * t) *
        (∫ s in (0 : ℝ)..t, Real.exp (-c * s) * ϖ s) =
        ∫ s in (0 : ℝ)..t, Real.exp (c * (t - s)) * ϖ s := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      calc
        Real.exp (c * t) * (Real.exp (-c * s) * ϖ s) =
            (Real.exp (c * t) * Real.exp (-c * s)) * ϖ s := by ring_nf
        _ = Real.exp (c * t + (-c) * s) * ϖ s := by rw [← Real.exp_add]
        _ = Real.exp (c * t + -(c * s)) * ϖ s := by
          congr 1
          ring_nf
        _ = Real.exp (c * (t - s)) * ϖ s := by
          rw [show c * t + -(c * s) = c * (t - s) by ring_nf]
    have hN0 : N 0 ≤ ‖u 0‖ + ε := by
      dsimp [N]
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith [mul_nonneg (norm_nonneg (u 0)) hε.le]
    have hNt : ‖u t‖ ≤ N t := by
      dsimp [N]
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg ε]
    rw [hconv] at hNineq
    calc
      ‖u t‖ ≤ N t := hNt
      _ ≤ Real.exp (c * t) * N 0 +
          ∫ s in (0 : ℝ)..t, Real.exp (c * (t - s)) * ϖ s := hNineq
      _ ≤ Real.exp (c * t) * (‖u 0‖ + ε) +
          ∫ s in (0 : ℝ)..t, Real.exp (c * (t - s)) * ϖ s := by
        exact add_le_add (mul_le_mul_of_nonneg_left hN0 (Real.exp_pos _).le) (le_of_eq rfl)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / Real.exp (c * t)
  have hε : 0 < ε := div_pos hδ (Real.exp_pos _)
  have hεbound := hregularized ε hε
  have hmul : Real.exp (c * t) * ε = δ := by
    dsimp [ε]
    field_simp
  linarith

end

end InfiniteVolume.Stochastic

end

end

