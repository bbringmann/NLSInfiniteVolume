module

public import InfiniteVolume.Convex.PrekopaLeindler
public import InfiniteVolume.Frozen.Defs.StdComplexGaussian
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brascamp–Lieb comparison

We first prove Chebyshev's inequality by integrating a subtraction-free rearrangement
inequality twice. This includes infinite integrals, using the `ℝ≥0∞` conventions throughout.

For a real linear observable, an orthogonal reflection reduces it to one coordinate.
Prékopa–Leindler makes the Gaussian marginal of the tilt log-concave; symmetry makes it
antitone in absolute value. We deduce this directly from the `ℝ≥0∞` log-concavity inequality,
without taking logarithms or passing to `toReal`. In particular no finiteness assumption on
an intermediate marginal is used. Chebyshev then gives the comparison.

Finally we identify complex Gaussians with pairs of independent real Gaussians and apply
the real comparison to the real and imaginary parts of the observable.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfiniteVolume

private theorem ennreal_rearrangement {a b c d : ℝ≥0∞} (hab : a ≤ b) (hcd : c ≤ d) :
    a * d + b * c ≤ a * c + b * d := by
  obtain ⟨u, rfl⟩ := exists_add_of_le hab
  obtain ⟨v, rfl⟩ := exists_add_of_le hcd
  calc
    _ ≤ a * (c + v) + (a + u) * c + u * v := le_self_add
    _ = _ := by ring

/-- Chebyshev's (Harris') inequality for functions of `|t|` of opposite monotonicity. -/
theorem lintegral_mul_le_of_abs_monotone_antitone {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    (ha' : ∀ s t, |s| ≤ |t| → a s ≤ a t) (hb' : ∀ s t, |s| ≤ |t| → b t ≤ b s) :
    ∫⁻ t, a t * b t ∂μ ≤ (∫⁻ t, a t ∂μ) * ∫⁻ t, b t ∂μ := by
  have hpair (s t : ℝ) : a s * b s + a t * b t ≤ a s * b t + a t * b s := by
    rcases le_total |s| |t| with h | h
    · exact ennreal_rearrangement (ha' s t h) (hb' s t h)
    · simpa only [add_comm] using ennreal_rearrangement (ha' t s h) (hb' t s h)
  have h := lintegral_mono (μ := μ) fun s ↦ lintegral_mono (μ := μ) fun t ↦ hpair s t
  simp only [lintegral_add_left, measurable_const, lintegral_const,
    measure_univ, mul_one, lintegral_const_mul, lintegral_mul_const,
    ha, hb, Measurable.const_mul, Measurable.mul_const] at h
  rw [lintegral_add_left (show Measurable (fun t ↦ a t * b t) from ha.mul hb),
    lintegral_const, measure_univ, mul_one] at h
  exact (ENNReal.mul_le_mul_iff_left (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
    (by simpa only [mul_two] using h)

private theorem abs_antitone_of_even_logConcave (H : ℝ → ℝ≥0∞)
    (he : ∀ t, H (-t) = H t)
    (hc : ∀ (u : ℝ), 0 < u → u < 1 → ∀ s t,
      H s ^ (1 - u) * H t ^ u ≤ H ((1 - u) * s + u * t)) :
    ∀ s t, |s| ≤ |t| → H t ≤ H s := by
  have habs (t : ℝ) : H |t| = H t := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, he]
  intro s t hst
  rw [← habs s, ← habs t]
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  have ht : 0 < |t| := lt_of_le_of_lt (abs_nonneg s) h
  let u := (|t| + |s|) / (2 * |t|)
  have hu0 : 0 < u := div_pos (by positivity) (by positivity)
  have hu1 : u < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hm : (1 - u) * (-|t|) + u * |t| = |s| := by
    dsimp [u]
    field_simp
    ring
  have hh := hc u hu0 hu1 (-|t|) |t|
  rw [he, hm, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hu0.le,
    sub_add_cancel, ENNReal.rpow_one] at hh
  exact hh

private theorem gaussian_pi_neg_preserving (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun x : ι → ℝ ↦ -x)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  refine measurePreserving_pi _ _ (f := fun (_ : ι) (x : ℝ) ↦ -x) (fun _ ↦ ⟨by fun_prop, ?_⟩)
  simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))

private theorem comparison_product (n : ℕ) (U : ℝ × (Fin n → ℝ) → ℝ)
    (hU : ConvexOn ℝ Set.univ U) (hUe : ∀ x, U (-x) = U x)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hfm : ∀ s t, |s| ≤ |t| → f s ≤ f t) :
    ∫⁻ x, f x.1 * ENNReal.ofReal (Real.exp (-U x))
      ∂((gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1)) ≤
    (∫⁻ x, ENNReal.ofReal (Real.exp (-U x))
      ∂((gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1))) *
      ∫⁻ s, f s ∂gaussianReal 0 1 := by
  have hUc : Continuous U := continuousOn_univ.mp (hU.continuousOn isOpen_univ)
  let w := fun x ↦ ENNReal.ofReal (Real.exp (-U x))
  have hw : Measurable w := by fun_prop
  let H := fun s ↦ ∫⁻ y, w (s, y) ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
  have hH : Measurable H := hw.lintegral_prod_right'
  have he (s : ℝ) : H (-s) = H s := by
    have hm : Measurable (fun y : Fin n → ℝ ↦ w (-s, y)) := by fun_prop
    rw [show H (-s) = ∫⁻ y, w (-s, y) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) from rfl,
      ← (gaussian_pi_neg_preserving (Fin n)).lintegral_comp hm]
    apply lintegral_congr
    intro y
    change ENNReal.ofReal (Real.exp (-U (-(s, y)))) = _
    rw [hUe]
  have hc (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (s t : ℝ) :
      H s ^ (1 - u) * H t ^ u ≤ H ((1 - u) * s + u * t) :=
    lintegral_exp_neg_marginal_logConcave n U hU hu0 hu1 s t
  have hanti := abs_antitone_of_even_logConcave H he hc
  change (∫⁻ x, f x.1 * w x ∂((gaussianReal 0 1).prod _)) ≤
    (∫⁻ x, w x ∂((gaussianReal 0 1).prod _)) * _
  rw [lintegral_prod _ (show AEMeasurable (fun x ↦ f x.1 * w x) _ from
      ((hf.comp measurable_fst).mul hw).aemeasurable),
    lintegral_prod _ hw.aemeasurable]
  have hsplit : (∫⁻ s, ∫⁻ y, f s * w (s, y)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ∂gaussianReal 0 1) =
      ∫⁻ s, f s * H s ∂gaussianReal 0 1 := by
    apply lintegral_congr
    intro s
    exact lintegral_const_mul _ (hw.comp (measurable_const.prodMk measurable_id))
  rw [hsplit, mul_comm]
  exact lintegral_mul_le_of_abs_monotone_antitone hf hH hfm hanti

private theorem comparison_coordinate (n : ℕ) (V : (Fin (n + 1) → ℝ) → ℝ)
    (hV : ConvexOn ℝ Set.univ V) (hVe : ∀ x, V (-x) = V x)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hfm : ∀ s t, |s| ≤ |t| → f s ≤ f t) :
    ∫⁻ x, f (x 0) * ENNReal.ofReal (Real.exp (-V x))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤
    (∫⁻ x, ENNReal.ofReal (Real.exp (-V x))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) * ∫⁻ s, f s ∂gaussianReal 0 1 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦
    gaussianReal 0 1) 0).symm
  have hlin (a b : ℝ) (x y : Fin (n + 1) → ℝ) :
      e (a • x + b • y) = a • e x + b • e y := rfl
  have hmix (a b : ℝ) (x y : ℝ × (Fin n → ℝ)) :
      e.symm (a • x + b • y) = a • e.symm x + b • e.symm y := by
    apply e.injective
    rw [e.apply_symm_apply, hlin, e.apply_symm_apply, e.apply_symm_apply]
  have hcv : ConvexOn ℝ Set.univ (fun x ↦ V (e.symm x)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    change V (e.symm (a • x + b • y)) ≤ a • V (e.symm x) + b • V (e.symm y)
    rw [hmix]
    exact hV.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hneg (x : ℝ × (Fin n → ℝ)) : e.symm (-x) = -e.symm x := by
    apply e.injective
    change -x = e (-e.symm x)
    have hn (y : Fin (n + 1) → ℝ) : e (-y) = -e y := rfl
    rw [hn, e.apply_symm_apply]
  have hh := comparison_product n (fun x ↦ V (e.symm x)) hcv
    (fun x ↦ by rw [hneg, hVe]) f hf hfm
  have hVc : Continuous V := continuousOn_univ.mp (hV.continuousOn isOpen_univ)
  have hw : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by fun_prop
  rw [← he.lintegral_comp hw,
    ← he.lintegral_comp (show Measurable (fun x ↦ f (x 0) *
      ENNReal.ofReal (Real.exp (-V x))) from
        (hf.comp (measurable_pi_apply 0)).mul hw)]
  exact hh

private theorem gaussian_pi_isometry {ι : Type*} [Fintype ι]
    (R : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    MeasurePreserving (fun x : ι → ℝ ↦ WithLp.ofLp (R (WithLp.toLp 2 x)))
      (Measure.pi fun _ ↦ gaussianReal 0 1) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hm : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have ho : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) := by fun_prop
  refine ⟨by fun_prop, ?_⟩
  change μ.map ((WithLp.ofLp ∘ R) ∘ WithLp.toLp 2) = μ
  rw [← Measure.map_map (ho.comp R.continuous.measurable) hm,
    map_pi_eq_stdGaussian, ← Measure.map_map ho R.continuous.measurable,
    stdGaussian_map, ← map_pi_eq_stdGaussian (ι := ι), Measure.map_map ho hm]
  exact Measure.map_id

private theorem comparison_fin_succ (n : ℕ) (V : (Fin (n + 1) → ℝ) → ℝ)
    (hV : ConvexOn ℝ Set.univ V) (hVe : ∀ x, V (-x) = V x)
    (a : Fin (n + 1) → ℝ) (Ψ : ℝ → ℝ≥0∞) (hΨm : Measurable Ψ)
    (hΨ : MonotoneOn Ψ (Set.Ici 0)) :
    ∫⁻ x, Ψ |∑ i, a i * x i| * ENNReal.ofReal (Real.exp (-V x))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤
    (∫⁻ x, ENNReal.ofReal (Real.exp (-V x))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) *
      ∫⁻ s, Ψ (Real.sqrt (∑ i, a i ^ 2) * |s|) ∂gaussianReal 0 1 := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)
  let A := e.symm a
  let w := ‖A‖ • EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0
  have hn : ‖A‖ = ‖w‖ := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).norm_eq_one, mul_one]
  let K := (ℝ ∙ (A - w))ᗮ
  let R := K.reflection
  have hRA : R A = w := Submodule.reflection_sub hn
  let T := (e.symm.trans R.toContinuousLinearEquiv).trans e
  have hT : MeasurePreserving T (Measure.pi fun _ ↦ gaussianReal 0 1)
      (Measure.pi fun _ ↦ gaussianReal 0 1) := gaussian_pi_isometry R
  have hobs (x : Fin (n + 1) → ℝ) : ∑ i, a i * T x i = ‖A‖ * x 0 := by
    calc
      _ = inner ℝ A (R (e.symm x)) := by
        simp only [PiLp.inner_apply, Real.inner_apply]
        rfl
      _ = inner ℝ (R A) (R (R (e.symm x))) := (R.inner_map_map _ _).symm
      _ = ‖A‖ * x 0 := by
        rw [show R (R (e.symm x)) = e.symm x from K.reflection_reflection _, hRA]
        simp only [w, real_inner_smul_left, EuclideanSpace.basisFun_inner]
        rfl
  have hnorm : ‖A‖ = Real.sqrt (∑ i, a i ^ 2) := by
    change ‖A‖ = Real.sqrt (∑ i, A.ofLp i ^ 2)
    rw [← EuclideanSpace.real_norm_sq_eq A, Real.sqrt_sq (norm_nonneg _)]
  have hcv : ConvexOn ℝ Set.univ (fun x ↦ V (T x)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r s hr hs hrs
    change V (T (r • x + s • y)) ≤ r • V (T x) + s • V (T y)
    rw [map_add, map_smul, map_smul]
    exact hV.2 (Set.mem_univ _) (Set.mem_univ _) hr hs hrs
  have hVeT (x) : V (T (-x)) = V (T x) := by rw [map_neg, hVe]
  have hf : Measurable (fun s : ℝ ↦ Ψ (‖A‖ * |s|)) := by fun_prop
  have hfm (s t : ℝ) (hst : |s| ≤ |t|) : Ψ (‖A‖ * |s|) ≤ Ψ (‖A‖ * |t|) :=
    hΨ (by change 0 ≤ _; positivity) (by change 0 ≤ _; positivity)
      (mul_le_mul_of_nonneg_left hst (norm_nonneg _))
  have hh := comparison_coordinate n (fun x ↦ V (T x)) hcv hVeT
    (fun s ↦ Ψ (‖A‖ * |s|)) hf hfm
  have hVc : Continuous V := continuousOn_univ.mp (hV.continuousOn isOpen_univ)
  have hw : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by fun_prop
  have hleft : Measurable (fun x ↦ Ψ |∑ i, a i * x i| *
      ENNReal.ofReal (Real.exp (-V x))) := by fun_prop
  rw [← hT.lintegral_comp hleft, ← hT.lintegral_comp hw]
  simp_rw [hobs, abs_mul, abs_of_nonneg (norm_nonneg A)]
  simpa only [hnorm] using hh

private theorem comparison_fin (n : ℕ) (V : (Fin n → ℝ) → ℝ)
    (hV : ConvexOn ℝ Set.univ V) (hVe : ∀ x, V (-x) = V x)
    (a : Fin n → ℝ) (Ψ : ℝ → ℝ≥0∞) (hΨm : Measurable Ψ)
    (hΨ : MonotoneOn Ψ (Set.Ici 0)) :
    ∫⁻ x, Ψ |∑ i, a i * x i| * ENNReal.ofReal (Real.exp (-V x))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤
    (∫⁻ x, ENNReal.ofReal (Real.exp (-V x))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) *
      ∫⁻ s, Ψ (Real.sqrt (∑ i, a i ^ 2) * |s|) ∂gaussianReal 0 1 := by
  cases n with
  | zero =>
    have hVc : Continuous V := continuousOn_univ.mp (hV.continuousOn isOpen_univ)
    have hw : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by fun_prop
    simp only [Fin.sum_univ_zero, abs_zero, Real.sqrt_zero, zero_mul]
    rw [lintegral_const_mul _ hw, lintegral_const, measure_univ, mul_one, mul_comm]
  | succ n => exact comparison_fin_succ n V hV hVe a Ψ hΨm hΨ

/-- Brascamp–Lieb comparison for an even convex tilt of a standard Gaussian. -/
theorem lintegral_comparison_even_convex {ι : Type*} [Fintype ι] (V : (ι → ℝ) → ℝ)
    (hV : ConvexOn ℝ Set.univ V) (hVe : ∀ x, V (-x) = V x) (a : ι → ℝ) (Ψ : ℝ → ℝ≥0∞)
    (hΨm : Measurable Ψ) (hΨ : MonotoneOn Ψ (Set.Ici 0)) :
    ∫⁻ x, Ψ |∑ i, a i * x i| * ENNReal.ofReal (Real.exp (-V x))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) *
        ∫⁻ s, Ψ (Real.sqrt (∑ i, a i ^ 2) * |s|) ∂gaussianReal 0 1 := by
  classical
  let q := (Fintype.equivFin ι).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) q
  let L := LinearEquiv.piCongrLeft ℝ (fun _ : ι ↦ ℝ) q
  have he := measurePreserving_piCongrLeft (fun _ : ι ↦ gaussianReal 0 1) q
  have hcv : ConvexOn ℝ Set.univ (fun x ↦ V (e x)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r s hr hs hrs
    change V (L (r • x + s • y)) ≤ r • V (L x) + s • V (L y)
    rw [map_add, map_smul, map_smul]
    exact hV.2 (Set.mem_univ _) (Set.mem_univ _) hr hs hrs
  have hven (x) : V (e (-x)) = V (e x) := by
    change V (L (-x)) = V (L x)
    rw [map_neg, hVe]
  have hsum (x) : ∑ i, a i * e x i = ∑ j, a (q j) * x j := by
    rw [← q.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [show e x (q i) = x i from
      MeasurableEquiv.piCongrLeft_apply_apply q (β := fun _ : ι ↦ ℝ) x i]
  have hsq : ∑ i, a i ^ 2 = ∑ j, a (q j) ^ 2 := (q.sum_comp _).symm
  have hVc : Continuous V := continuousOn_univ.mp (hV.continuousOn isOpen_univ)
  have hw : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by fun_prop
  have hleft : Measurable (fun x ↦ Ψ |∑ i, a i * x i| *
      ENNReal.ofReal (Real.exp (-V x))) := by fun_prop
  rw [← he.lintegral_comp hleft, ← he.lintegral_comp hw]
  change (∫⁻ x, Ψ |∑ i, a i * e x i| * ENNReal.ofReal (Real.exp (-V (e x)))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ≤
    (∫⁻ x, ENNReal.ofReal (Real.exp (-V (e x)))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) * _
  simp_rw [hsum, hsq]
  exact comparison_fin _ (fun x ↦ V (e x)) hcv hven (fun j ↦ a (q j)) Ψ hΨm hΨ

private theorem gaussian_real_complex_preserving (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun x : (ι ⊕ ι) → ℝ ↦ fun i ↦ (⟨x (.inl i), x (.inr i)⟩ : ℂ))
      (Measure.pi fun _ ↦ gaussianReal 0 1) (Measure.pi fun _ ↦ stdComplexGaussian) := by
  have hsplit := measurePreserving_sumPiEquivProdPi
    (fun _ : ι ⊕ ι ↦ gaussianReal 0 1)
  have hpair := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)).symm
  have : IsProbabilityMeasure stdComplexGaussian := by
    unfold stdComplexGaussian
    infer_instance
  have hc : MeasurePreserving
      (fun x : ι → ℝ × ℝ ↦ fun i ↦ Complex.measurableEquivRealProd.symm (x i))
      (Measure.pi fun _ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ ↦ stdComplexGaussian) := by
    apply measurePreserving_pi
    intro i
    exact ⟨Complex.measurableEquivRealProd.symm.measurable, rfl⟩
  exact hc.comp (hpair.comp hsplit)

private theorem complex_observable_split (Ψ : ℝ → ℝ≥0∞)
    (hΨ : MonotoneOn Ψ (Set.Ici 0)) (z : ℂ) :
    Ψ ‖z‖ ≤ Ψ (Real.sqrt 2 * |z.re|) + Ψ (Real.sqrt 2 * |z.im|) := by
  rcases le_total |z.re| |z.im| with h | h
  · have hz : ‖z‖ ≤ Real.sqrt 2 * |z.im| := by
      simpa only [max_eq_right h] using z.norm_le_sqrt_two_mul_max
    exact (hΨ (norm_nonneg _) (by change 0 ≤ _; positivity) hz).trans le_add_self
  · have hz : ‖z‖ ≤ Real.sqrt 2 * |z.re| := by
      simpa only [max_eq_left h] using z.norm_le_sqrt_two_mul_max
    exact (hΨ (norm_nonneg _) (by change 0 ≤ _; positivity) hz).trans le_self_add

/-- Comparison for complex observables, with the factor two from the real and imaginary parts. -/
theorem lintegral_comparison_even_convex_complex {ι : Type*} [Fintype ι] (V : (ι → ℂ) → ℝ)
    (hV : ConvexOn ℝ Set.univ V) (hVe : ∀ z, V (-z) = V z) (c : ι → ℂ) (v : ℝ)
    (hv : ∑ i, ‖c i‖ ^ 2 ≤ v) (Ψ : ℝ → ℝ≥0∞) (hΨm : Measurable Ψ)
    (hΨ : MonotoneOn Ψ (Set.Ici 0)) :
    ∫⁻ z, Ψ ‖∑ i, c i * z i‖ * ENNReal.ofReal (Real.exp (-V z))
        ∂(Measure.pi fun _ : ι ↦ stdComplexGaussian) ≤
      2 * (∫⁻ z, ENNReal.ofReal (Real.exp (-V z)) ∂(Measure.pi fun _ : ι ↦ stdComplexGaussian)) *
        ∫⁻ s, Ψ (Real.sqrt (2 * v) * |s|) ∂gaussianReal 0 1 := by
  classical
  let L : ((ι ⊕ ι) → ℝ) →ₗ[ℝ] (ι → ℂ) :=
    { toFun := fun x i ↦ ⟨x (.inl i), x (.inr i)⟩
      map_add' := by intro x y; ext i; rfl
      map_smul' := by
        intro r x
        simp only [RingHom.id_apply]
        funext i
        apply Complex.ext <;> simp only [Pi.smul_apply, Complex.smul_re, Complex.smul_im,
          smul_eq_mul] }
  have hL : MeasurePreserving L (Measure.pi fun _ ↦ gaussianReal 0 1)
      (Measure.pi fun _ ↦ stdComplexGaussian) := gaussian_real_complex_preserving ι
  have hcv : ConvexOn ℝ Set.univ (fun x ↦ V (L x)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r s hr hs hrs
    change V (L (r • x + s • y)) ≤ r • V (L x) + s • V (L y)
    rw [map_add, map_smul, map_smul]
    exact hV.2 (Set.mem_univ _) (Set.mem_univ _) hr hs hrs
  have hven (x) : V (L (-x)) = V (L x) := by rw [map_neg, hVe]
  let ar : (ι ⊕ ι) → ℝ := Sum.elim (fun i ↦ (c i).re) (fun i ↦ -(c i).im)
  let ai : (ι ⊕ ι) → ℝ := Sum.elim (fun i ↦ (c i).im) (fun i ↦ (c i).re)
  have hre (x) : (∑ i, c i * L x i).re = ∑ j, ar j * x j := by
    simp only [Complex.re_sum, Complex.mul_re, L, LinearMap.coe_mk, AddHom.coe_mk,
      ar, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg, Finset.sum_add_distrib]
  have him (x) : (∑ i, c i * L x i).im = ∑ j, ai j * x j := by
    simp only [Complex.im_sum, Complex.mul_im, L, LinearMap.coe_mk, AddHom.coe_mk,
      ai, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
    exact add_comm _ _
  have hsq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have har : ∑ j, ar j ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
    simp only [ar, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_sq,
      ← Finset.sum_add_distrib, hsq]
  have hai : ∑ j, ai j ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
    simp only [ai, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm, hsq]
  let Φ := fun r : ℝ ↦ Ψ (Real.sqrt 2 * r)
  have hΦm : Measurable Φ := by fun_prop
  have hΦ : MonotoneOn Φ (Set.Ici 0) := by
    intro s hs t ht hst
    apply hΨ
      (mul_nonneg (Real.sqrt_nonneg _) hs)
      (mul_nonneg (Real.sqrt_nonneg _) ht)
    exact mul_le_mul_of_nonneg_left hst (Real.sqrt_nonneg _)
  have hr := lintegral_comparison_even_convex (fun x ↦ V (L x)) hcv hven ar Φ hΦm hΦ
  have hi := lintegral_comparison_even_convex (fun x ↦ V (L x)) hcv hven ai Φ hΦm hΦ
  have hscale (s : ℝ) :
      Φ (Real.sqrt (∑ i, ‖c i‖ ^ 2) * |s|) ≤ Ψ (Real.sqrt (2 * v) * |s|) := by
    apply hΨ (by change 0 ≤ _; positivity) (by change 0 ≤ _; positivity)
    rw [← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hv])) (abs_nonneg _)
  have hright := lintegral_mono (μ := gaussianReal 0 1) hscale
  have hVc : Continuous V := continuousOn_univ.mp (hV.continuousOn isOpen_univ)
  have hw : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-V (L x)))) := by fun_prop
  have hobs : Measurable (fun z ↦ Ψ ‖∑ i, c i * z i‖ *
      ENNReal.ofReal (Real.exp (-V z))) := by fun_prop
  have hwc : Measurable (fun z ↦ ENNReal.ofReal (Real.exp (-V z))) := by fun_prop
  rw [← hL.lintegral_comp hobs, ← hL.lintegral_comp hwc]
  calc
    _ ≤ ∫⁻ x, (Φ |∑ j, ar j * x j| + Φ |∑ j, ai j * x j|) *
        ENNReal.ofReal (Real.exp (-V (L x))) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
      apply lintegral_mono
      intro x
      apply mul_le_mul_left
      simpa only [hre, him] using complex_observable_split Ψ hΨ (∑ i, c i * L x i)
    _ = (∫⁻ x, Φ |∑ j, ar j * x j| * ENNReal.ofReal (Real.exp (-V (L x)))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) +
        ∫⁻ x, Φ |∑ j, ai j * x j| * ENNReal.ofReal (Real.exp (-V (L x)))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
      simp_rw [add_mul]
      apply lintegral_add_left
      exact (hΦm.comp (by fun_prop)).mul hw
    _ ≤ _ := by
      rw [har] at hr
      rw [hai] at hi
      have h := add_le_add (hr.trans (mul_le_mul_right hright _))
        (hi.trans (mul_le_mul_right hright _))
      simpa only [← two_mul, mul_assoc] using h

end InfiniteVolume
