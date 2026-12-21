module

public import InfiniteVolume.Stochastic.Galerkin.LinearLaw
public import InfiniteVolume.Stochastic.RandomPDE

import InfiniteVolume.Stochastic.Duhamel
import InfiniteVolume.GFF.Coefficients
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Galerkin-to-continuum coefficient estimates

Continuum coefficients, Duhamel tails, and monotone L² comparison yield the nonlinear
high-mode estimate and convergence in measure of the Galerkin coefficients.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- The continuum solution on `Ω̄` (extended map of [R5]) (§9). -/
def contSol (p L : ℝ) (q : NoiseSpace × C(ℝ, ℂ)) : C(ℝ × ℝ, ℂ) :=
  shePsiExt p L q.2 (linearObject L stdNoise q.1)

/-- `‖f‖_{L^r}` over one period `[0, 2πL]` (equal to the norm on `(-πL, πL)` for `2πL`-periodic
`f`). -/
def perLpNorm (L r : ℝ) (f : ℝ → ℂ) : ℝ := (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖f x‖ ^ r) ^ (1 / r)

private theorem periodic_field_bucOn (P T : ℝ) (hP : 0 < P) (u : ℝ → ℝ → ℂ)
    (hu : Continuous (fun q : ℝ × ℝ => u q.1 q.2))
    (hper : ∀ t, Function.Periodic (u t) P) : IsBUCOn T u := by
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_Icc (a := (0 : ℝ)) (b := P))
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨⟨C, ?_⟩, ?_⟩
  · intro t ht x
    obtain ⟨y, hy, heq⟩ := (hper t).exists_mem_Ico₀ hP x
    rw [heq]
    exact hC (t, y) ⟨ht, hy.1, hy.2.le⟩
  · have hcompact := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := P + 1))
    have huc := hcompact.uniformContinuousOn_of_continuous hu.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc ⊢
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := huc ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
    intro q hq r hr hqr
    obtain ⟨n, hn⟩ := existsUnique_sub_zsmul_mem_Ico hP q.2 0
    let d : ℝ := n • P
    have hq0 : q.2 - d ∈ Ico 0 P := by simpa only [zero_add] using hn.1
    have hdist : dist (q.1, q.2 - d) (r.1, r.2 - d) = dist q r := by
      simp only [Prod.dist_eq, dist_sub_right]
    have hxy : |q.2 - r.2| < 1 := by
      exact (le_max_right (dist q.1 r.1) (dist q.2 r.2)).trans_lt
        (hqr.trans_le (min_le_right _ _))
    have hr0 : r.2 - d ∈ Icc (-1) (P + 1) := by
      rw [abs_lt] at hxy
      constructor <;> linarith [hq0.1, hq0.2]
    have he := hd (q.1, q.2 - d) ⟨hq.1, by constructor <;> linarith [hq0.1, hq0.2]⟩
      (r.1, r.2 - d) ⟨hr.1, hr0⟩ (hdist ▸ hqr.trans_le (min_le_left _ _))
    simpa only [d, (hper q.1).sub_zsmul_eq n, (hper r.1).sub_zsmul_eq n] using he

private theorem bucOn_slice {T : ℝ} {u : ℝ → ℝ → ℂ} (hu : IsBUCOn T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : IsBUC (u t) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.1
    exact ⟨C, hC t ht⟩
  · apply uniformContinuousOn_univ.mp
    exact hu.2.comp (uniformContinuous_const.prodMk uniformContinuous_id).uniformContinuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩)

private theorem contSol_spec (p L : ℝ) (hp : 1 < p) (hL : 0 < L)
    (q : NoiseSpace × C(ℝ, ℂ)) (hq : q.2 ∈ perSet L) :
    contSol p L q ∈ pathSpace L ∧ timeSlice 0 (contSol p L q) = q.2 ∧
      ∀ t, 0 ≤ t → ∀ x, contSol p L q (t, x) = heatSG 1 t q.2 x +
        linearObject L stdNoise q.1 (t, x) -
          duhamelD 1 (fun s y => nlsNonlin p (contSol p L q (s, y))) t x := by
  have he : contSol p L q = shePsi p q.2 (linearObject L stdNoise q.1) := by
    unfold contSol shePsiExt
    have hz := linearObject_mem_linSpace L stdNoise q.1
    simp only [hq, hz, and_self, ↓reduceIte]
  rw [he]
  exact shePsi_spec p L hp hL q.2 hq (linearObject L stdNoise q.1)
    (linearObject_mem_linSpace L stdNoise q.1)

private theorem contSol_nonlinear_bucOn (p L T : ℝ) (hp : 1 < p) (hL : 0 < L)
    (q : NoiseSpace × C(ℝ, ℂ)) (hq : q.2 ∈ perSet L) :
    IsBUCOn T (fun s y => nlsNonlin p (contSol p L q (s, y))) := by
  apply isBUCOn_nlsNonlin_comp p T hp
  exact periodic_field_bucOn (2 * Real.pi * L) T (by positivity)
    (fun s y => contSol p L q (s, y)) (contSol p L q).continuous
    (fun s => (contSol_spec p L hp hL q hq).1.2 s)

private theorem contSol_coeff_continuous (p L : ℝ) (hp : 1 < p)
    (q : NoiseSpace × C(ℝ, ℂ)) (k : ℤ) :
    Continuous (fun s => Periodic.coeff L k (fun x => nlsNonlin p (contSol p L q (s, x)))) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((contDiff_nlsNonlin_of_one_lt p hp).continuous.comp (contSol p L q).continuous).mul
    ((Periodic.mode L k).continuous.comp continuous_snd).star

private theorem contSol_coeff_mild (p L T t : ℝ) (hp : 1 < p) (hL : 0 < L)
    (q : NoiseSpace × C(ℝ, ℂ)) (hq : q.2 ∈ perSet L) (ht : t ∈ Icc 0 T) (k : ℤ) :
    Periodic.coeff L k (timeSlice t (contSol p L q)) =
      (Real.exp (-t * jp (k / L) ^ 2) : ℂ) * Periodic.coeff L k q.2 +
        Periodic.coeff L k (timeSlice t (linearObject L stdNoise q.1)) -
          ∫ s in (0 : ℝ)..t, (Real.exp (-(t - s) * jp (k / L) ^ 2) : ℂ) *
            Periodic.coeff L k (fun x => nlsNonlin p (contSol p L q (s, x))) := by
  let G := fun s y => nlsNonlin p (contSol p L q (s, y))
  have hG := contSol_nonlinear_bucOn p L T hp hL q hq
  have hper (s : ℝ) : Function.Periodic (G s) (2 * Real.pi * L) := by
    intro x
    dsimp only [G]
    rw [(contSol_spec p L hp hL q hq).1.2 s x]
  have hd := coeff_duhamelD L T t hL ht G hG (fun s _ => hper s) k
  have hφ := bucOn_slice (periodic_field_bucOn (2 * Real.pi * L) 0 (by positivity)
    (fun _ x => q.2 x) (q.2.continuous.comp continuous_snd) (fun _ => hq))
    (show (0 : ℝ) ∈ Icc 0 0 from ⟨le_rfl, le_rfl⟩)
  have hh : Continuous (heatSG 1 t q.2) := (isBUC_heatSG hφ 1 t).2.continuous
  have hD : Continuous (duhamelD 1 G t) :=
    (bucOn_slice (isBUCOn_duhamelD hG 1) ht).2.continuous
  have he : (timeSlice t (contSol p L q) : ℝ → ℂ) =
      heatSG 1 t q.2 + timeSlice t (linearObject L stdNoise q.1) - duhamelD 1 G t := by
    funext x
    exact (contSol_spec p L hp hL q hq).2.2 t ht.1 x
  rw [he, sub_eq_add_neg, Periodic.coeff_add L k _ _
    (hh.add (timeSlice t (linearObject L stdNoise q.1)).continuous) hD.neg,
    Periodic.coeff_add L k _ _ hh (timeSlice t (linearObject L stdNoise q.1)).continuous]
  have hn : Periodic.coeff L k (-duhamelD 1 G t) = -Periodic.coeff L k (duhamelD 1 G t) := by
    simpa only [neg_one_smul, neg_one_mul] using
      Periodic.coeff_const_smul L k (-1) (duhamelD 1 G t)
  rw [hn, hd, coeff_heatSG L t hL ht.1 q.2 q.2.continuous hq]
  rfl

private theorem scalar_mild_integral (a : ℝ) (b : C(ℝ, ℂ)) (c : ℂ) (t : ℝ) :
    (Real.exp (-a * t) : ℂ) * c -
      (∫ u in (0 : ℝ)..t, (Real.exp (-a * (t - u)) : ℂ) * b u) = c -
        ∫ r in (0 : ℝ)..t, ((a : ℂ) * ((Real.exp (-a * r) : ℂ) * c -
          ∫ u in (0 : ℝ)..r, (Real.exp (-a * (r - u)) : ℂ) * b u) + b r) := by
  let H : ℝ → ℂ := fun t => ∫ u in (0 : ℝ)..t, (Real.exp (a * u) : ℂ) * b u
  let J : ℝ → ℂ := fun t => (Real.exp (-a * t) : ℂ) * H t
  have hcont : Continuous (fun u : ℝ => (Real.exp (a * u) : ℂ) * b u) := by fun_prop
  have hH (r : ℝ) : HasDerivAt H ((Real.exp (a * r) : ℂ) * b r) r :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hfactor (r : ℝ) : (Real.exp (-a * r) : ℂ) * (Real.exp (a * r) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -a * r + a * r = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  have hJ (r : ℝ) : HasDerivAt J (b r - (a : ℂ) * J r) r := by
    have hd := (((hasDerivAt_id r).const_mul (-a)).exp.ofReal_comp).mul (hH r)
    convert hd using 1
    · rfl
    · change b r - (a : ℂ) * ((Real.exp (-a * r) : ℂ) * H r) = _
      simp only [id_eq, mul_one, Complex.ofReal_mul, Complex.ofReal_neg]
      have hf := hfactor r
      linear_combination -(b r) * hf
  have hJc : Continuous J := continuous_iff_continuousAt.mpr fun r => (hJ r).continuousAt
  have hconv (r : ℝ) : (∫ u in (0 : ℝ)..r, (Real.exp (-a * (r - u)) : ℂ) * b u) = J r := by
    dsimp only [J, H]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [show -a * (r - u) = -a * r + a * u by ring, Real.exp_add, Complex.ofReal_mul, mul_assoc]
  let Y : ℝ → ℂ := fun r => (Real.exp (-a * r) : ℂ) * c - J r
  have hY (r : ℝ) : HasDerivAt Y (-(a : ℂ) * Y r - b r) r := by
    have hd := (((hasDerivAt_id r).const_mul (-a)).exp.ofReal_comp.mul_const c).sub (hJ r)
    convert hd using 1
    · rfl
    · simp only [id_eq, mul_one, Complex.ofReal_mul, Complex.ofReal_neg]
      dsimp only [Y]
      ring
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun r => (hY r).continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hY r)
    (((continuous_const.mul hYc).sub b.continuous).intervalIntegrable 0 t)
  have h0 : Y 0 = c := by
    simp only [Y, J, H, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
      intervalIntegral.integral_same, sub_zero]
  rw [h0] at hI
  have hn : (fun r => -(a : ℂ) * Y r - b r) = fun r => -((a : ℂ) * Y r + b r) := by
    funext r
    ring
  rw [hn, intervalIntegral.integral_neg] at hI
  have he : Y t = c - ∫ r in (0 : ℝ)..t, ((a : ℂ) * Y r + b r) := by
    linear_combination -hI
  simpa only [Y, ← hconv] using he

/-- Lemma S9.2(d): on `Ω₀`, the coefficient equation of the continuum solution. -/
theorem contSol_coeff (p L : ℝ) (hp : 1 < p) (hL : 0 < L) :
    ∀ᵐ ω ∂noiseP, ∀ φ₀ ∈ perSet L, ∀ t, 0 ≤ t → ∀ k : ℤ,
      Periodic.coeff L k (timeSlice t (contSol p L (ω, φ₀))) =
        Periodic.coeff L k φ₀ + (Real.sqrt 2 : ℂ) * brownMode L stdNoise k ω t -
          ∫ s in (0 : ℝ)..t, ((jp (k / L) ^ 2 : ℂ) *
              Periodic.coeff L k (timeSlice s (contSol p L (ω, φ₀))) +
            Periodic.coeff L k (fun x ↦ nlsNonlin p (contSol p L (ω, φ₀) (s, x)))) := by
  filter_upwards [isIsonormalPair_stdNoise.coeff_linearObject L hL] with ω hω
  intro φ₀ hφ t ht k
  let a := jp (k / L) ^ 2
  let b : C(ℝ, ℂ) := ⟨fun s => Periodic.coeff L k
    (fun x => nlsNonlin p (contSol p L (ω, φ₀) (s, x))),
      contSol_coeff_continuous p L hp (ω, φ₀) k⟩
  let c := Periodic.coeff L k φ₀
  let Y := fun r => (Real.exp (-a * r) : ℂ) * c -
    ∫ u in (0 : ℝ)..r, (Real.exp (-a * (r - u)) : ℂ) * b u
  let Z := fun r => ouMode L stdNoise k ω r
  have hC (r : ℝ) (hr : 0 ≤ r) :
      Periodic.coeff L k (timeSlice r (contSol p L (ω, φ₀))) = Y r + Z r := by
    have hz : Periodic.coeff L k (timeSlice r (linearObject L stdNoise ω)) =
        ouMode L stdNoise k ω r := hω r hr k
    rw [contSol_coeff_mild p L r r hp hL (ω, φ₀) hφ ⟨hr, le_rfl⟩ k]
    dsimp only [Prod.fst, Prod.snd]
    rw [hz]
    dsimp only [Y, Z, a, b, c, ContinuousMap.coe_mk]
    rw [show -r * jp ((k : ℝ) / L) ^ 2 = -jp ((k : ℝ) / L) ^ 2 * r by ring]
    simp_rw [show ∀ u, -jp ((k : ℝ) / L) ^ 2 * (r - u) =
      -(r - u) * jp ((k : ℝ) / L) ^ 2 by intro u; ring]
    ring
  have hYc : Continuous Y := by
    dsimp only [Y]
    apply Continuous.sub (by fun_prop)
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · fun_prop
    · exact continuous_id
  have hZc : Continuous Z := by
    dsimp only [Z, ouMode]
    apply Continuous.mul continuous_const
    apply Continuous.sub (brownMode L stdNoise k ω).continuous
    apply Continuous.mul continuous_const
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · fun_prop
    · exact continuous_id
  have hI : (∫ s in (0 : ℝ)..t, ((a : ℂ) *
      Periodic.coeff L k (timeSlice s (contSol p L (ω, φ₀))) + b s)) =
      (∫ s in (0 : ℝ)..t, ((a : ℂ) * Y s + b s)) + (a : ℂ) * ∫ s in (0 : ℝ)..t, Z s := by
    have h1 : IntervalIntegrable (fun s => (a : ℂ) * Y s + b s) volume 0 t :=
      ((continuous_const.mul hYc).add b.continuous).intervalIntegrable 0 t
    have h2 : IntervalIntegrable (fun s => (a : ℂ) * Z s) volume 0 t :=
      (continuous_const.mul hZc).intervalIntegrable 0 t
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht] at hr
    dsimp only
    rw [hC r hr.1]
    ring
  have hY := scalar_mild_integral a b c t
  have hZ := ouMode_integral_eq L hL stdNoise k ω t ht
  change Y t = c - ∫ r in (0 : ℝ)..t, ((a : ℂ) * Y r + b r) at hY
  change Z t = (Real.sqrt 2 : ℂ) * brownMode L stdNoise k ω t -
    (a : ℂ) * ∫ s in (0 : ℝ)..t, Z s at hZ
  simp only [← Complex.ofReal_pow]
  change _ = c + (Real.sqrt 2 : ℂ) * brownMode L stdNoise k ω t -
    ∫ s in (0 : ℝ)..t, ((a : ℂ) * Periodic.coeff L k
      (timeSlice s (contSol p L (ω, φ₀))) + b s)
  rw [hC t ht, hI, hY, hZ]
  ring

private theorem summable_jp_negative (L : ℝ) (hL : 0 < L) (b : ℝ) (hb : 1 < b) :
    Summable (fun k : ℤ ↦ jp ((k : ℝ) / L) ^ (-b)) := by
  apply ((Real.summable_abs_int_rpow hb).div_const (L ^ (-b))).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg
    (show 0 ≤ jp ((k : ℝ) / L) ^ (-b) from Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
  have hkn : (k : ℝ) / L ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hk) hL.ne'
  have hbase : |(k : ℝ) / L| ≤ jp ((k : ℝ) / L) := by
    rw [jp, ← Real.sqrt_sq_eq_abs ((k : ℝ) / L)]
    apply Real.sqrt_le_sqrt
    linarith only [sq_nonneg ((k : ℝ) / L)]
  have h := Real.rpow_le_rpow_of_nonpos (z := -b) (abs_pos.mpr hkn) hbase (by linarith only [hb])
  rw [abs_div, abs_of_pos hL, Real.div_rpow (abs_nonneg _) hL.le] at h
  exact h

private theorem summable_inverse_jp_sq (L : ℝ) (hL : 0 < L) :
    Summable (fun k : ℤ => (jp ((k : ℝ) / L) ^ 2)⁻¹) := by
  have hh := summable_jp_negative L hL 2 (by norm_num)
  change Summable (fun k : ℤ => jp ((k : ℝ) / L) ^ (-(2 : ℝ))) at hh
  apply hh.congr
  intro k
  have hp : 0 ≤ jp ((k : ℝ) / L) := Real.sqrt_nonneg _
  rw [Real.rpow_neg hp 2, Real.rpow_two]

private theorem norm_coeff_bcf_bound (M : ℝ) (k : ℤ) (f : ℝ →ᵇ ℂ) :
    ‖Periodic.coeff M k f‖ ≤ (‖Periodic.modeB M k‖ * |2 * Real.pi * M|) * ‖f‖ := by
  unfold Periodic.coeff
  calc
    ‖∫ x in (0 : ℝ)..2 * Real.pi * M, f x * starRingEnd ℂ (Periodic.mode M k x)‖ ≤
        (‖f‖ * ‖Periodic.modeB M k‖) * |2 * Real.pi * M - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x _
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (f.norm_coe_le_norm x)
        ((Periodic.modeB M k).norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [sub_zero]; ring

private def coefficientBCF (M : ℝ) (k : ℤ) : (ℝ →ᵇ ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => Periodic.coeff M k f
      map_add' := by
        intro f g
        exact Periodic.coeff_add M k f g f.continuous g.continuous
      map_smul' := by
        intro c f
        have heq : c • (f : ℝ → ℂ) = (c : ℂ) • (f : ℝ → ℂ) := by
          funext x
          simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        change Periodic.coeff M k (c • f) = c • Periodic.coeff M k f
        rw [heq, Periodic.coeff_const_smul, Complex.real_smul] }
    (‖Periodic.modeB M k‖ * |2 * Real.pi * M|) (norm_coeff_bcf_bound M k)

private theorem fourier_tail_bound (L N : ℝ) (hL : 0 < L) (f : ℝ →ᵇ ℂ)
    (hper : Function.Periodic f (2 * Real.pi * L)) (R : ℝ) (_hR : 0 ≤ R)
    (hcoeff : ∀ k : ℤ, ‖Periodic.coeff L k f‖ * ‖Periodic.modeB L k‖ ≤
      R * (jp ((k : ℝ) / L) ^ 2)⁻¹) (x : ℝ) :
    ‖f x - Periodic.proj L N f.toContinuousMap x‖ ≤ galDelta L N * R := by
  classical
  let F := fun k : ℤ => Periodic.coeff L k f • Periodic.modeB L k
  have hsn : Summable (fun k => ‖F k‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => by simpa only [F, norm_smul] using hcoeff k)
    ((summable_inverse_jp_sq L hL).mul_left R)
  have hs : Summable F := hsn.of_norm
  let g : ℝ →ᵇ ℂ := ∑' k, F k
  have hgc (k : ℤ) : Periodic.coeff L k g = Periodic.coeff L k f := by
    have hh := (coefficientBCF L k).map_tsum hs
    change Periodic.coeff L k g = ∑' j, Periodic.coeff L k (F j) at hh
    rw [hh]
    have hm (j : ℤ) : Periodic.coeff L k (F j) =
        if j = k then Periodic.coeff L k f else 0 := by
      change Periodic.coeff L k (Periodic.coeff L j f • (Periodic.mode L j : ℝ → ℂ)) = _
      rw [Periodic.coeff_const_smul, Periodic.coeff_mode L hL]
      by_cases hj : j = k
      · subst j
        simp only [ite_true, mul_one]
      · simp only [hj, Ne.symm hj, ↓reduceIte, mul_zero]
    simp only [hm, tsum_ite_eq]
  have hgp : Function.Periodic g (2 * Real.pi * L) := by
    intro y
    have h1 := (BoundedContinuousFunction.evalCLM ℂ (y + 2 * Real.pi * L)).map_tsum hs
    have h2 := (BoundedContinuousFunction.evalCLM ℂ y).map_tsum hs
    change g (y + 2 * Real.pi * L) = ∑' k, F k (y + 2 * Real.pi * L) at h1
    change g y = ∑' k, F k y at h2
    rw [h1, h2]
    apply tsum_congr
    intro k
    change Periodic.coeff L k f * Periodic.mode L k (y + 2 * Real.pi * L) =
      Periodic.coeff L k f * Periodic.mode L k y
    rw [Periodic.periodic_mode L hL k y]
  have heq : (f : ℝ → ℂ) = g := Periodic.eq_of_coeff_eq L hL f g f.continuous g.continuous
    hper hgp (fun k => (hgc k).symm)
  let S := Periodic.modes L N
  let H := fun k : {k : ℤ // k ∉ S} => F k.1
  have hH : Summable H := hs.subtype _
  have hHn : Summable (fun k => ‖H k‖) := hsn.subtype _
  have hsplit : g = (∑ k ∈ S, F k) + ∑' k, H k := by
    exact (hs.sum_add_tsum_compl (s := S)).symm
  have hlow : (∑ k ∈ S, F k) x = Periodic.proj L N f.toContinuousMap x := by
    rfl
  rw [congrFun heq x, hsplit, add_apply, ← hlow, add_sub_cancel_left]
  calc
    ‖(∑' k, H k) x‖ ≤ ‖∑' k, H k‖ := (∑' k, H k).norm_coe_le_norm x
    _ ≤ ∑' k, ‖H k‖ := norm_tsum_le_tsum_norm hHn
    _ ≤ ∑' k : {k : ℤ // k ∉ S}, (jp ((k.1 : ℝ) / L) ^ 2)⁻¹ * R := by
      apply Summable.tsum_le_tsum _ hHn
        (((summable_inverse_jp_sq L hL).subtype _).mul_right R)
      intro k
      change ‖Periodic.coeff L k.1 f • Periodic.modeB L k.1‖ ≤ _
      rw [norm_smul]
      simpa only [mul_comm R, Function.comp_apply] using hcoeff k.1
    _ = galDelta L N * R := by
      rw [tsum_mul_right]
      apply congrArg (fun r : ℝ => r * R)
      calc
        (∑' k : {k : ℤ // k ∉ S}, (jp ((k.1 : ℝ) / L) ^ 2)⁻¹) =
            ∑' k : ℤ, {k : ℤ | k ∉ S}.indicator
              (fun k : ℤ => (jp ((k : ℝ) / L) ^ 2)⁻¹) k :=
          tsum_subtype {k : ℤ | k ∉ S} (fun k : ℤ => (jp ((k : ℝ) / L) ^ 2)⁻¹)
        _ = galDelta L N := by
          apply tsum_congr
          intro k
          change _ = if k ∈ S then 0 else (jp ((k : ℝ) / L) ^ 2)⁻¹
          by_cases hk : k ∈ S
          · simp only [indicator_apply, mem_ofPred_eq, hk, not_true_eq_false, ↓reduceIte]
          · simp only [indicator_apply, mem_ofPred_eq, hk, not_false_eq_true, ↓reduceIte]

private theorem exp_kernel_integral_le (a t : ℝ) (ha : 0 < a) (_ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s))) ≤ a⁻¹ := by
  have hd (s : ℝ) : HasDerivAt (fun s => Real.exp (-a * (t - s)) / a)
      (Real.exp (-a * (t - s))) s := by
    have hh := (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-a)).exp.div_const a
    convert hh using 1
    · rfl
    · change Real.exp (-a * (t - s)) = Real.exp (-a * (t - s)) * (-a * (0 - 1)) / a
      field_simp
      ring
  have hc : Continuous (fun s : ℝ => Real.exp (-a * (t - s))) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)
  rw [hi]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero, one_div]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le ha.le)

private theorem scalar_convolution_bound (a t C : ℝ) (ha : 0 < a) (ht : 0 ≤ t)
    (b : ℝ → ℂ) (hC : 0 ≤ C) (hb : ∀ s ∈ Icc 0 t, ‖b s‖ ≤ C) :
    ‖∫ s in (0 : ℝ)..t, (Real.exp (-a * (t - s)) : ℂ) * b s‖ ≤ C * a⁻¹ := by
  have hc : Continuous (fun s : ℝ => Real.exp (-a * (t - s)) * C) := by fun_prop
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s)) * C := by
      apply intervalIntegral.norm_integral_le_of_norm_le ht _ (hc.intervalIntegrable 0 t)
      exact ae_of_all _ fun s hs => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hb s ⟨hs.1.le, hs.2⟩) (Real.exp_pos _).le
    _ = (∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s))) * C :=
      intervalIntegral.integral_mul_const C _
    _ ≤ C * a⁻¹ := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_right (exp_kernel_integral_le a t ha ht) hC

private theorem norm_modeB_le (L : ℝ) (k : ℤ) (hL : 0 < L) :
    ‖Periodic.modeB L k‖ ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) := by
  apply (BoundedContinuousFunction.norm_le (Real.rpow_nonneg (by positivity) _)).mpr
  intro x
  change ‖(((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp ((((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I)‖ ≤ _
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]

private theorem field_sup_bound (u : C(ℝ × ℝ, ℂ)) (T : ℝ)
    (hu : IsBUCOn T (fun s x => u (s, x))) (s x : ℝ) (hs : s ∈ Icc 0 T) :
    ‖u (s, x)‖ ≤ (⨆ z ∈ Icc 0 T ×ˢ (univ : Set ℝ), ‖u z‖ₑ).toReal := by
  obtain ⟨C, hC⟩ := hu.1
  have htop : (⨆ z ∈ Icc 0 T ×ˢ (univ : Set ℝ), ‖u z‖ₑ) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top : ENNReal.ofReal C ≠ ∞)
    apply iSup₂_le
    intro z hz
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC z.1 hz.1 z.2)
  have hle : ‖u (s, x)‖ₑ ≤ ⨆ z ∈ Icc 0 T ×ˢ (univ : Set ℝ), ‖u z‖ₑ :=
    le_iSup_of_le (s, x) (le_iSup_of_le ⟨hs, mem_univ _⟩ le_rfl)
  simpa only [toReal_enorm] using ENNReal.toReal_mono htop hle

private theorem periodic_duhamel_tail (L N T R : ℝ) (hL : 0 < L) (hR : 0 ≤ R)
    (G : ℝ → ℝ → ℂ) (hG : IsBUCOn T G)
    (hGp : ∀ s, Function.Periodic (G s) (2 * Real.pi * L))
    (hGR : ∀ s ∈ Icc 0 T, ∀ x, ‖G s x‖ ≤ R)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    ‖duhamelD 1 G t x - Periodic.proj L N
      ⟨duhamelD 1 G t, (bucOn_slice (isBUCOn_duhamelD hG 1) ht).2.continuous⟩ x‖ ≤
        galDelta L N * R := by
  let P := 2 * Real.pi * L
  have hP : 0 < P := by dsimp [P]; positivity
  let m := P ^ (-(1 / 2 : ℝ))
  have hm : 0 ≤ m := Real.rpow_nonneg hP.le _
  have hcancel : P * (m * m) = 1 := by
    dsimp only [m]
    rw [← Real.rpow_add hP]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hP.ne']
  let D : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (duhamelD 1 G t) (bucOn_slice (isBUCOn_duhamelD hG 1) ht).2.continuous
    (bucOn_slice (isBUCOn_duhamelD hG 1) ht).1.choose
    (bucOn_slice (isBUCOn_duhamelD hG 1) ht).1.choose_spec
  have hDper : Function.Periodic D P := by
    intro y
    have he : (fun s z => G s (z + P)) = G := by
      funext s z
      exact hGp s z
    have hh := duhamelD_comp_add_right 1 P G t y
    rw [he] at hh
    exact hh.symm
  apply fourier_tail_bound L N hL D hDper R hR _ x
  intro k
  let a := jp ((k : ℝ) / L) ^ 2
  have ha : 0 < a := by dsimp [a, jp]; positivity
  have hC (s : ℝ) (hs : s ∈ Icc 0 t) : ‖Periodic.coeff L k (G s)‖ ≤ P * m * R := by
    unfold Periodic.coeff
    calc
      _ ≤ (R * m) * |2 * Real.pi * L - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro y _
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hGR s ⟨hs.1, hs.2.trans ht.2⟩ y)
          (((Periodic.modeB L k).norm_coe_le_norm y).trans (norm_modeB_le L k hL))
          (norm_nonneg _) hR
      _ = P * m * R := by rw [sub_zero, abs_of_pos hP]; ring
  have hdc : ‖Periodic.coeff L k D‖ ≤ (P * m * R) * a⁻¹ := by
    rw [show Periodic.coeff L k D = Periodic.coeff L k (duhamelD 1 G t) from rfl,
      coeff_duhamelD L T t hL ht G hG (fun s _ => hGp s) k]
    simp_rw [show ∀ s, -(t - s) * jp ((k : ℝ) / L) ^ 2 = -a * (t - s) by
      intro s; dsimp only [a]; ring]
    exact scalar_convolution_bound a t (P * m * R) ha ht.1 _ (by positivity) hC
  calc
    ‖Periodic.coeff L k D‖ * ‖Periodic.modeB L k‖ ≤ ((P * m * R) * a⁻¹) * m :=
      mul_le_mul hdc (norm_modeB_le L k hL) (norm_nonneg _) (by positivity)
    _ = R * a⁻¹ := by
      calc
        _ = (P * (m * m)) * R * a⁻¹ := by ring
        _ = _ := by rw [hcancel, one_mul]

/-- Lemma S9.2(a)–(c): the Duhamel part `I_ψ = ℓ - ψ` has summable coefficients;
`‖I_ψ(t) - Π_N I_ψ(t)‖_∞ ≤ δ_N ‖ψ‖_T^p`. -/
theorem duhamelPart_tail_le (p L N T : ℝ) (hp : 1 < p) (hL : 0 < L) (hN : 0 < N) (hT : 0 < T)
    (q : NoiseSpace × C(ℝ, ℂ)) (hq : q.2 ∈ perSet L) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    ‖(linPart L t q - timeSlice t (contSol p L q)) x -
        Periodic.proj L N (linPart L t q - timeSlice t (contSol p L q)) x‖ ≤
      galDelta L N * (⨆ z ∈ Set.Icc 0 T ×ˢ (Set.univ : Set ℝ), ‖contSol p L q z‖ₑ).toReal ^ p := by
  have _ := hN
  have _ := hT
  let R := (⨆ z ∈ Icc 0 T ×ˢ (univ : Set ℝ), ‖contSol p L q z‖ₑ).toReal
  let G := fun s y => nlsNonlin p (contSol p L q (s, y))
  have hG := contSol_nonlinear_bucOn p L T hp hL q hq
  have hψ : IsBUCOn T (fun s y => contSol p L q (s, y)) :=
    periodic_field_bucOn (2 * Real.pi * L) T (by positivity) _ (contSol p L q).continuous
      (fun s => (contSol_spec p L hp hL q hq).1.2 s)
  have hGR (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) : ‖G s y‖ ≤ R ^ p := by
    rw [show G s y = nlsNonlin p (contSol p L q (s, y)) from rfl,
      norm_nlsNonlin p hp.le]
    exact Real.rpow_le_rpow (norm_nonneg _) (field_sup_bound _ T hψ s y hs) (by linarith)
  have hGp (s : ℝ) : Function.Periodic (G s) (2 * Real.pi * L) := by
    intro y
    dsimp only [G]
    rw [(contSol_spec p L hp hL q hq).1.2 s y]
  have hφ := bucOn_slice (periodic_field_bucOn (2 * Real.pi * L) 0 (by positivity)
    (fun _ y => q.2 y) (q.2.continuous.comp continuous_snd) (fun _ => hq))
    (show (0 : ℝ) ∈ Icc 0 0 from ⟨le_rfl, le_rfl⟩)
  have hheat : Continuous (heatSG 1 t q.2) := (isBUC_heatSG hφ 1 t).2.continuous
  have hlp (y : ℝ) : linPart L t q y = heatSG 1 t q.2 y + linearObject L stdNoise q.1 (t, y) := by
    simp only [linPart, hq, ↓reduceIte, ContinuousMap.add_apply,
      heatSlice, hheat, ↓reduceDIte, ContinuousMap.coe_mk, timeSlice, ContinuousMap.comp_apply]
  have he : linPart L t q - timeSlice t (contSol p L q) =
      ⟨duhamelD 1 G t, (bucOn_slice (isBUCOn_duhamelD hG 1) ht).2.continuous⟩ := by
    ext y
    change linPart L t q y - contSol p L q (t, y) = duhamelD 1 G t y
    rw [hlp]
    have hm := (contSol_spec p L hp hL q hq).2.2 t ht.1 y
    change contSol p L q (t, y) = _ - duhamelD 1 G t y at hm
    rw [hm]
    ring
  rw [he]
  exact periodic_duhamel_tail L N T (R ^ p) hL (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    G hG hGp hGR t ht x

private theorem monotone_integral_comparison {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : E → ℝ)
    (hgrad : Continuous (gradient U))
    (hmono : ∀ v w, 0 ≤ inner ℝ (gradient U v - gradient U w) (v - w))
    (A B E₀ : ℝ → E) (hA : Continuous A) (hB : Continuous B) (hE : Continuous E₀)
    (heq : ∀ t, 0 ≤ t → A t - B t =
      ∫ s in (0 : ℝ)..t, (-gradient U (A s) + gradient U (B s) - E₀ s))
    (t : ℝ) (ht : 0 ≤ t) : ‖A t - B t‖ ≤ ∫ s in (0 : ℝ)..t, ‖E₀ s‖ := by
  let u := fun s => A s - B s
  let g := fun s => -gradient U (A s) + gradient U (B s) - E₀ s
  have hg : Continuous g := ((hgrad.comp hA).neg.add (hgrad.comp hB)).sub hE
  have hu : Continuous u := hA.sub hB
  have h0 : u 0 = 0 := by simpa only [intervalIntegral.integral_same] using heq 0 le_rfl
  by_cases ht0 : t = 0
  · subst t
    rw [show A 0 - B 0 = u 0 from rfl, h0, norm_zero, intervalIntegral.integral_same]
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hder (s : ℝ) (hs : s ∈ Ioo 0 t \ (∅ : Set ℝ)) : HasDerivAt u (g s) s := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    apply hi.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hs.1.1] with r hr
    exact heq r hr.le
  have hineq (s : ℝ) : inner ℝ (u s) (g s) ≤ ‖E₀ s‖ * ‖u s‖ := by
    have hm := hmono (A s) (B s)
    have hh := real_inner_le_norm (u s) (-E₀ s)
    rw [norm_neg] at hh
    have he : inner ℝ (u s) (g s) =
        -inner ℝ (gradient U (A s) - gradient U (B s)) (u s) +
          inner ℝ (u s) (-E₀ s) := by
      dsimp only [g]
      rw [real_inner_comm (u s) (gradient U (A s) - gradient U (B s))]
      simp only [inner_sub_right, inner_add_right, inner_neg_right]
      ring
    rw [he]
    change 0 ≤ inner ℝ (gradient U (A s) - gradient U (B s)) (u s) at hm
    nlinarith
  have hh := gronwall_piecewise t 0 htp le_rfl ∅ countable_empty u g
    (fun s => ‖E₀ s‖) hu.continuousOn hder (hg.norm.intervalIntegrable 0 t)
    (hE.norm.intervalIntegrable 0 t) (fun _ => norm_nonneg _)
    (fun s _ => by simpa only [zero_mul, zero_add] using hineq s) t ⟨ht, le_rfl⟩
  simpa only [zero_mul, Real.exp_zero, h0, norm_zero, mul_zero, one_mul, zero_add] using hh

private theorem norm_projected_coeff_le (L N : ℝ) (hL : 0 < L) (f : C(ℝ, ℂ))
    (hper : Function.Periodic f (2 * Real.pi * L)) :
    ‖toGalE L N (Periodic.coeffVec L f)‖ ≤ perLpNorm L 2 f := by
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (∑ k : ↥(Periodic.modes L N), ‖Periodic.coeff L k.1 f‖ ^ 2) ≤
    (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖f x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  change (∑ k ∈ (Periodic.modes L N).attach, ‖Periodic.coeff L k.1 f‖ ^ 2) ≤ _
  have hs := Periodic.hasSum_norm_coeff_sq L hL f f.continuous hper
  calc
    _ = ∑ j ∈ Periodic.modes L N, ‖Periodic.coeff L j f‖ ^ 2 :=
      Finset.sum_attach (Periodic.modes L N) (fun j => ‖Periodic.coeff L j f‖ ^ 2)
    _ ≤ _ := (hs.summable.sum_le_tsum (Periodic.modes L N)
      (fun _ _ => sq_nonneg _)).trans_eq hs.tsum_eq

private theorem continuous_field_coeff (L : ℝ) (u : C(ℝ × ℝ, ℂ)) (k : ℤ) :
    Continuous (fun t => Periodic.coeff L k (timeSlice t u)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact u.continuous.mul (((Periodic.mode L k).continuous.comp continuous_snd).star)

private theorem continuous_projected_field (L N : ℝ) (u : C(ℝ × ℝ, ℂ)) :
    Continuous (fun z : ℝ × ℝ => Periodic.proj L N (timeSlice z.1 u) z.2) := by
  simp only [Periodic.proj, Periodic.synthB, BoundedContinuousFunction.coe_toContinuousMap,
    sum_apply, smul_apply, smul_eq_mul]
  change Continuous (fun z : ℝ × ℝ => ∑ k ∈ Periodic.modes L N,
    Periodic.coeff L k (timeSlice z.1 u) * Periodic.mode L k z.2)
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_field_coeff L u k).comp continuous_fst).mul
      ((Periodic.mode L k).continuous.comp continuous_snd)

private theorem continuous_gradient_galPotential (p L N : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hN : 0 < N) : Continuous (gradient (galPotE p L N)) := by
  have hU := isLangevinPotential_galPotE p L N hp hL hN
  have hc : ContDiff ℝ 1 (gradient (galPotE p L N)) := by
    change ContDiff ℝ 1 ((InnerProductSpace.toDual ℝ (GalE L N)).symm ∘
      fun q => fderiv ℝ (galPotE p L N) q)
    exact (InnerProductSpace.toDual ℝ (GalE L N)).symm.contDiff.comp
      (hU.contDiff.fderiv_right (by norm_num))
  exact hc.continuous

/-- Lemma S9.3 (deterministic comparison through monotonicity). -/
theorem galLanSol_coeff_sub_le (p L N : ℝ) (hp : 1 < p) (hL : 0 < L) (hN : 0 < N) :
    ∀ᵐ ω ∂noiseP, ∀ φ₀ ∈ perSet L, ∀ t, 0 ≤ t → ∀ k : ↥(Periodic.modes L N),
      ‖galLanSol p L N (ω, φ₀) t k - Periodic.coeff L k.1 (timeSlice t (contSol p L (ω, φ₀)))‖ ≤
        ∫ s in (0 : ℝ)..t, perLpNorm L 2 (fun x ↦
          nlsNonlin p (Periodic.proj L N (timeSlice s (contSol p L (ω, φ₀))) x) -
            nlsNonlin p (contSol p L (ω, φ₀) (s, x))) := by
  filter_upwards [contSol_coeff p L hp hL] with ω hω
  intro φ₀ hφ t ht k
  let ψ := contSol p L (ω, φ₀)
  let A := fun r => galLanSol p L N (ω, φ₀) r
  let B := fun r => toGalE L N (Periodic.coeffVec L (timeSlice r ψ))
  let C := fun r => toGalE L N (fun j => Periodic.coeff L j (fun y => nlsNonlin p (ψ (r, y))))
  let D : ℝ → GalE L N := fun r => (galEquiv L N).symm
    (fun j => (jp ((j.1 : ℝ) / L) ^ 2 : ℂ) * B r j)
  let U := galPotE p L N
  let E₀ := fun r => gradient U (B r) - D r - C r
  have hA : Continuous A := (galLanSol p L N (ω, φ₀)).continuous
  have hB : Continuous B := (galEquiv L N).symm.continuous.comp
    (continuous_pi fun j => continuous_field_coeff L ψ j.1)
  have hC : Continuous C := (galEquiv L N).symm.continuous.comp
    (continuous_pi fun j => contSol_coeff_continuous p L hp (ω, φ₀) j.1)
  have hD : Continuous D := (galEquiv L N).symm.continuous.comp
    (continuous_pi fun j => continuous_const.mul
      ((EuclideanSpace.proj j).continuous.comp hB))
  have hgrad : Continuous (gradient U) := continuous_gradient_galPotential p L N hp hL hN
  have hE : Continuous E₀ := ((hgrad.comp hB).sub hD).sub hC
  have heq (r : ℝ) (hr : 0 ≤ r) : A r - B r =
      ∫ s in (0 : ℝ)..r, (-gradient U (A s) + gradient U (B s) - E₀ s) := by
    have hga := (isLangevinSol_langevinSol U (1 / 2) 0 (galA p L N) p 0
      (isLangevinPotential_galPotE p L N hp hL hN)
      (toGalE L N (Periodic.coeffVec L φ₀)) (Real.sqrt 2 • galBrown L N stdNoise ω)).2 r hr
    have hgaC : Continuous (fun s => gradient U (A s)) := hgrad.comp hA
    have hgc : Continuous (fun s => D s + C s - gradient U (A s)) :=
      (hD.add hC).sub hgaC
    apply PiLp.ext
    intro j
    have hiA := (EuclideanSpace.proj j).intervalIntegral_comp_comm (μ := volume)
      (hgaC.intervalIntegrable 0 r)
    have h1 := congrArg (fun a : GalE L N => a j) hga
    change A r j = Periodic.coeff L j.1 φ₀ +
      (Real.sqrt 2 : ℂ) * brownMode L stdNoise j.1 ω r -
        (∫ s in (0 : ℝ)..r, gradient U (A s)) j at h1
    change (∫ s in (0 : ℝ)..r, (gradient U (A s)) j) =
      (∫ s in (0 : ℝ)..r, gradient U (A s)) j at hiA
    rw [← hiA] at h1
    have h2 := hω φ₀ hφ r hr j.1
    change B r j = Periodic.coeff L j.1 φ₀ +
      (Real.sqrt 2 : ℂ) * brownMode L stdNoise j.1 ω r -
        ∫ s in (0 : ℝ)..r, (D s j + C s j) at h2
    have hsub : A r j - B r j =
        (∫ s in (0 : ℝ)..r, D s j + C s j) -
          ∫ s in (0 : ℝ)..r, (gradient U (A s)) j := by
      linear_combination h1 - h2
    have hi1 : IntervalIntegrable (fun s => D s j + C s j) volume 0 r :=
      (((EuclideanSpace.proj j).continuous.comp hD).add
        ((EuclideanSpace.proj j).continuous.comp hC)).intervalIntegrable 0 r
    have hi2 : IntervalIntegrable (fun s => (gradient U (A s)) j) volume 0 r :=
      ((EuclideanSpace.proj j).continuous.comp hgaC).intervalIntegrable 0 r
    have hi := (EuclideanSpace.proj j).intervalIntegral_comp_comm (μ := volume)
      (hgc.intervalIntegrable 0 r)
    change (∫ s in (0 : ℝ)..r, (D s + C s - gradient U (A s)) j) =
      (∫ s in (0 : ℝ)..r, D s + C s - gradient U (A s)) j at hi
    have he : (fun s => -gradient U (A s) + gradient U (B s) - E₀ s) =
        (fun s => D s + C s - gradient U (A s)) := by
      funext s
      dsimp only [E₀]
      abel
    rw [he]
    change A r j - B r j = (∫ s in (0 : ℝ)..r, D s + C s - gradient U (A s)) j
    rw [← hi, hsub, ← intervalIntegral.integral_sub hi1 hi2]
    apply intervalIntegral.integral_congr
    intro s _
    rfl
  have hmono (v w : GalE L N) : 0 ≤ inner ℝ (gradient U v - gradient U w) (v - w) := by
    simpa only [neg_zero, zero_mul] using
      (isLangevinPotential_galPotE p L N hp hL hN).monotone.2 v w
  have hcomp := monotone_integral_comparison U hgrad hmono A B E₀ hA hB hE heq t ht
  have herr (r : ℝ) : ‖E₀ r‖ ≤ perLpNorm L 2 (fun y =>
      nlsNonlin p (Periodic.proj L N (timeSlice r ψ) y) - nlsNonlin p (ψ (r, y))) := by
    let f : C(ℝ, ℂ) := ⟨fun y => nlsNonlin p (Periodic.proj L N (timeSlice r ψ) y) -
      nlsNonlin p (ψ (r, y)), by
        apply Continuous.sub
        · exact (contDiff_nlsNonlin_of_one_lt p hp).continuous.comp
            (Periodic.proj L N (timeSlice r ψ)).continuous
        · exact (contDiff_nlsNonlin_of_one_lt p hp).continuous.comp (timeSlice r ψ).continuous⟩
    have hfper : Function.Periodic f (2 * Real.pi * L) := by
      intro y
      change nlsNonlin p (Periodic.proj L N (timeSlice r ψ) (y + 2 * Real.pi * L)) -
        nlsNonlin p (ψ (r, y + 2 * Real.pi * L)) = _
      have hh : Periodic.proj L N (timeSlice r ψ) (y + 2 * Real.pi * L) =
          Periodic.proj L N (timeSlice r ψ) y :=
        Periodic.periodic_synthB L hL (Periodic.modes L N) _ y
      rw [hh, (contSol_spec p L hp hL (ω, φ₀) hφ).1.2 r y]
      rfl
    have he : E₀ r = toGalE L N (Periodic.coeffVec L f) := by
      apply PiLp.ext
      intro j
      dsimp only [E₀, U]
      rw [gradient_galPotE p L N hp hL]
      change (jp ((j.1 : ℝ) / L) ^ 2 : ℂ) * B r j +
        Periodic.coeff L j.1 (fun y => nlsNonlin p
          (Periodic.ofGalB L N (galEquiv L N (B r)) y)) - D r j - C r j = _
      have hproj : (fun y => Periodic.ofGalB L N (galEquiv L N (B r)) y) =
          (Periodic.proj L N (timeSlice r ψ) : ℝ → ℂ) := by
        have hb : galEquiv L N (B r) = Periodic.toGal L N
            (Periodic.coeffVec L (timeSlice r ψ)) := (galEquiv L N).apply_symm_apply _
        rw [hb]
        funext y
        simp only [Periodic.ofGalB, Periodic.proj, Periodic.synthB,
          BoundedContinuousFunction.coe_toContinuousMap, sum_apply, smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Periodic.galExt, hj, ↓reduceDIte, Periodic.toGal, Periodic.coeffVec]
      have hc : Periodic.coeff L j.1 f = Periodic.coeff L j.1
          (fun y => nlsNonlin p (Periodic.proj L N (timeSlice r ψ) y)) - C r j := by
        change Periodic.coeff L j.1 ((fun y => nlsNonlin p
          (Periodic.proj L N (timeSlice r ψ) y)) - (fun y => nlsNonlin p (ψ (r, y)))) = _
        rw [sub_eq_add_neg, Periodic.coeff_add]
        · have hn := Periodic.coeff_const_smul L j.1 (-1)
            (fun y => nlsNonlin p (ψ (r, y)))
          simp only [neg_one_smul, neg_one_mul] at hn
          rw [hn]
          change _ = _ - Periodic.coeff L j.1 (fun y => nlsNonlin p (ψ (r, y)))
          ring
        · exact (contDiff_nlsNonlin_of_one_lt p hp).continuous.comp
            (Periodic.proj L N (timeSlice r ψ)).continuous
        · exact ((contDiff_nlsNonlin_of_one_lt p hp).continuous.comp
            (timeSlice r ψ).continuous).neg
      change _ = Periodic.coeff L j.1 f
      rw [hc]
      have hf := congrArg (fun h : ℝ → ℂ => fun y => nlsNonlin p (h y)) hproj
      change (jp ((j.1 : ℝ) / L) ^ 2 : ℂ) * B r j +
        Periodic.coeff L j.1 (fun y => nlsNonlin p
          (Periodic.ofGalB L N (galEquiv L N (B r)) y)) -
        (jp ((j.1 : ℝ) / L) ^ 2 : ℂ) * B r j - C r j = _
      rw [hf]
      ring
    rw [he]
    exact norm_projected_coeff_le L N hL f hfper
  have hR : Continuous (fun r => perLpNorm L 2 (fun y =>
      nlsNonlin p (Periodic.proj L N (timeSlice r ψ) y) - nlsNonlin p (ψ (r, y)))) := by
    unfold perLpNorm
    apply Continuous.rpow_const
    · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      apply Continuous.rpow_const
      · exact (((contDiff_nlsNonlin_of_one_lt p hp).continuous.comp
          (continuous_projected_field L N ψ)).sub
          ((contDiff_nlsNonlin_of_one_lt p hp).continuous.comp ψ.continuous)).norm
      · intro _
        exact Or.inr (by norm_num)
    · intro _
      exact Or.inr (by norm_num)
  exact (PiLp.norm_apply_le (A t - B t) k).trans (hcomp.trans
    (intervalIntegral.integral_mono_on ht (hE.norm.intervalIntegrable 0 t)
      (hR.intervalIntegrable 0 t) (fun r _ => herr r)))

private theorem memLp_period_continuous {V : Type*} [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (L : ℝ) (r : ℝ≥0∞) (f : ℝ → V) (hf : Continuous f) :
    MemLp f r (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi * L))) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * Real.pi * L))).exists_bound_of_continuousOn
    hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun x hx => hC x ⟨hx.1.le, hx.2⟩

private theorem perLpNorm_eq_lpNorm (L r : ℝ) (hL : 0 < L) (hr : 0 < r)
    (f : ℝ → ℂ) (hf : Continuous f) :
    perLpNorm L r f = lpNorm f (ENNReal.ofReal r)
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi * L))) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hr.le, perLpNorm, one_div,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi * L by positivity)]

private theorem perLpNorm_two_le (L p : ℝ) (hL : 0 < L) (hp : 1 < p)
    (f : ℝ → ℂ) (hf : Continuous f) :
    perLpNorm L 2 f ≤ perLpNorm L (2 * p) f *
      (2 * Real.pi * L) ^ (1 / 2 - 1 / (2 * p)) := by
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi * L))
  have hm := memLp_period_continuous L (ENNReal.ofReal (2 * p)) f hf
  have hpow : 0 ≤ 1 / (2 : ℝ) - 1 / (2 * p) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
    (p := ENNReal.ofReal 2) (q := ENNReal.ofReal (2 * p))
    (ENNReal.ofReal_le_ofReal (by linarith)) hf.aestronglyMeasurable
  have hfin : eLpNorm f (ENNReal.ofReal (2 * p)) μ *
      μ univ ^ (1 / (ENNReal.ofReal 2).toReal - 1 / (ENNReal.ofReal (2 * p)).toReal) ≠ ∞ := by
    apply ENNReal.mul_ne_top hm.eLpNorm_ne_top
    simp only [ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 * p by linarith),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.rpow_ne_top_of_nonneg hpow (measure_ne_top μ univ)
  have hreal := ENNReal.toReal_mono hfin hh
  rw [perLpNorm_eq_lpNorm L 2 hL (by norm_num) f hf,
    perLpNorm_eq_lpNorm L (2 * p) hL (by linarith) f hf]
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
      (show (0 : ℝ) ≤ 2 * p by linarith), ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    μ, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 * Real.pi * L by positivity), sub_zero,
    toReal_eLpNorm] using hreal

private theorem rpow_add_bound (a b q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ max 1 (2 ^ (q - 1)) * (a ^ q + b ^ q) := by
  by_cases hq1 : q ≤ 1
  · have hh := NNReal.rpow_add_le_add_rpow (⟨a, ha⟩ : ℝ≥0) (⟨b, hb⟩ : ℝ≥0) hq hq1
    have hr : (a + b) ^ q ≤ a ^ q + b ^ q := by exact_mod_cast hh
    exact hr.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · have hh := NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨a, ha⟩ : ℝ≥0) (⟨b, hb⟩ : ℝ≥0) (le_of_not_ge hq1)
    have hr : (a + b) ^ q ≤ (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by exact_mod_cast hh
    exact hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem norm_nonlin_perturbation_le (p R : ℝ) (hp : 1 < p) (hR : 0 ≤ R)
    (v y : ℂ) (hv : ‖v‖ ≤ R) :
    ‖nlsNonlin p (v + y) - nlsNonlin p v‖ ≤
      p * max 1 (2 ^ (p - 2)) * (R ^ (p - 1) * ‖y‖ + ‖y‖ ^ p) := by
  have hmax : max ‖v + y‖ ‖v‖ ≤ R + ‖y‖ :=
    max_le ((norm_add_le _ _).trans (by linarith)) (by linarith [norm_nonneg y])
  have hh := norm_nlsNonlin_sub_le_max p hp (v + y) v
  rw [add_sub_cancel_left] at hh
  have hpow := rpow_add_bound R ‖y‖ (p - 1) hR (norm_nonneg _) (by linarith)
  rw [sub_sub] at hpow
  norm_num only [one_add_one_eq_two] at hpow
  have hy : ‖y‖ ^ (p - 1) * ‖y‖ = ‖y‖ ^ p := by
    rw [← Real.rpow_add_one' (norm_nonneg _) (by linarith : p - 1 + 1 ≠ 0)]
    congr 1
    ring
  calc
    _ ≤ p * (R + ‖y‖) ^ (p - 1) * ‖y‖ := hh.trans (by
      gcongr)
    _ ≤ p * (max 1 (2 ^ (p - 2)) * (R ^ (p - 1) + ‖y‖ ^ (p - 1))) * ‖y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (norm_nonneg _)
    _ = _ := by linear_combination (p * max 1 (2 ^ (p - 2))) * hy

private theorem perLpNorm_nonneg (L r : ℝ) (hL : 0 < L) (hr : 0 < r)
    (f : ℝ → ℂ) (hf : Continuous f) : 0 ≤ perLpNorm L r f := by
  rw [perLpNorm_eq_lpNorm L r hL hr f hf]
  exact lpNorm_nonneg

private theorem perLpNorm_mono (L r : ℝ) (hL : 0 < L) (hr : 0 < r)
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    perLpNorm L r f ≤ perLpNorm L r g := by
  rw [perLpNorm_eq_lpNorm L r hL hr f hf, perLpNorm_eq_lpNorm L r hL hr g hg]
  exact ENNReal.toReal_mono (memLp_period_continuous L _ g hg).eLpNorm_ne_top
    (eLpNorm_mono hf.aestronglyMeasurable hfg)

private theorem perLpNorm_add (L r : ℝ) (hL : 0 < L) (hr : 1 ≤ r)
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    perLpNorm L r (f + g) ≤ perLpNorm L r f + perLpNorm L r g := by
  rw [perLpNorm_eq_lpNorm L r hL (by linarith) _ (hf.add hg),
    perLpNorm_eq_lpNorm L r hL (by linarith) f hf,
    perLpNorm_eq_lpNorm L r hL (by linarith) g hg]
  exact lpNorm_add_le (memLp_period_continuous L _ f hf)
    (by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr)

private theorem perLpNorm_smul (L r : ℝ) (hL : 0 < L) (hr : 0 < r) (c : ℂ)
    (f : ℝ → ℂ) (hf : Continuous f) :
    perLpNorm L r (c • f) = ‖c‖ * perLpNorm L r f := by
  rw [perLpNorm_eq_lpNorm L r hL hr (c • f) (by fun_prop),
    perLpNorm_eq_lpNorm L r hL hr f hf]
  exact lpNorm_const_smul c f _

private theorem perLpNorm_norm (L r : ℝ) (_hL : 0 < L) (_hr : 0 < r)
    (f : ℝ → ℂ) (_hf : Continuous f) :
    perLpNorm L r (fun x => (‖f x‖ : ℂ)) = perLpNorm L r f := by
  unfold perLpNorm
  simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

private theorem perLpNorm_bounded (L r C : ℝ) (hL : 0 < L) (hr : 0 < r) (hC : 0 ≤ C)
    (f : ℝ → ℂ) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C) :
    perLpNorm L r f ≤ C * (2 * Real.pi * L) ^ (1 / r) := by
  have hh := perLpNorm_mono L r hL hr f (fun _ => (C : ℂ)) hf continuous_const
    (fun x => by simpa only [Complex.norm_real, Real.norm_of_nonneg hC] using hb x)
  rw [perLpNorm_eq_lpNorm L r hL hr _ continuous_const,
    lpNorm_const' (by positivity) ENNReal.ofReal_ne_top] at hh
  simpa only [Complex.norm_real, Real.norm_of_nonneg hC, ENNReal.toReal_ofReal hr.le,
    measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 * Real.pi * L by positivity), one_div] using hh

private theorem perLpNorm_power (L p : ℝ) (hL : 0 < L) (hp : 0 < p)
    (f : ℝ → ℂ) :
    perLpNorm L 2 (fun x => ((‖f x‖ ^ p : ℝ) : ℂ)) = perLpNorm L (2 * p) f ^ p := by
  have hI : 0 ≤ ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖f x‖ ^ (2 * p) :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => by positivity)
  unfold perLpNorm
  simp only [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  simp_rw [← Real.rpow_mul (norm_nonneg _), mul_comm p (2 : ℝ)]
  rw [← Real.rpow_mul hI]
  congr 1
  field_simp

private theorem nonlinear_period_bound (p L R : ℝ) (hp : 1 < p) (hL : 0 < L) (hR : 0 ≤ R)
    (v y : ℝ → ℂ) (hv : Continuous v) (hy : Continuous y) (hb : ∀ x, ‖v x‖ ≤ R) :
    perLpNorm L 2 (fun x => nlsNonlin p (v x + y x) - nlsNonlin p (v x)) ≤
      p * max 1 (2 ^ (p - 2)) *
        (R ^ (p - 1) * perLpNorm L 2 y + perLpNorm L (2 * p) y ^ p) := by
  let c := p * max 1 (2 ^ (p - 2))
  let a := R ^ (p - 1)
  let H := fun x => (a : ℂ) * (‖y x‖ : ℂ) + ((‖y x‖ ^ p : ℝ) : ℂ)
  have hc : 0 ≤ c := mul_nonneg (by linarith) ((le_max_left _ _).trans' zero_le_one)
  have ha : 0 ≤ a := Real.rpow_nonneg hR _
  have hnorm : Continuous (fun x => (‖y x‖ : ℂ)) := by fun_prop
  have hpow : Continuous (fun x => ((‖y x‖ ^ p : ℝ) : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    exact hy.norm.rpow_const (fun _ => Or.inr (by linarith))
  have hH : Continuous H := (continuous_const.mul hnorm).add hpow
  have hF := (contDiff_nlsNonlin_of_one_lt p hp).continuous
  have hmono := perLpNorm_mono L 2 hL (by norm_num)
    (fun x => nlsNonlin p (v x + y x) - nlsNonlin p (v x))
    ((c : ℂ) • H) ((hF.comp (hv.add hy)).sub (hF.comp hv))
    (continuous_const.smul hH) (fun x => by
      have hh := norm_nonlin_perturbation_le p R hp hR (v x) (y x) (hb x)
      have he : H x = ((a * ‖y x‖ + ‖y x‖ ^ p : ℝ) : ℂ) := by
        dsimp only [H]
        push_cast
        rfl
      rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, he,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hh)
  rw [perLpNorm_smul L 2 hL (by norm_num) (c : ℂ) H hH, Complex.norm_real,
    Real.norm_of_nonneg hc] at hmono
  have hsum := perLpNorm_add L 2 hL (by norm_num)
    ((a : ℂ) • fun x => (‖y x‖ : ℂ)) (fun x => ((‖y x‖ ^ p : ℝ) : ℂ))
    (continuous_const.smul hnorm) hpow
  rw [perLpNorm_smul L 2 hL (by norm_num) (a : ℂ) (fun x => (‖y x‖ : ℂ)) hnorm,
    Complex.norm_real, Real.norm_of_nonneg ha,
    perLpNorm_norm L 2 hL (by norm_num) y hy, perLpNorm_power L p hL (by linarith) y] at hsum
  exact hmono.trans (mul_le_mul_of_nonneg_left hsum hc)

private theorem perLpNorm_sub (L r : ℝ) (hL : 0 < L) (hr : 1 ≤ r)
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    perLpNorm L r (f - g) ≤ perLpNorm L r f + perLpNorm L r g := by
  have hh := perLpNorm_add L r hL hr f (-g) hf hg.neg
  have hn : perLpNorm L r (-g) = perLpNorm L r g := by
    unfold perLpNorm
    simp only [Pi.neg_apply, norm_neg]
  simpa only [← sub_eq_add_neg, hn] using hh

private theorem proj_sub (L N : ℝ) (f g : C(ℝ, ℂ)) :
    Periodic.proj L N (f - g) = Periodic.proj L N f - Periodic.proj L N g := by
  have hc (k : ℤ) : Periodic.coeff L k ((f - g : C(ℝ, ℂ)) : ℝ → ℂ) =
      Periodic.coeff L k f - Periodic.coeff L k g := by
    change Periodic.coeff L k ((f : ℝ → ℂ) + -(g : ℝ → ℂ)) = _
    rw [Periodic.coeff_add L k _ _ f.continuous g.continuous.neg]
    have hn := Periodic.coeff_const_smul L k (-1) (g : ℝ → ℂ)
    simp only [neg_one_smul, neg_one_mul] at hn
    rw [hn]
    rfl
  ext x
  simp only [Periodic.proj, Periodic.synthB, BoundedContinuousFunction.coe_toContinuousMap,
    sum_apply, smul_apply, smul_eq_mul, ContinuousMap.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [hc]
  ring

private theorem period_power_le (P θ : ℝ) (hP : 0 < P) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    P ^ θ ≤ 1 + P := by
  by_cases hP1 : P ≤ 1
  · exact (Real.rpow_le_one hP.le hP1 hθ).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hP1) hθ1).trans
      (by simpa only [Real.rpow_one] using (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)))

private theorem nonlinear_constant_collect (p P R a d b e : ℝ) (hp : 1 < p) (hP : 0 < P)
    (hR : 0 ≤ R) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hb : b ≤ (1 + P) * (a + d * R ^ p))
    (he : e ≤ 2 ^ (p - 1) * (a ^ p + (1 + P) * d ^ p * R ^ (p ^ 2))) :
    p * max 1 (2 ^ (p - 2)) * (R ^ (p - 1) * b + e) ≤
      2 ^ (p - 1) * p * max 1 (2 ^ (p - 2)) * (1 + P) *
        (1 + R) ^ (p ^ 2) * (a + a ^ p + d + d ^ p) := by
  let K := (2 : ℝ) ^ (p - 1)
  let H := (1 + R) ^ (p ^ 2)
  have hK : 1 ≤ K := Real.one_le_rpow (by norm_num) (by linarith)
  have hH : 1 ≤ H := Real.one_le_rpow (by linarith) (sq_nonneg p)
  have hA : 1 ≤ 1 + P := by linarith
  have hR1 : R ^ (p - 1) ≤ H :=
    (Real.rpow_le_rpow hR (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [sq_nonneg (p - 1)]))
  have hRp : R ^ (p ^ 2) ≤ H := Real.rpow_le_rpow hR (by linarith) (sq_nonneg p)
  have hRprod : R ^ (p - 1) * R ^ p ≤ H := by
    calc
      _ ≤ (1 + R) ^ (p - 1) * (1 + R) ^ p := by gcongr <;> linarith
      _ = (1 + R) ^ (p - 1 + p) := (Real.rpow_add (by linarith) _ _).symm
      _ ≤ H := Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by nlinarith [sq_nonneg (p - 1)])
  have hKH : H ≤ K * H := le_mul_of_one_le_left (by dsimp [H]; positivity) hK
  have h1 : R ^ (p - 1) * (1 + P) * a ≤ K * (1 + P) * H * a := by
    calc
      _ ≤ (K * H) * (1 + P) * a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hR1.trans hKH) (by linarith)) ha
      _ = _ := by ring
  have h2 : R ^ (p - 1) * (1 + P) * (d * R ^ p) ≤ K * (1 + P) * H * d := by
    calc
      _ = (R ^ (p - 1) * R ^ p) * (1 + P) * d := by ring
      _ ≤ (K * H) * (1 + P) * d :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hRprod.trans hKH) (by linarith)) hd
      _ = _ := by ring
  have h3 : K * a ^ p ≤ K * (1 + P) * H * a ^ p := by
    have hh : 1 ≤ (1 + P) * H := by nlinarith
    calc
      _ = (K * a ^ p) * 1 := by ring
      _ ≤ (K * a ^ p) * ((1 + P) * H) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  have h4 : K * ((1 + P) * d ^ p * R ^ (p ^ 2)) ≤
      K * (1 + P) * H * d ^ p := by
    calc
      _ = K * (1 + P) * d ^ p * R ^ (p ^ 2) := by ring
      _ ≤ K * (1 + P) * d ^ p * H := by gcongr
      _ = _ := by ring
  have hc : 0 ≤ p * max 1 (2 ^ (p - 2)) := by positivity
  calc
    _ ≤ p * max 1 (2 ^ (p - 2)) *
        (R ^ (p - 1) * ((1 + P) * (a + d * R ^ p)) +
          K * (a ^ p + (1 + P) * d ^ p * R ^ (p ^ 2))) := by gcongr
    _ ≤ p * max 1 (2 ^ (p - 2)) *
        (K * (1 + P) * H * (a + a ^ p + d + d ^ p)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      nlinarith only [h1, h2, h3, h4]
    _ = _ := by ring

/-- Lemma S9.4 (the high-mode nonlinear error). -/
theorem nonlin_highMode_le (p L N T : ℝ) (hp : 1 < p) (hL : 0 < L) (hN : 0 < N) (hT : 0 < T)
    (q : NoiseSpace × C(ℝ, ℂ)) (hq : q.2 ∈ perSet L) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    perLpNorm L 2 (fun x ↦ nlsNonlin p (Periodic.proj L N (timeSlice t (contSol p L q)) x) -
        nlsNonlin p (contSol p L q (t, x))) ≤
      2 ^ (p - 1) * p * max 1 (2 ^ (p - 2)) * (1 + 2 * Real.pi * L) *
        (1 + (⨆ z ∈ Set.Icc 0 T ×ˢ (Set.univ : Set ℝ), ‖contSol p L q z‖ₑ).toReal) ^ (p ^ 2) *
        (perLpNorm L (2 * p) (fun x ↦ Periodic.proj L N (linPart L t q) x - linPart L t q x) +
          perLpNorm L (2 * p) (fun x ↦ Periodic.proj L N (linPart L t q) x - linPart L t q x) ^ p +
          galDelta L N + galDelta L N ^ p) := by
  let ψ := contSol p L q
  let R := (⨆ z ∈ Icc 0 T ×ˢ (univ : Set ℝ), ‖ψ z‖ₑ).toReal
  let P := 2 * Real.pi * L
  let d := galDelta L N
  let f := timeSlice t ψ
  let l := linPart L t q
  let I := l - f
  let Y := Periodic.proj L N f - f
  let Yl := Periodic.proj L N l - l
  let YI := Periodic.proj L N I - I
  let a := perLpNorm L (2 * p) Yl
  let c := d * R ^ p
  have hP : 0 < P := by dsimp [P]; positivity
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := by
    apply tsum_nonneg
    intro j
    split_ifs <;> positivity
  have hc : 0 ≤ c := mul_nonneg hd (Real.rpow_nonneg hR p)
  have ha : 0 ≤ a := perLpNorm_nonneg L (2 * p) hL (by linarith) Yl Yl.continuous
  have hψ : IsBUCOn T (fun s y => ψ (s, y)) :=
    periodic_field_bucOn P T hP _ ψ.continuous
      (fun s => (contSol_spec p L hp hL q hq).1.2 s)
  have hb (x : ℝ) : ‖f x‖ ≤ R := field_sup_bound ψ T hψ t x ht
  have hY : Y = Yl - YI := by
    dsimp only [Y, Yl, YI, I]
    rw [proj_sub]
    abel
  have hYIb (x : ℝ) : ‖YI x‖ ≤ c := by
    have hh := duhamelPart_tail_le p L N T hp hL hN hT q hq t ht x
    change ‖I x - Periodic.proj L N I x‖ ≤ c at hh
    simpa only [YI, ContinuousMap.sub_apply, norm_sub_rev] using hh
  have hθ : 0 ≤ 1 / (2 : ℝ) - 1 / (2 * p) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hθ1 : 1 / (2 : ℝ) - 1 / (2 * p) ≤ 1 := by
    have hpos : 0 ≤ 1 / (2 * p) := by positivity
    linarith
  have hPθ := period_power_le P _ hP hθ hθ1
  have hPhalf := period_power_le P (1 / 2) hP (by norm_num) (by norm_num)
  have htwo : perLpNorm L 2 Y ≤ (1 + P) * (a + d * R ^ p) := by
    have hh := perLpNorm_sub L 2 hL (by norm_num) Yl YI Yl.continuous YI.continuous
    change perLpNorm L _ ((Yl - YI : C(ℝ, ℂ)) : ℝ → ℂ) ≤ _ at hh
    rw [← hY] at hh
    have hl := perLpNorm_two_le L p hL hp Yl Yl.continuous
    have hi := perLpNorm_bounded L 2 c hL (by norm_num) hc YI YI.continuous hYIb
    calc
      _ ≤ perLpNorm L 2 Yl + perLpNorm L 2 YI := hh
      _ ≤ a * P ^ (1 / 2 - 1 / (2 * p)) + c * P ^ (1 / 2 : ℝ) := add_le_add hl hi
      _ ≤ a * (1 + P) + c * (1 + P) :=
        add_le_add (mul_le_mul_of_nonneg_left hPθ ha)
          (mul_le_mul_of_nonneg_left hPhalf hc)
      _ = _ := by ring
  have hppow : (c * P ^ (1 / (2 * p))) ^ p =
      d ^ p * R ^ (p ^ 2) * P ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow hc (Real.rpow_nonneg hP.le _)]
    dsimp only [c]
    rw [Real.mul_rpow hd (Real.rpow_nonneg hR _), ← Real.rpow_mul hR,
      ← Real.rpow_mul hP.le]
    rw [show p * p = p ^ 2 by ring,
      show 1 / (2 * p) * p = 1 / (2 : ℝ) by field_simp]
  have hhigh : perLpNorm L (2 * p) Y ^ p ≤
      2 ^ (p - 1) * (a ^ p + (1 + P) * d ^ p * R ^ (p ^ 2)) := by
    have hh := perLpNorm_sub L (2 * p) hL (by linarith) Yl YI Yl.continuous YI.continuous
    change perLpNorm L _ ((Yl - YI : C(ℝ, ℂ)) : ℝ → ℂ) ≤ _ at hh
    rw [← hY] at hh
    have hi := perLpNorm_bounded L (2 * p) c hL (by linarith) hc YI YI.continuous hYIb
    have hbound : perLpNorm L (2 * p) Y ≤ a + c * P ^ (1 / (2 * p)) := hh.trans
      (add_le_add le_rfl hi)
    have hK : 1 ≤ (2 : ℝ) ^ (p - 1) := Real.one_le_rpow (by norm_num) (by linarith)
    calc
      _ ≤ (a + c * P ^ (1 / (2 * p))) ^ p := Real.rpow_le_rpow
        (perLpNorm_nonneg L (2 * p) hL (by linarith) Y Y.continuous) hbound (by linarith)
      _ ≤ 2 ^ (p - 1) * (a ^ p + (c * P ^ (1 / (2 * p))) ^ p) := by
        simpa only [max_eq_right hK] using rpow_add_bound a
          (c * P ^ (1 / (2 * p))) p ha (by positivity) (by linarith)
      _ ≤ _ := by
        rw [hppow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add le_rfl
        calc
          _ ≤ d ^ p * R ^ (p ^ 2) * (1 + P) :=
            mul_le_mul_of_nonneg_left hPhalf (by positivity)
          _ = _ := by ring
  have hn := nonlinear_period_bound p L R hp hL hR f Y f.continuous Y.continuous hb
  have he (x : ℝ) : f x + Y x = Periodic.proj L N f x := by
    change f x + (Periodic.proj L N f x - f x) = _
    ring
  simp_rw [he] at hn
  exact hn.trans (nonlinear_constant_collect p P R a d _ _ hp hP hR ha hd htwo hhigh)

private theorem lintegral_root_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : X → ℝ≥0∞) (hF : Measurable F) (r : ℝ) (hr : 1 < r) :
    (∫⁻ x, F x ^ (1 / r) ∂μ) ≤ (∫⁻ x, F x ∂μ) ^ (1 / r) *
      μ univ ^ (1 - 1 / r) := by
  have hpq := Real.HolderConjugate.conjExponent hr
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hF.pow_const (1 / r)).aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have he : 1 / Real.conjExponent r = 1 - 1 / r := by
    simpa only [one_div] using hpq.one_sub_inv.symm
  simpa only [Pi.mul_apply, mul_one, ← ENNReal.rpow_mul,
    one_div_mul_cancel (by linarith : r ≠ 0), ENNReal.rpow_one, ENNReal.one_rpow,
    lintegral_const, mul_one, one_mul, he] using hh

private def linearTail (L N : ℝ) (q : NoiseSpace × C(ℝ, ℂ)) (s x : ℝ) : ℂ :=
  Periodic.proj L N (linPart L s q) x - linPart L s q x

private theorem measurable_linearTail (L N : ℝ) (hL : 0 < L) :
    Measurable (fun z : ((NoiseSpace × C(ℝ, ℂ)) × ℝ) × ℝ =>
      linearTail L N z.1.1 z.1.2 z.2) := by
  have hl : Measurable (fun z : (NoiseSpace × C(ℝ, ℂ)) × ℝ => linPart L z.2 z.1) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact (linPart_spec L hL).2.1.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have he : Measurable (fun z : C(ℝ, ℂ) × ℝ => z.1 z.2) := continuous_eval.measurable
  exact (he.comp ((((Periodic.continuous_proj L N).measurable.comp hl).comp measurable_fst).prodMk
    measurable_snd)).sub (he.comp ((hl.comp measurable_fst).prodMk measurable_snd))

private def tailSpaceMoment (p L N : ℝ) (q : NoiseSpace × C(ℝ, ℂ)) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioc (0 : ℝ) (2 * Real.pi * L), ‖linearTail L N q s x‖ₑ ^ (2 * p)

private def tailTimeMoment (p L N T : ℝ) (q : NoiseSpace × C(ℝ, ℂ)) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (0 : ℝ) T, tailSpaceMoment p L N q s

private theorem measurable_tailSpaceMoment (p L N : ℝ) (hL : 0 < L) :
    Measurable (fun z : (NoiseSpace × C(ℝ, ℂ)) × ℝ => tailSpaceMoment p L N z.1 z.2) :=
  ((measurable_linearTail L N hL).enorm.pow_const (2 * p)).lintegral_prod_right'

private theorem measurable_tailTimeMoment (p L N T : ℝ) (hL : 0 < L) :
    Measurable (tailTimeMoment p L N T) :=
  (measurable_tailSpaceMoment p L N hL).lintegral_prod_right'

private theorem lintegral_tailTimeMoment (p L N T : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hN : 0 < N) (_hT : 0 ≤ T) :
    (∫⁻ q, tailTimeMoment p L N T q ∂(noiseP.prod (gff L))) ≤
      ENNReal.ofReal T * ENNReal.ofReal (2 * Real.pi * L) *
        ENNReal.ofReal (2 ^ p * gaussAbsMoment (2 * p) * galSigma2 L N ^ p) := by
  let : IsProbabilityMeasure noiseP := isProbabilityMeasure_noiseP
  let : IsProbabilityMeasure (gff L) := isProbabilityMeasure_gff L hL
  let μ := noiseP.prod (gff L)
  let ν := volume.restrict (Ioc (0 : ℝ) T)
  let η := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi * L))
  have hs := lintegral_lintegral_swap (f := fun q s => tailSpaceMoment p L N q s)
    ((measurable_tailSpaceMoment p L N hL).aemeasurable (μ := μ.prod ν))
  change (∫⁻ q, tailTimeMoment p L N T q ∂μ) =
    ∫⁻ s, ∫⁻ q, tailSpaceMoment p L N q s ∂μ ∂ν at hs
  rw [hs]
  calc
    _ ≤ ∫⁻ s, ∫⁻ x, ENNReal.ofReal
        (2 ^ p * gaussAbsMoment (2 * p) * galSigma2 L N ^ p) ∂η ∂ν := by
      apply lintegral_mono_ae
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun s hs => ?_
      have hm : Measurable (fun z : (NoiseSpace × C(ℝ, ℂ)) × ℝ =>
          ‖linearTail L N z.1 s z.2‖ₑ ^ (2 * p)) :=
        ((measurable_linearTail L N hL).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).enorm.pow_const _
      rw [show (∫⁻ q, tailSpaceMoment p L N q s ∂μ) =
        ∫⁻ x, ∫⁻ q, ‖linearTail L N q s x‖ₑ ^ (2 * p) ∂μ ∂η from
          lintegral_lintegral_swap (f := fun q x => ‖linearTail L N q s x‖ₑ ^ (2 * p))
            hm.aemeasurable]
      apply lintegral_mono
      intro x
      exact lintegral_proj_sub_linPart_le p L N s x hp hL hN hs.1.le
    _ = _ := by
      simp only [lintegral_const, ν, η, Measure.restrict_apply_univ, Real.volume_Ioc,
        sub_zero, mul_assoc, mul_comm]

private theorem tail_moment_bound_tendsto (p L T : ℝ) (hp : 1 < p) (hL : 0 < L) :
    Tendsto (fun j : ℕ => ENNReal.ofReal T * ENNReal.ofReal (2 * Real.pi * L) *
      ENNReal.ofReal (2 ^ p * gaussAbsMoment (2 * p) * galSigma2 L (2 ^ j) ^ p)) atTop (𝓝 0) := by
  have hs : Tendsto (fun j : ℕ => galSigma2 L (2 ^ j)) atTop (𝓝 0) := by
    simpa only [galSigma2, mul_zero] using
      (tendsto_galDelta L hL).const_mul ((2 * Real.pi * L)⁻¹)
  have hpw := hs.rpow_const_nhds_zero (by linarith : 0 < p)
  have hc : Tendsto (fun j : ℕ => 2 ^ p * gaussAbsMoment (2 * p) *
      galSigma2 L (2 ^ j) ^ p) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpw
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc
  have hm := (ENNReal.continuous_const_mul
    (show ENNReal.ofReal T * ENNReal.ofReal (2 * Real.pi * L) ≠ ∞ by finiteness)).tendsto
      (ENNReal.ofReal 0)
  simpa only [Function.comp_def, ENNReal.ofReal_zero, mul_zero] using hm.comp he

private theorem tendstoInMeasure_tailTimeMoment (p L T : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hT : 0 ≤ T) :
    TendstoInMeasure (noiseP.prod (gff L))
      (fun j : ℕ => fun q => (tailTimeMoment p L (2 ^ j) T q).toReal) atTop (fun _ => 0) := by
  let μ := noiseP.prod (gff L)
  have hbound (j : ℕ) :
      eLpNorm ((fun q => (tailTimeMoment p L (2 ^ j) T q).toReal) - (fun _ => 0)) 1 μ ≤
        ENNReal.ofReal T * ENNReal.ofReal (2 * Real.pi * L) *
          ENNReal.ofReal (2 ^ p * gaussAbsMoment (2 * p) * galSigma2 L (2 ^ j) ^ p) := by
    have hm := (measurable_tailTimeMoment p L (2 ^ j) T hL).ennreal_toReal
    rw [show ((fun q => (tailTimeMoment p L (2 ^ j) T q).toReal) - (fun _ => 0)) =
      (fun q => (tailTimeMoment p L (2 ^ j) T q).toReal) by
        funext q; simp only [Pi.sub_apply, sub_zero],
      eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
    calc
      _ ≤ ∫⁻ q, tailTimeMoment p L (2 ^ j) T q ∂μ := by
        apply lintegral_mono
        intro q
        dsimp only
        rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      _ ≤ _ := lintegral_tailTimeMoment p L (2 ^ j) T hp hL (by positivity) hT
  exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_const_nhds.squeeze (tail_moment_bound_tendsto p L T hp hL)
      (fun _ => bot_le) hbound)

private theorem ae_tailTimeMoment_finite (p L T : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hT : 0 ≤ T) : ∀ᵐ q ∂(noiseP.prod (gff L)), ∀ j : ℕ, tailTimeMoment p L (2 ^ j) T q ≠ ∞ := by
  apply ae_all_iff.mpr
  intro j
  apply (ae_lt_top (measurable_tailTimeMoment p L (2 ^ j) T hL) _).mono
  · intro q hq
    exact hq.ne
  · apply ne_top_of_le_ne_top _
      (lintegral_tailTimeMoment p L (2 ^ j) T hp hL (by positivity) hT)
    finiteness

private def tailNorm (p L N : ℝ) (q : NoiseSpace × C(ℝ, ℂ)) (s : ℝ) : ℝ :=
  perLpNorm L (2 * p) (linearTail L N q s)

private theorem tailNorm_nonneg (p L N : ℝ) (hp : 1 < p) (hL : 0 < L)
    (q : NoiseSpace × C(ℝ, ℂ)) (s : ℝ) : 0 ≤ tailNorm p L N q s :=
  perLpNorm_nonneg L (2 * p) hL (by linarith) _
    ((Periodic.proj L N (linPart L s q)).continuous.sub (linPart L s q).continuous)

private theorem ofReal_tailNorm (p L N : ℝ) (hp : 1 < p) (hL : 0 < L)
    (q : NoiseSpace × C(ℝ, ℂ)) (s : ℝ) :
    ENNReal.ofReal (tailNorm p L N q s) = tailSpaceMoment p L N q s ^ (1 / (2 * p)) := by
  have hc : Continuous (linearTail L N q s) :=
    (Periodic.proj L N (linPart L s q)).continuous.sub (linPart L s q).continuous
  rw [tailNorm, perLpNorm_eq_lpNorm L (2 * p) hL (by linarith) _ hc,
    ofReal_lpNorm (memLp_period_continuous L _ _ hc),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hc.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 * p by linarith), tailSpaceMoment]

private theorem measurable_tailNorm (p L N : ℝ) (hp : 1 < p) (hL : 0 < L) :
    Measurable (fun z : (NoiseSpace × C(ℝ, ℂ)) × ℝ => tailNorm p L N z.1 z.2) := by
  have hm := ((measurable_tailSpaceMoment p L N hL).pow_const (1 / (2 * p))).ennreal_toReal
  convert hm using 1
  funext z
  rw [← ofReal_tailNorm p L N hp hL z.1 z.2,
    ENNReal.toReal_ofReal (tailNorm_nonneg p L N hp hL z.1 z.2)]

private theorem integral_root_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (F : X → ℝ≥0∞) (A : X → ℝ) (hF : Measurable F)
    (hA : Measurable A) (hA0 : ∀ x, 0 ≤ A x) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (he : ∀ x, ENNReal.ofReal (A x) = F x ^ θ) (hfin : (∫⁻ x, F x ∂μ) ≠ ∞) :
    Integrable A μ ∧ (∫ x, A x ∂μ) ≤ (∫⁻ x, F x ∂μ).toReal ^ θ * μ.real univ ^ (1 - θ) := by
  have hh := lintegral_root_le μ F hF (1 / θ) ((one_lt_div hθ).mpr (by simpa using hθ1))
  simp only [one_div_one_div] at hh
  have hb : (∫⁻ x, ENNReal.ofReal (A x) ∂μ) ≤
      (∫⁻ x, F x ∂μ) ^ θ * μ univ ^ (1 - θ) := by simpa only [he] using hh
  have htop : (∫⁻ x, F x ∂μ) ^ θ * μ univ ^ (1 - θ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ.le hfin)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (measure_ne_top μ univ))
  refine ⟨⟨hA.aestronglyMeasurable, ?_⟩, ?_⟩
  · change (∫⁻ x, ‖A x‖ₑ ∂μ) < ∞
    simpa only [Real.enorm_eq_ofReal (hA0 _)] using hb.trans_lt htop.lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hA0) hA.aestronglyMeasurable]
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, measureReal_def] using
      ENNReal.toReal_mono htop hb

private theorem ofReal_tailNorm_power (p L N r : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hr : 0 ≤ r) (q : NoiseSpace × C(ℝ, ℂ)) (s : ℝ) :
    ENNReal.ofReal (tailNorm p L N q s ^ r) = tailSpaceMoment p L N q s ^ (r / (2 * p)) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (tailNorm_nonneg p L N hp hL q s) hr,
    ofReal_tailNorm p L N hp hL q s, ← ENNReal.rpow_mul]
  congr 1
  ring

private theorem measurable_section {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (f : X × Y → Z) (hf : Measurable f) (x : X) :
    Measurable (fun y => f (x, y)) := hf.comp (measurable_const.prodMk measurable_id)

private theorem integral_tailNorm_power_le (p L N T r : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hT : 0 ≤ T) (hr : 0 < r) (hrp : r < 2 * p)
    (q : NoiseSpace × C(ℝ, ℂ)) (hfin : tailTimeMoment p L N T q ≠ ∞) :
    IntervalIntegrable (fun s => tailNorm p L N q s ^ r) volume 0 T ∧
      (∫ s in (0 : ℝ)..T, tailNorm p L N q s ^ r) ≤
        (tailTimeMoment p L N T q).toReal ^ (r / (2 * p)) * T ^ (1 - r / (2 * p)) := by
  let ν := volume.restrict (Ioc (0 : ℝ) T)
  have hm : Measurable (fun s => tailSpaceMoment p L N q s) :=
    measurable_section _ (measurable_tailSpaceMoment p L N hL) q
  have ha : Measurable (fun s => tailNorm p L N q s ^ r) :=
    (measurable_section _ (measurable_tailNorm p L N hp hL) q).pow_const r
  have hh := integral_root_bound ν (tailSpaceMoment p L N q)
    (fun s => tailNorm p L N q s ^ r) hm ha
    (fun s => Real.rpow_nonneg (tailNorm_nonneg p L N hp hL q s) r)
    (r / (2 * p)) (by positivity) ((div_lt_one (by linarith)).mpr hrp)
    (ofReal_tailNorm_power p L N r hp hL hr.le q) hfin
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hh.1, ?_⟩
  rw [intervalIntegral.integral_of_le hT]
  simpa only [ν, tailTimeMoment, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hT] using hh.2

private theorem measurable_toGalE (L N : ℝ) :
    Measurable (fun φ : C(ℝ, ℂ) => toGalE L N (Periodic.coeffVec L φ)) :=
  (galEquiv L N).symm.continuous.measurable.comp
    (Measurable.of_eval fun k => (Periodic.continuous_coeff L k.1).measurable)

private theorem measurable_langevin_random {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (a : X → E) (B : X → C(ℝ, E))
    (ha : Measurable a) (hB : Measurable B) (t : ℝ) :
    Measurable (fun x => langevinSol U (a x) (Real.sqrt 2 • B x) t) := by
  exact (ContinuousMap.measurable_eval t).comp
    ((continuous_langevinSol U cU CU A m KU hU).measurable.comp
      (ha.prodMk (hB.const_smul (Real.sqrt 2))))

private theorem measurable_galLanSol (p L N t : ℝ) (hp : 1 < p) (hL : 0 < L) (hN : 0 < N) :
    Measurable (fun q => galLanSol p L N q t) := by
  exact measurable_langevin_random (galPotE p L N) (1 / 2) 0 (galA p L N) p 0
    (isLangevinPotential_galPotE p L N hp hL hN)
    (fun q : NoiseSpace × C(ℝ, ℂ) => toGalE L N (Periodic.coeffVec L q.2))
    (fun q => galBrown L N stdNoise q.1)
    ((measurable_toGalE L N).comp measurable_snd)
    (((isIsonormalPair_stdNoise.isStdBrownian_galBrown L N hL).1.measurable).comp measurable_fst) t

private theorem coeff_galSlice (p L N t : ℝ) (hL : 0 < L)
    (q : NoiseSpace × C(ℝ, ℂ)) (k : ℤ) (hk : k ∈ Periodic.modes L N) :
    Periodic.coeff L k (galSlice p L N t q) = galLanSol p L N q t ⟨k, hk⟩ := by
  change Periodic.coeff L k (Periodic.ofGalB L N (galEquiv L N (galLanSol p L N q t))) = _
  rw [Periodic.ofGalB, Periodic.coeff_synthB L hL]
  simp only [hk, ↓reduceIte, Periodic.galExt, ↓reduceDIte]
  rfl

private theorem measurable_coeff_galSlice (p L N t : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hN : 0 < N) (k : ℤ) :
    Measurable (fun q => Periodic.coeff L k (galSlice p L N t q)) := by
  classical
  by_cases hk : k ∈ Periodic.modes L N
  · have he : (fun q => Periodic.coeff L k (galSlice p L N t q)) =
        (fun q => galLanSol p L N q t ⟨k, hk⟩) := funext fun q => coeff_galSlice p L N t hL q k hk
    rw [he]
    exact (EuclideanSpace.proj ⟨k, hk⟩).continuous.measurable.comp
      (measurable_galLanSol p L N t hp hL hN)
  · have he : (fun q => Periodic.coeff L k (galSlice p L N t q)) = fun _ => 0 := by
      funext q
      change Periodic.coeff L k (Periodic.ofGalB L N (galEquiv L N (galLanSol p L N q t))) = 0
      rw [Periodic.ofGalB, Periodic.coeff_synthB L hL]
      simp only [hk, ↓reduceIte]
    rw [he]
    exact measurable_const

private def comparisonFactor (p L T : ℝ) (q : NoiseSpace × C(ℝ, ℂ)) : ℝ :=
  2 ^ (p - 1) * p * max 1 (2 ^ (p - 2)) * (1 + 2 * Real.pi * L) *
    (1 + (⨆ z ∈ Icc 0 T ×ˢ (univ : Set ℝ), ‖contSol p L q z‖ₑ).toReal) ^ (p ^ 2)

private theorem integrated_comparison_bound (p L N t : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hN : 0 < N) (ht : 0 ≤ t) (q : NoiseSpace × C(ℝ, ℂ)) (hq : q.2 ∈ perSet L)
    (k : ℤ) (hk : k ∈ Periodic.modes L N) (hfin : tailTimeMoment p L N t q ≠ ∞)
    (hcomp : ‖galLanSol p L N q t ⟨k, hk⟩ -
      Periodic.coeff L k (timeSlice t (contSol p L q))‖ ≤
      ∫ s in (0 : ℝ)..t, perLpNorm L 2 (fun x =>
        nlsNonlin p (Periodic.proj L N (timeSlice s (contSol p L q)) x) -
          nlsNonlin p (contSol p L q (s, x)))) :
    ‖Periodic.coeff L k (galSlice p L N t q) -
      Periodic.coeff L k (timeSlice t (contSol p L q))‖ ≤
      comparisonFactor p L (t + 1) q *
        ((tailTimeMoment p L N t q).toReal ^ (1 / (2 * p)) * t ^ (1 - 1 / (2 * p)) +
          (tailTimeMoment p L N t q).toReal ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) +
            t * (galDelta L N + galDelta L N ^ p)) := by
  let ψ := contSol p L q
  let a := tailNorm p L N q
  let ap := fun s => a s ^ p
  let d := galDelta L N
  let dc : ℝ → ℝ := fun _ => d
  let dp : ℝ → ℝ := fun _ => d ^ p
  let F := a + ap + dc + dp
  let C := comparisonFactor p L (t + 1) q
  have hC : 0 ≤ C := by dsimp only [C, comparisonFactor]; positivity
  have h1 := integral_tailNorm_power_le p L N t 1 hp hL ht (by norm_num) (by linarith) q hfin
  have hpw := integral_tailNorm_power_le p L N t p hp hL ht (by linarith) (by linarith) q hfin
  have ha : IntervalIntegrable a volume 0 t := by simpa only [Real.rpow_one] using h1.1
  have hap : IntervalIntegrable ap volume 0 t := hpw.1
  have hdc : IntervalIntegrable dc volume 0 t := intervalIntegrable_const
  have hdp : IntervalIntegrable dp volume 0 t := intervalIntegrable_const
  have hF : IntervalIntegrable F volume 0 t := ((ha.add hap).add hdc).add hdp
  have hE : Continuous (fun s => perLpNorm L 2 (fun x =>
      nlsNonlin p (Periodic.proj L N (timeSlice s ψ) x) - nlsNonlin p (ψ (s, x)))) := by
    unfold perLpNorm
    apply Continuous.rpow_const
    · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      apply Continuous.rpow_const
      · exact (((contDiff_nlsNonlin_of_one_lt p hp).continuous.comp
          (continuous_projected_field L N ψ)).sub
          ((contDiff_nlsNonlin_of_one_lt p hp).continuous.comp ψ.continuous)).norm
      · intro _
        exact Or.inr (by norm_num)
    · intro _
      exact Or.inr (by norm_num)
  have hbound (s : ℝ) (hs : s ∈ Icc 0 t) : perLpNorm L 2 (fun x =>
      nlsNonlin p (Periodic.proj L N (timeSlice s ψ) x) - nlsNonlin p (ψ (s, x))) ≤ C * F s :=
    nonlin_highMode_le p L N (t + 1) hp hL hN (by linarith) q hq s ⟨hs.1, by linarith [hs.2]⟩
  have hsplit : (∫ s in (0 : ℝ)..t, C * F s) =
      C * ((∫ s in (0 : ℝ)..t, a s) + (∫ s in (0 : ℝ)..t, ap s) + t * (d + d ^ p)) := by
    rw [intervalIntegral.integral_const_mul]
    simp only [F, Pi.add_apply]
    rw [intervalIntegral.integral_add ((ha.add hap).add hdc) hdp,
      intervalIntegral.integral_add (ha.add hap) hdc, intervalIntegral.integral_add ha hap]
    simp only [dc, dp, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [coeff_galSlice p L N t hL q k hk]
  apply hcomp.trans
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, C * F s := intervalIntegral.integral_mono_on ht
      (hE.intervalIntegrable 0 t) (hF.const_mul C) hbound
    _ = _ := hsplit
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add _ le_rfl
      have hroot1 := h1.2
      simp only [Real.rpow_one] at hroot1
      have hrootp := hpw.2
      rw [show p / (2 * p) = 1 / (2 : ℝ) by field_simp,
        show 1 - 1 / (2 : ℝ) = 1 / (2 : ℝ) by norm_num] at hrootp
      exact add_le_add hroot1 hrootp

private theorem comparison_bound_tendsto (p t C : ℝ) (hp : 1 < p)
    (J d : ℕ → ℝ) (hJ : Tendsto J atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun j => C * (J j ^ (1 / (2 * p)) * t ^ (1 - 1 / (2 * p)) +
      J j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) + t * (d j + d j ^ p))) atTop (𝓝 0) := by
  have h1 := (hJ.rpow_const_nhds_zero (show 0 < 1 / (2 * p) by positivity)).mul_const
    (t ^ (1 - 1 / (2 * p)))
  have h2 := (hJ.rpow_const_nhds_zero (by norm_num : 0 < (1 / (2 : ℝ)))).mul_const
    (t ^ (1 / 2 : ℝ))
  have h3 := (hd.add (hd.rpow_const_nhds_zero (by linarith : 0 < p))).const_mul t
  simpa only [zero_mul, mul_zero, zero_add] using ((h1.add h2).add h3).const_mul C

/-- Prop. S9.5: the Galerkin coefficients converge in probability along dyadic `N`. -/
theorem tendstoInMeasure_galSlice_coeff (p L t : ℝ) (hp : 1 < p) (hL : 0 < L) (ht : 0 ≤ t)
    (k : ℤ) :
    TendstoInMeasure (noiseP.prod (gff L))
      (fun (j : ℕ) (q : NoiseSpace × C(ℝ, ℂ)) ↦ Periodic.coeff L k (galSlice p L (2 ^ j) t q)) atTop
      (fun q ↦ Periodic.coeff L k (timeSlice t (contSol p L q))) := by
  let : IsProbabilityMeasure noiseP := isProbabilityMeasure_noiseP
  let : IsProbabilityMeasure (gff L) := isProbabilityMeasure_gff L hL
  have hmeas (j : ℕ) : AEStronglyMeasurable
      (fun q => Periodic.coeff L k (galSlice p L (2 ^ j) t q)) (noiseP.prod (gff L)) :=
    (measurable_coeff_galSlice p L (2 ^ j) t hp hL (by positivity) k).aestronglyMeasurable
  have hcomp (j : ℕ) := galLanSol_coeff_sub_le p L (2 ^ j) hp hL (by positivity)
  have hall := ae_all_iff.mpr hcomp
  have hQcomp := (Measure.quasiMeasurePreserving_fst (μ := noiseP) (ν := gff L)).ae hall
  have hQper := (Measure.quasiMeasurePreserving_snd (μ := noiseP) (ν := gff L)).ae
    (ae_periodic_gff L hL)
  apply (exists_seq_tendstoInMeasure_atTop_iff hmeas).mpr
  intro ns hns
  obtain ⟨ms, hms, hJae⟩ :=
    ((tendstoInMeasure_tailTimeMoment p L t hp hL ht).comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hJae, hQcomp, hQper, ae_tailTimeMoment_finite p L t hp hL ht]
    with q hJ hcompq hper hfinite
  have hδ : Tendsto (fun i : ℕ => galDelta L (2 ^ (ns (ms i)))) atTop (𝓝 0) :=
    (tendsto_galDelta L hL).comp (hns.comp hms).tendsto_atTop
  have hlim := comparison_bound_tendsto p t (comparisonFactor p L (t + 1) q) hp
    (fun i => (tailTimeMoment p L (2 ^ (ns (ms i))) t q).toReal)
    (fun i => galDelta L (2 ^ (ns (ms i)))) hJ hδ
  have hpow : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hk : ∀ᶠ i in atTop, k ∈ Periodic.modes L (2 ^ (ns (ms i))) := by
    have hh := ((hpow.comp (hns.comp hms).tendsto_atTop).eventually
      (eventually_gt_atTop (|(k : ℝ) / L|)))
    exact hh.mono fun i hi => (Periodic.mem_modes L _ hL k).mpr hi
  have hb : ∀ᶠ i in atTop,
      ‖Periodic.coeff L k (galSlice p L (2 ^ (ns (ms i))) t q) -
        Periodic.coeff L k (timeSlice t (contSol p L q))‖ ≤
      comparisonFactor p L (t + 1) q *
        ((tailTimeMoment p L (2 ^ (ns (ms i))) t q).toReal ^ (1 / (2 * p)) *
          t ^ (1 - 1 / (2 * p)) +
          (tailTimeMoment p L (2 ^ (ns (ms i))) t q).toReal ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) +
            t * (galDelta L (2 ^ (ns (ms i))) + galDelta L (2 ^ (ns (ms i))) ^ p)) := by
    filter_upwards [hk] with i hi
    exact integrated_comparison_bound p L (2 ^ (ns (ms i))) t hp hL (by positivity) ht
      q hper k hi (hfinite _) (hcompq _ q.2 hper t ht ⟨k, hi⟩)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  exact tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun _ => norm_nonneg _) hb

end InfiniteVolume.Stochastic
