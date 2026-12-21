module

public import InfiniteVolume.Stochastic.Noise
public import InfiniteVolume.Stochastic.HeatKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The heat kernels of the linear object

Definition S3.1 and Lemma S3.2 of `docs/notes/stochastic-heat-langevin.md`: the kernels `k^M_{t,x}`
are in `L²`; their inner products (Chapman–Kolmogorov and the Fourier series), the variance and
increment bounds, periodicity and translation invariance, and continuity of `(t, x) ↦ k_{t,x}` in
`L²`. Replaces the Itô isometry computation of the paper (tex L605–611).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- Def. S3.1: `k^M_{t,x}(r, y) = 1_{0<r<t} 1_{[-πM,πM)}(y) H^M_{t-r}(x, y)` (`= 0` for `t ≤ 0`). -/
def heatKerM (M t x : ℝ) : ℝ × ℝ → ℝ :=
  (Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)).indicator fun z ↦
    perHeat M (t - z.1) x z.2

private theorem heatKerM_periodic_x (M t x : ℝ) (hM : 0 < M) :
    heatKerM M t (x + 2 * Real.pi * M) = heatKerM M t x := by
  funext z
  by_cases hz : z ∈ Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)
  · simp only [heatKerM, Set.indicator_of_mem hz]
    exact (perHeat_spec M hM).2.2.2.2 (t - z.1) x z.2
  · simp [heatKerM, hz]

private theorem tsum_jp_inv_sq_le (M : ℝ) (hM : 0 < M) :
    M⁻¹ * ∑' k : ℤ, (jp ((k : ℝ) / M) ^ 2)⁻¹ ≤ M⁻¹ + Real.pi := by
  let f : ℝ → ℝ := fun x => (1 + (x / M) ^ 2)⁻¹
  have hanti : AntitoneOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    have hdiv : x / M ≤ y / M := (div_le_div_iff_of_pos_right hM).2 hxy
    have hsquare : (x / M) ^ 2 ≤ (y / M) ^ 2 :=
      (sq_le_sq₀ (div_nonneg hx hM.le) (div_nonneg hy hM.le)).2 hdiv
    have hden : 1 + (x / M) ^ 2 ≤ 1 + (y / M) ^ 2 := by linarith
    simpa [f] using (inv_le_inv₀ (by positivity : 0 < 1 + (y / M) ^ 2)
      (by positivity : 0 < 1 + (x / M) ^ 2)).2 hden
  have hfInt : Integrable f volume := by
    simpa [f, div_eq_mul_inv, mul_comm] using
      (integrable_inv_one_add_mul_sq (inv_ne_zero (ne_of_gt hM)))
  have hfOn : IntegrableOn f (Set.Ioi 0) volume := hfInt.integrableOn
  have hfNonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x := by
    intro x hx
    positivity
  have hNat : Summable (fun n : ℕ => f (n : ℝ)) :=
    hanti.summable_of_integrableOn_Ioi_zero hfOn hfNonneg
  have hNatNeg : Summable (fun n : ℕ => f ((-(n : ℤ) : ℤ) : ℝ)) := by
    apply hNat.congr
    intro n
    simp [f, neg_div, Int.cast_neg]
  have hInt : Summable (fun k : ℤ => f (k : ℝ)) := Summable.of_nat_of_neg hNat hNatNeg
  have hEven : Function.Even (fun k : ℤ => f (k : ℝ)) := by
    intro k
    simp [f, neg_div]
  have hcomp : (∫ x in Ioi 0, (1 + (M⁻¹ * x) ^ 2)⁻¹) =
      (M⁻¹)⁻¹ • ∫ x in Ioi (M⁻¹ * 0), (1 + x ^ 2)⁻¹ := by
    exact MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun x : ℝ => (1 + x ^ 2)⁻¹) 0 (inv_pos.mpr hM)
  have hIntegral : ∫ x in Ioi 0, f x = M * (Real.pi / 2) := by
    calc
      _ = ∫ x in Ioi 0, (1 + (M⁻¹ * x) ^ 2)⁻¹ := by
        congr 1
        funext x
        simp [f, div_eq_mul_inv, mul_comm]
      _ = (M⁻¹)⁻¹ • ∫ x in Ioi (M⁻¹ * 0), (1 + x ^ 2)⁻¹ := hcomp
      _ = M * (Real.pi / 2) := by
        rw [show M⁻¹ * (0 : ℝ) = 0 by ring]
        simp [smul_eq_mul, inv_inv, integral_Ioi_inv_one_add_sq]
  have hPosBound : ∑' n : ℕ, f ((n + 1 : ℕ) : ℝ) ≤ M * (Real.pi / 2) := by
    calc
      _ ≤ ∫ x in Ioi 0, f x := hanti.tsum_add_one_le_integral hfOn hfNonneg
      _ = M * (Real.pi / 2) := hIntegral
  have hPNatBound : ∑' n : ℕ+, f (n : ℝ) ≤ M * (Real.pi / 2) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (n : ℝ))]
    exact hPosBound
  have hsum : ∑' k : ℤ, f (k : ℝ) ≤ 1 + M * Real.pi := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hInt]
    have hzero : f (0 : ℤ) = 1 := by simp [f]
    rw [hzero]
    calc
      1 + 2 • (∑' n : ℕ+, f (n : ℝ)) ≤ 1 + 2 * (M * (Real.pi / 2)) := by
        have htwice := add_le_add hPNatBound hPNatBound
        simpa [two_nsmul, two_mul] using htwice
      _ = 1 + M * Real.pi := by ring
  have hjp (x : ℝ) : jp x ^ 2 = 1 + x ^ 2 := by
    unfold jp
    rw [Real.sq_sqrt]
    positivity
  have hsum' : ∑' k : ℤ, (jp ((k : ℝ) / M) ^ 2)⁻¹ ≤ 1 + M * Real.pi := by
    simpa [f, hjp, div_eq_mul_inv, mul_comm] using hsum
  calc
    M⁻¹ * ∑' k : ℤ, (jp ((k : ℝ) / M) ^ 2)⁻¹ ≤ M⁻¹ * (1 + M * Real.pi) :=
      mul_le_mul_of_nonneg_left hsum' (inv_nonneg.mpr hM.le)
    _ = M⁻¹ + Real.pi := by field_simp

private theorem summable_jp_inv_sq (M : ℝ) (hM : 0 < M) :
    Summable (fun k : ℤ => (jp ((k : ℝ) / M) ^ 2)⁻¹) := by
  let f : ℝ → ℝ := fun x => (1 + (x / M) ^ 2)⁻¹
  have hanti : AntitoneOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    have hdiv : x / M ≤ y / M := (div_le_div_iff_of_pos_right hM).2 hxy
    have hsquare : (x / M) ^ 2 ≤ (y / M) ^ 2 :=
      (sq_le_sq₀ (div_nonneg hx hM.le) (div_nonneg hy hM.le)).2 hdiv
    have hden : 1 + (x / M) ^ 2 ≤ 1 + (y / M) ^ 2 := by linarith
    simpa [f] using (inv_le_inv₀ (by positivity : 0 < 1 + (y / M) ^ 2)
      (by positivity : 0 < 1 + (x / M) ^ 2)).2 hden
  have hfInt : Integrable f volume := by
    simpa [f, div_eq_mul_inv, mul_comm] using
      (integrable_inv_one_add_mul_sq (inv_ne_zero (ne_of_gt hM)))
  have hfOn : IntegrableOn f (Set.Ioi 0) volume := hfInt.integrableOn
  have hfNonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x := by
    intro x hx
    positivity
  have hNat : Summable (fun n : ℕ => f (n : ℝ)) :=
    hanti.summable_of_integrableOn_Ioi_zero hfOn hfNonneg
  have hNatNeg : Summable (fun n : ℕ => f ((-(n : ℤ) : ℤ) : ℝ)) := by
    apply hNat.congr
    intro n
    simp [f, neg_div, Int.cast_neg]
  have hInt : Summable (fun k : ℤ => f (k : ℝ)) := Summable.of_nat_of_neg hNat hNatNeg
  convert hInt using 1
  ext k
  simp only [f, jp, Real.sq_sqrt (by positivity : 0 ≤ 1 + ((k : ℝ) / M) ^ 2)]

private theorem heatKer_chapman (M t s x y r : ℝ) (hM : 0 < M)
    (hr : r < min t s) :
    (∫ z in -(Real.pi * M)..Real.pi * M,
      perHeat M (t - r) x z * perHeat M (s - r) y z) =
      perHeat M (t + s - 2 * r) x y := by
  have ht : 0 < t - r := sub_pos.mpr (lt_of_lt_of_le hr (min_le_left _ _))
  have hs : 0 < s - r := sub_pos.mpr (lt_of_lt_of_le hr (min_le_right _ _))
  have h := (perHeat_mass_chapman M (t - r) (s - r) x y hM ht hs).2
  convert h using 1
  · congr 1
    funext z
    rw [(perHeat_spec M hM).2.2.1 (s - r) y z]
  · congr 1; ring

private theorem integral_exp_heat (a m l : ℝ) (hl : 0 < l) :
    (∫ r in (0 : ℝ)..m, Real.exp (-(a + 2 * (m - r)) * l)) =
      (Real.exp (-a * l) - Real.exp (-(a + 2 * m) * l)) / (2 * l) := by
  have hd (r : ℝ) : HasDerivAt
      (fun r : ℝ => Real.exp (-(a + 2 * (m - r)) * l) / (2 * l))
      (Real.exp (-(a + 2 * (m - r)) * l)) r := by
    have h := (((((hasDerivAt_id r).const_sub m).const_mul 2).const_add a).neg.mul_const l).exp
    have h' := h.div_const (2 * l)
    convert h' using 1
    · rfl
    · dsimp
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hd r) ((by fun_prop : Continuous (fun r : ℝ =>
      Real.exp (-(a + 2 * (m - r)) * l))).intervalIntegrable 0 m)]
  simp only [sub_self, mul_zero, add_zero, sub_zero]
  ring

private theorem integral_exp_heat_le (a m l : ℝ) (ha : 0 ≤ a) (_hm : 0 ≤ m)
    (hl : 0 < l) :
    (∫ r in (0 : ℝ)..m, Real.exp (-(a + 2 * (m - r)) * l)) ≤ (2 * l)⁻¹ := by
  rw [integral_exp_heat a m l hl]
  have he : Real.exp (-a * l) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he' : 0 ≤ Real.exp (-(a + 2 * m) * l) := Real.exp_nonneg _
  rw [div_le_iff₀ (by positivity : 0 < 2 * l)]
  rw [inv_mul_cancel₀ (by positivity : 2 * l ≠ 0)]
  linarith

private theorem time_perHeat_spec (M a m x y : ℝ) (hM : 0 < M)
    (ha : 0 ≤ a) (hm : 0 ≤ m) :
    IntegrableOn (fun r => perHeat M (a + 2 * (m - r)) x y) (Ioo 0 m) ∧
    HasSum (fun k : ℤ => (2 * Real.pi * M)⁻¹ * Real.cos (k / M * (x - y)) *
      ((Real.exp (-a * jp (k / M) ^ 2) -
        Real.exp (-(a + 2 * m) * jp (k / M) ^ 2)) / (2 * jp (k / M) ^ 2)))
      (∫ r in (0 : ℝ)..m, perHeat M (a + 2 * (m - r)) x y) := by
  let F : ℤ → ℝ → ℝ := fun k r => (2 * Real.pi * M)⁻¹ *
    Real.cos (k / M * (x - y)) * Real.exp (-(a + 2 * (m - r)) * jp (k / M) ^ 2)
  have hFc (k : ℤ) : Continuous (F k) := by dsimp [F]; fun_prop
  have hFi (k : ℤ) : IntegrableOn (F k) (Ioo 0 m) :=
    (hFc k).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hl (k : ℤ) : 0 < jp ((k : ℝ) / M) ^ 2 := by
    unfold jp
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + ((k : ℝ) / M) ^ 2)]
    positivity
  have hbound (k : ℤ) :
      (∫ r in Ioo (0 : ℝ) m, ‖F k r‖) ≤
        (2 * Real.pi * M)⁻¹ * (2 * jp (k / M) ^ 2)⁻¹ := by
    calc
      _ ≤ ∫ r in Ioo (0 : ℝ) m,
          (2 * Real.pi * M)⁻¹ * Real.exp (-(a + 2 * (m - r)) * jp (k / M) ^ 2) := by
        apply integral_mono_ae (hFi k).norm
          ((by fun_prop : Continuous (fun r : ℝ => (2 * Real.pi * M)⁻¹ *
            Real.exp (-(a + 2 * (m - r)) * jp (k / M) ^ 2))).integrableOn_Icc.mono_set
              Ioo_subset_Icc_self)
        filter_upwards with r
        dsimp [F]
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (Real.exp_nonneg _)]
        have hc := Real.abs_cos_le_one (k / M * (x - y))
        simpa only [Real.norm_eq_abs, mul_one] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
            (Real.exp_nonneg (-(a + 2 * (m - r)) * jp (k / M) ^ 2))
      _ = (2 * Real.pi * M)⁻¹ *
          ∫ r in (0 : ℝ)..m, Real.exp (-(a + 2 * (m - r)) * jp (k / M) ^ 2) := by
        rw [integral_const_mul, intervalIntegral.integral_of_le hm,
          integral_Ioc_eq_integral_Ioo]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_exp_heat_le a m _ ha hm (hl k)) (by positivity)
  have hsum : Summable (fun k => ∫ r in Ioo (0 : ℝ) m, ‖F k r‖) := by
    apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) hbound
    convert (summable_jp_inv_sq M hM).mul_right
      ((2 * Real.pi * M)⁻¹ * (2 : ℝ)⁻¹) using 1
    funext k
    simp only [mul_inv_rev]
    ring
  have heq : (fun r => ∑' k, F k r) =ᵐ[volume.restrict (Ioo 0 m)]
      (fun r => perHeat M (a + 2 * (m - r)) x y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hpos : 0 < a + 2 * (m - r) := by linarith [hr.2]
    convert ((perHeat_fourier M _ x hM hpos).2 y).tsum_eq using 1
    congr 1
    funext k
    dsimp [F]
    ring
  have hcont : ContinuousOn (fun r => perHeat M (a + 2 * (m - r)) x y) (Ioo 0 m) := by
    apply (perHeat_spec M hM).1.continuousOn.comp
      (by fun_prop : Continuous (fun r : ℝ => (a + 2 * (m - r), x, y))).continuousOn
    intro r hr
    change (a + 2 * (m - r), x, y) ∈ Set.Ioi 0 ×ˢ Set.univ
    constructor
    · change 0 < a + 2 * (m - r)
      linarith [hr.2]
    · exact Set.mem_univ _
  have hint : IntegrableOn (fun r => perHeat M (a + 2 * (m - r)) x y) (Ioo 0 m) := by
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc
      _ ≤ ∫⁻ r in Ioo (0 : ℝ) m, ∑' k, ‖F k r‖ₑ := by
        apply lintegral_mono_ae
        filter_upwards [heq] with r hr
        rw [← hr]
        exact enorm_tsum_le_tsum_enorm
      _ = ∑' k, ∫⁻ r in Ioo (0 : ℝ) m, ‖F k r‖ₑ :=
        lintegral_tsum (fun k => (hFi k).aestronglyMeasurable.enorm)
      _ = ∑' k, ENNReal.ofReal (∫ r in Ioo (0 : ℝ) m, ‖F k r‖) := by
        congr 1
        funext k
        exact (ofReal_integral_norm_eq_lintegral_enorm (hFi k)).symm
      _ < ⊤ := hsum.tsum_ofReal_lt_top
  refine ⟨hint, ?_⟩
  have h := hasSum_integral_of_summable_integral_norm hFi hsum
  rw [integral_congr_ae heq] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm] at h
  convert h using 1
  funext k
  dsimp [F]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hm, integral_exp_heat a m _ (hl k)]

private theorem continuous_perHeat_space (M u x : ℝ) (hM : 0 < M) (hu : 0 < u) :
    Continuous (perHeat M u x) := by
  rw [← continuousOn_univ]
  apply (perHeat_spec M hM).1.continuousOn.comp
    (by fun_prop : Continuous (fun y : ℝ => (u, x, y))).continuousOn
  intro y _
  exact ⟨hu, mem_univ _⟩

private theorem continuousOn_heat_raw (M t x : ℝ) (hM : 0 < M) :
    ContinuousOn (fun z : ℝ × ℝ => perHeat M (t - z.1) x z.2) (Iio t ×ˢ univ) := by
  apply (perHeat_spec M hM).1.continuousOn.comp
    (by fun_prop : Continuous (fun z : ℝ × ℝ => (t - z.1, x, z.2))).continuousOn
  intro z hz
  exact ⟨sub_pos.mpr hz.1, mem_univ _⟩

private theorem aestronglyMeasurable_heatKerM (M t x : ℝ) (hM : 0 < M) :
    AEStronglyMeasurable (heatKerM M t x) stMeasure := by
  apply (aestronglyMeasurable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ico)).2
  apply ((continuousOn_heat_raw M t x hM).mono ?_).aestronglyMeasurable
    (measurableSet_Ioo.prod measurableSet_Ico)
  intro z hz
  exact ⟨hz.1.2, mem_univ _⟩

private theorem heatKerM_nonneg (M t x : ℝ) (hM : 0 < M) (z : ℝ × ℝ) :
    0 ≤ heatKerM M t x z := by
  by_cases hz : z ∈ Ioo 0 t ×ˢ Ico (-(Real.pi * M)) (Real.pi * M)
  · rw [heatKerM, indicator_of_mem hz]
    exact ((perHeat_spec M hM).2.1 _ _ _ (sub_pos.mpr hz.1.2)).le
  · simp [heatKerM, hz]

private theorem lintegral_heatKerM_mul (M t s x y : ℝ) (hM : 0 < M)
    (_ht : 0 ≤ t) (_hs : 0 ≤ s) :
    ∫⁻ z, ENNReal.ofReal (heatKerM M t x z * heatKerM M s y z) ∂stMeasure =
      ∫⁻ r in Ioo (0 : ℝ) (min t s), ENNReal.ofReal (perHeat M (t + s - 2 * r) x y) := by
  let B := Ico (-(Real.pi * M)) (Real.pi * M)
  let S := Ioo (0 : ℝ) (min t s) ×ˢ B
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ico
  have hfun : (fun z => ENNReal.ofReal (heatKerM M t x z * heatKerM M s y z)) =
      S.indicator (fun z => ENNReal.ofReal
        (perHeat M (t - z.1) x z.2 * perHeat M (s - z.1) y z.2)) := by
    funext z
    by_cases hzt : z.1 ∈ Ioo 0 t <;> by_cases hzs : z.1 ∈ Ioo 0 s <;>
      by_cases hzb : z.2 ∈ B <;>
      simp_all [heatKerM, S, B, Set.mem_Ioo, lt_min_iff]
  rw [hfun, lintegral_indicator hS]
  have hsub : S ⊆ Ioi (0 : ℝ) ×ˢ univ := fun z hz => ⟨hz.1.1, mem_univ _⟩
  rw [stMeasure, Measure.restrict_restrict_of_subset hsub]
  have hc : ContinuousOn (fun z : ℝ × ℝ =>
      perHeat M (t - z.1) x z.2 * perHeat M (s - z.1) y z.2) S := by
    apply ((continuousOn_heat_raw M t x hM).mono ?_).mul
      ((continuousOn_heat_raw M s y hM).mono ?_)
    · intro z hz
      exact ⟨lt_of_lt_of_le hz.1.2 (min_le_left _ _), mem_univ _⟩
    · intro z hz
      exact ⟨lt_of_lt_of_le hz.1.2 (min_le_right _ _), mem_univ _⟩
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  rw [setLIntegral_prod _ (hc.aestronglyMeasurable hS).aemeasurable.ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have htr : 0 < t - r := sub_pos.mpr (lt_of_lt_of_le hr.2 (min_le_left _ _))
  have hsr : 0 < s - r := sub_pos.mpr (lt_of_lt_of_le hr.2 (min_le_right _ _))
  have hi : IntegrableOn (fun z => perHeat M (t - r) x z * perHeat M (s - r) y z) B :=
    ((continuous_perHeat_space M _ x hM htr).mul
      (continuous_perHeat_space M _ y hM hsr)).integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [show B = Ico (-(Real.pi * M)) (Real.pi * M) from rfl,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos])]
    exact heatKer_chapman M t s x y r hM hr.2
  · filter_upwards with z
    exact mul_nonneg ((perHeat_spec M hM).2.1 _ _ _ htr).le
      ((perHeat_spec M hM).2.1 _ _ _ hsr).le

private theorem abs_sub_add_min (t s : ℝ) : |t - s| + 2 * min t s = t + s := by
  rcases le_total t s with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem time_heat_integrable (M t s x y : ℝ) (hM : 0 < M)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    IntegrableOn (fun r => perHeat M (t + s - 2 * r) x y) (Ioo 0 (min t s)) := by
  convert (time_perHeat_spec M |t - s| (min t s) x y hM (abs_nonneg _)
    (le_min ht hs)).1 using 1
  funext r
  congr 1
  linarith [abs_sub_add_min t s]

private theorem integrable_heatKerM_mul (M t s x y : ℝ) (hM : 0 < M)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Integrable (fun z => heatKerM M t x z * heatKerM M s y z) stMeasure := by
  refine ⟨(aestronglyMeasurable_heatKerM M t x hM).mul
    (aestronglyMeasurable_heatKerM M s y hM), ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq : (fun z => ‖heatKerM M t x z * heatKerM M s y z‖ₑ) =
      (fun z => ENNReal.ofReal (heatKerM M t x z * heatKerM M s y z)) := by
    funext z
    exact Real.enorm_eq_ofReal (mul_nonneg (heatKerM_nonneg M t x hM z)
      (heatKerM_nonneg M s y hM z))
  rw [heq, lintegral_heatKerM_mul M t s x y hM ht hs]
  have hi := time_heat_integrable M t s x y hM ht hs
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 (min t s))]
      (fun r => perHeat M (t + s - 2 * r) x y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact ((perHeat_spec M hM).2.1 _ _ _ (by
      linarith [lt_of_lt_of_le hr.2 (min_le_left t s),
        lt_of_lt_of_le hr.2 (min_le_right t s)])).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg]
  exact ENNReal.ofReal_lt_top

private theorem heatKerM_eq_zero_of_nonpos (M t x : ℝ) (ht : t ≤ 0) :
    heatKerM M t x = 0 := by
  funext z
  have hz : z ∉ Ioo 0 t ×ˢ Ico (-(Real.pi * M)) (Real.pi * M) := by
    intro hz
    linarith [hz.1.1, hz.1.2]
  simp [heatKerM, hz]

theorem memLp_heatKerM (M t x : ℝ) (hM : 0 < M) : MemLp (heatKerM M t x) 2 stMeasure := by
  by_cases ht : 0 ≤ t
  · apply (memLp_two_iff_integrable_sq (aestronglyMeasurable_heatKerM M t x hM)).2
    simpa only [pow_two] using integrable_heatKerM_mul M t t x x hM ht ht
  · rw [heatKerM_eq_zero_of_nonpos M t x (le_of_not_ge ht)]
    exact MemLp.zero

/-- Lemma S3.2(a): `⟨k_{t,x}, k_{s,y}⟩ = ∫_0^{t∧s} H^M_{t+s-2r}(x, y) dr`, and its Fourier
series. -/
theorem integral_heatKerM_mul (M t s x y : ℝ) (hM : 0 < M) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∫ z, heatKerM M t x z * heatKerM M s y z ∂stMeasure =
        ∫ r in (0 : ℝ)..min t s, perHeat M (t + s - 2 * r) x y ∧
      HasSum (fun k : ℤ ↦ (2 * Real.pi * M)⁻¹ * Real.cos (k / M * (x - y)) *
          ((Real.exp (-|t - s| * jp (k / M) ^ 2) - Real.exp (-(t + s) * jp (k / M) ^ 2)) /
            (2 * jp (k / M) ^ 2)))
        (∫ z, heatKerM M t x z * heatKerM M s y z ∂stMeasure) := by
  have hid : ∫ z, heatKerM M t x z * heatKerM M s y z ∂stMeasure =
      ∫ r in (0 : ℝ)..min t s, perHeat M (t + s - 2 * r) x y := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun z => mul_nonneg (heatKerM_nonneg M t x hM z)
        (heatKerM_nonneg M s y hM z)))
      ((aestronglyMeasurable_heatKerM M t x hM).mul
        (aestronglyMeasurable_heatKerM M s y hM))]
    rw [lintegral_heatKerM_mul M t s x y hM ht hs]
    rw [intervalIntegral.integral_of_le (le_min ht hs), integral_Ioc_eq_integral_Ioo]
    exact (integral_eq_lintegral_of_nonneg_ae
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact ((perHeat_spec M hM).2.1 _ _ _ (by
          linarith [lt_of_lt_of_le hr.2 (min_le_left t s),
            lt_of_lt_of_le hr.2 (min_le_right t s)])).le)
      (time_heat_integrable M t s x y hM ht hs).aestronglyMeasurable).symm
  refine ⟨hid, ?_⟩
  rw [hid]
  have h := (time_perHeat_spec M |t - s| (min t s) x y hM
    (abs_nonneg _) (le_min ht hs)).2
  convert h using 1
  · funext k
    rw [abs_sub_add_min]
  · congr 1
    funext r
    congr 1
    linarith [abs_sub_add_min t s]

/-- Lemma S3.2(b): `‖k_{t,x}‖² ≤ (4π)⁻¹(M⁻¹ + π)`. -/
theorem integral_heatKerM_sq_le (M t x : ℝ) (hM : 0 < M) :
    ∫ z, heatKerM M t x z ^ 2 ∂stMeasure ≤ (4 * Real.pi)⁻¹ * (M⁻¹ + Real.pi) := by
  by_cases ht : 0 ≤ t
  · have h := (integral_heatKerM_mul M t t x x hM ht ht).2
    simp only [sub_self, abs_zero, neg_zero, zero_mul, mul_zero, Real.exp_zero, Real.cos_zero,
      mul_one] at h
    have hsum : Summable (fun k : ℤ =>
        (2 * Real.pi * M)⁻¹ * (2 * jp (k / M) ^ 2)⁻¹) := by
      convert (summable_jp_inv_sq M hM).mul_left ((2 * Real.pi * M)⁻¹ * (2 : ℝ)⁻¹) using 1
      funext k
      simp only [mul_inv_rev]
      ring
    have hb : ∀ k : ℤ, (2 * Real.pi * M)⁻¹ *
        ((1 - Real.exp (-(t + t) * jp (k / M) ^ 2)) / (2 * jp (k / M) ^ 2)) ≤
          (2 * Real.pi * M)⁻¹ * (2 * jp (k / M) ^ 2)⁻¹ := by
      intro k
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity)
        (sub_le_self _ (Real.exp_nonneg _))
    rw [show (fun z => heatKerM M t x z ^ 2) =
        (fun z => heatKerM M t x z * heatKerM M t x z) by funext z; ring, ← h.tsum_eq]
    calc
      _ ≤ ∑' k : ℤ, (2 * Real.pi * M)⁻¹ * (2 * jp (k / M) ^ 2)⁻¹ :=
        h.summable.tsum_le_tsum hb hsum
      _ = (4 * Real.pi)⁻¹ *
          (M⁻¹ * ∑' k : ℤ, (jp (k / M) ^ 2)⁻¹) := by
        simp only [mul_inv_rev]
        simp_rw [tsum_mul_left, tsum_mul_right]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (tsum_jp_inv_sq_le M hM) (by positivity)
  · rw [heatKerM_eq_zero_of_nonpos M t x (le_of_not_ge ht)]
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    positivity

/-- Lemma S3.2(d): periodicity and translation invariance of the covariance. -/
theorem heatKerM_periodic (M t s x y a : ℝ) (hM : 0 < M) :
    heatKerM M t (x + 2 * Real.pi * M) = heatKerM M t x ∧
      ∫ z, heatKerM M t (x + a) z * heatKerM M s (y + a) z ∂stMeasure =
        ∫ z, heatKerM M t x z * heatKerM M s y z ∂stMeasure := by
  refine ⟨heatKerM_periodic_x M t x hM, ?_⟩
  by_cases ht : 0 ≤ t
  · by_cases hs : 0 ≤ s
    · rw [(integral_heatKerM_mul M t s (x + a) (y + a) hM ht hs).1,
        (integral_heatKerM_mul M t s x y hM ht hs).1]
      congr 1
      funext r
      exact (perHeat_spec M hM).2.2.2.1 _ _ _ _
    · rw [heatKerM_eq_zero_of_nonpos M s (y + a) (le_of_not_ge hs),
        heatKerM_eq_zero_of_nonpos M s y (le_of_not_ge hs)]
      simp
  · rw [heatKerM_eq_zero_of_nonpos M t (x + a) (le_of_not_ge ht),
      heatKerM_eq_zero_of_nonpos M t x (le_of_not_ge ht)]
    simp

private theorem integrable_min_inv_sq (h : ℝ) (hh : 0 ≤ h) :
    Integrable (fun u : ℝ => min ((1 + u ^ 2)⁻¹) h) := by
  apply integrable_inv_one_add_sq.mono' (by fun_prop)
  filter_upwards with u
  rw [Real.norm_of_nonneg (le_min (by positivity) hh)]
  exact min_le_left _ _

private theorem integral_min_inv_sq_le (h : ℝ) (hh : 0 ≤ h) :
    (∫ u in Ioi (0 : ℝ), min ((1 + u ^ 2)⁻¹) h) ≤ 2 * Real.sqrt h := by
  rcases hh.eq_or_lt with rfl | hh
  · have hz (u : ℝ) : min ((1 + u ^ 2)⁻¹) (0 : ℝ) = 0 := min_eq_right (by positivity)
    simp only [hz, integral_zero, Real.sqrt_zero, mul_zero, le_refl]
  let R := (Real.sqrt h)⁻¹
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hR : 0 < R := inv_pos.mpr hs
  have hi := (integrable_min_inv_sq h hh.le).integrableOn (s := Ioi (0 : ℝ))
  have hiR := (integrable_min_inv_sq h hh.le).integrableOn (s := Ioi R)
  rw [← intervalIntegral.integral_interval_add_Ioi hi hiR]
  have hgcont : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro u
    positivity
  have hfirst : (∫ u in (0 : ℝ)..R, min ((1 + u ^ 2)⁻¹) h) ≤ R * h := by
    calc
      _ ≤ ∫ _u in (0 : ℝ)..R, h := by
        apply intervalIntegral.integral_mono hR.le
          ((hgcont.min continuous_const).intervalIntegrable _ _)
          intervalIntegrable_const
        intro u
        exact min_le_right _ _
      _ = R * h := by simp
  have htailInt : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  have htail : (∫ u in Ioi R, min ((1 + u ^ 2)⁻¹) h) ≤ R⁻¹ := by
    calc
      _ ≤ ∫ u in Ioi R, u ^ (-2 : ℝ) := by
        apply integral_mono_ae hiR htailInt
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hR.trans hu
        calc
          _ ≤ (1 + u ^ 2)⁻¹ := min_le_left _ _
          _ ≤ (u ^ 2)⁻¹ := inv_le_inv₀ (by positivity) (by positivity) |>.2 (by linarith)
          _ = u ^ (-2 : ℝ) := by simp [Real.rpow_neg hu0.le]
      _ = R⁻¹ := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
        norm_num [Real.rpow_neg_one]
  calc
    _ ≤ R * h + R⁻¹ := add_le_add hfirst htail
    _ = 2 * Real.sqrt h := by
      dsimp [R]
      have hsq := Real.sq_sqrt hh.le
      rw [inv_inv]
      field_simp
      nlinarith

private theorem tsum_min_jp_inv_sq_le (M h : ℝ) (hM : 0 < M) (hh : 0 ≤ h) :
    M⁻¹ * ∑' k : ℤ, min ((jp ((k : ℝ) / M) ^ 2)⁻¹) h ≤
      (M⁻¹ + 4) * Real.sqrt h := by
  let f : ℝ → ℝ := fun x => min ((1 + (x / M) ^ 2)⁻¹) h
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    apply min_le_min_right
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    have hdiv : x / M ≤ y / M := (div_le_div_iff_of_pos_right hM).2 hxy
    have hsquare : (x / M) ^ 2 ≤ (y / M) ^ 2 :=
      (sq_le_sq₀ (div_nonneg hx hM.le) (div_nonneg hy hM.le)).2 hdiv
    linarith
  have hfInt : Integrable f volume := by
    simpa [f, div_eq_mul_inv, mul_comm] using
      (integrable_min_inv_sq h hh).comp_mul_left' (inv_ne_zero hM.ne')
  have hfOn : IntegrableOn f (Ioi 0) := hfInt.integrableOn
  have hfNonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := by
    intro x hx
    exact le_min (by positivity) hh
  have hNat : Summable (fun n : ℕ => f (n : ℝ)) :=
    hanti.summable_of_integrableOn_Ioi_zero hfOn hfNonneg
  have hNatNeg : Summable (fun n : ℕ => f ((-(n : ℤ) : ℤ) : ℝ)) := by
    apply hNat.congr
    intro n
    simp [f, neg_div, Int.cast_neg]
  have hInt : Summable (fun k : ℤ => f (k : ℝ)) := Summable.of_nat_of_neg hNat hNatNeg
  have hEven : Function.Even (fun k : ℤ => f (k : ℝ)) := by
    intro k
    simp [f, neg_div]
  have hIntegral : (∫ x in Ioi 0, f x) ≤ M * (2 * Real.sqrt h) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ => min ((1 + x ^ 2)⁻¹) h) 0 (inv_pos.mpr hM)
    have heq : (∫ x in Ioi 0, f x) =
        M * ∫ x in Ioi (0 : ℝ), min ((1 + x ^ 2)⁻¹) h := by
      simpa only [f, div_eq_mul_inv, mul_comm, inv_inv, mul_zero, smul_eq_mul] using hcomp
    rw [heq]
    exact mul_le_mul_of_nonneg_left (integral_min_inv_sq_le h hh) hM.le
  have hPosBound : ∑' n : ℕ, f ((n + 1 : ℕ) : ℝ) ≤ M * (2 * Real.sqrt h) := by
    exact (hanti.tsum_add_one_le_integral hfOn hfNonneg).trans hIntegral
  have hPNatBound : ∑' n : ℕ+, f (n : ℝ) ≤ M * (2 * Real.sqrt h) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (n : ℝ))]
    exact hPosBound
  have hsum : ∑' k : ℤ, f (k : ℝ) ≤ min 1 h + 4 * M * Real.sqrt h := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hInt]
    have hzero : f (0 : ℤ) = min 1 h := by simp [f]
    rw [hzero]
    have htwice := add_le_add hPNatBound hPNatBound
    have hh' : (2 : ℕ) • (∑' n : ℕ+, f (n : ℝ)) ≤ 4 * M * Real.sqrt h := by
      simp only [two_nsmul]
      linarith
    simp only [Int.cast_natCast]
    linarith
  have hjp (x : ℝ) : jp x ^ 2 = 1 + x ^ 2 := by
    unfold jp
    rw [Real.sq_sqrt]
    positivity
  have hsum' : ∑' k : ℤ, min ((jp ((k : ℝ) / M) ^ 2)⁻¹) h ≤
      min 1 h + 4 * M * Real.sqrt h := by
    simpa [f, hjp] using hsum
  have hmin : min 1 h ≤ Real.sqrt h := by
    rcases le_total h 1 with hh1 | hh1
    · rw [min_eq_right hh1]
      nlinarith [Real.sqrt_nonneg h, Real.sq_sqrt hh]
    · rw [min_eq_left hh1]
      exact Real.one_le_sqrt.mpr hh1
  calc
    _ ≤ M⁻¹ * (min 1 h + 4 * M * Real.sqrt h) :=
      mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ ≤ M⁻¹ * (Real.sqrt h + 4 * M * Real.sqrt h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (M⁻¹ + 4) * Real.sqrt h := by field_simp

private theorem mode_variance_le (d b c l h z n : ℝ) (hl : 0 < l)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hb0 : 0 ≤ b) (_hb1 : b ≤ 1)
    (hdecay : 1 - d ≤ l * h) (hc1 : c ≤ 1) (hcm1 : -1 ≤ c)
    (hcos : 2 - 2 * c ≤ (n * z) ^ 2) (hn : n ^ 2 ≤ l) (hh : 0 ≤ h) :
    (1 - d ^ 2 * b + (1 - b) - 2 * c * (d - d * b)) / (2 * l) ≤
      2 * min l⁻¹ h + 4 * min l⁻¹ (z ^ 2) := by
  let u := min 1 (l * h)
  let v := min 1 (l * z ^ 2)
  have hu0 : 0 ≤ u := le_min zero_le_one (mul_nonneg hl.le hh)
  have hv0 : 0 ≤ v := le_min zero_le_one (mul_nonneg hl.le (sq_nonneg _))
  have hu : 1 - d ≤ u := le_min (by linarith) hdecay
  have ht1 : 1 - d ^ 2 ≤ 2 * u := by nlinarith [sq_nonneg (1 - d)]
  have ht2 : (1 - d) ^ 2 ≤ u := by nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd1)]
  have hw0 : 0 ≤ 2 * d * (1 - c) := by positivity
  have hw : 2 * d * (1 - c) ≤ 4 * v := by
    have hz : (n * z) ^ 2 ≤ l * z ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg z)]
    have hsmall : 2 * d * (1 - c) ≤ l * z ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hc1)]
    have hlarge : 2 * d * (1 - c) ≤ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hc1)]
    dsimp [v]
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    exact le_min (by linarith) (by nlinarith [sq_nonneg z])
  have hbracket : 0 ≤ (1 - d) ^ 2 + 2 * d * (1 - c) := by positivity
  have hdrop : (1 - b) * ((1 - d) ^ 2 + 2 * d * (1 - c)) ≤
      (1 - d) ^ 2 + 2 * d * (1 - c) := by
    nlinarith [mul_nonneg hb0 hbracket]
  have hnum : 1 - d ^ 2 * b + (1 - b) - 2 * c * (d - d * b) ≤ 4 * u + 8 * v := by
    calc
      _ = (1 - d ^ 2) + (1 - b) * ((1 - d) ^ 2 + 2 * d * (1 - c)) := by ring
      _ ≤ (1 - d ^ 2) + ((1 - d) ^ 2 + 2 * d * (1 - c)) := by linarith
      _ ≤ 4 * u + 8 * v := by linarith
  have hu' : u = l * min l⁻¹ h := by
    dsimp [u]
    rw [mul_min_of_nonneg _ _ hl.le, mul_inv_cancel₀ hl.ne']
  have hv' : v = l * min l⁻¹ (z ^ 2) := by
    dsimp [v]
    rw [mul_min_of_nonneg _ _ hl.le, mul_inv_cancel₀ hl.ne']
  rw [div_le_iff₀ (by positivity : 0 < 2 * l)]
  rw [hu', hv'] at hnum
  nlinarith

private def covMode (M t s x y : ℝ) (k : ℤ) : ℝ :=
  (2 * Real.pi * M)⁻¹ * Real.cos (k / M * (x - y)) *
    ((Real.exp (-|t - s| * jp (k / M) ^ 2) -
      Real.exp (-(t + s) * jp (k / M) ^ 2)) / (2 * jp (k / M) ^ 2))

private theorem covMode_sub_le (M t s x y : ℝ) (k : ℤ) (hM : 0 < M)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    covMode M t t x x k + covMode M s s y y k - 2 * covMode M t s x y k ≤
      (2 * Real.pi * M)⁻¹ * (2 * min ((jp (k / M) ^ 2)⁻¹) (t - s) +
        4 * min ((jp (k / M) ^ 2)⁻¹) ((x - y) ^ 2)) := by
  let l := jp ((k : ℝ) / M) ^ 2
  let d := Real.exp (-(t - s) * l)
  let b := Real.exp (-(s + s) * l)
  have hl : 0 < l := by dsimp [l, jp]; rw [Real.sq_sqrt (by positivity)]; positivity
  have hn : ((k : ℝ) / M) ^ 2 ≤ l := by
    dsimp [l, jp]
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hd0 : 0 ≤ d := Real.exp_nonneg _
  have hd1 : d ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hb0 : 0 ≤ b := Real.exp_nonneg _
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hdecay : 1 - d ≤ l * (t - s) := by
    have h := Real.add_one_le_exp (-(t - s) * l)
    dsimp [d]
    nlinarith
  have hcos : 2 - 2 * Real.cos (k / M * (x - y)) ≤ (k / M * (x - y)) ^ 2 := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := k / M * (x - y))]
  have hscalar := mode_variance_le d b (Real.cos (k / M * (x - y))) l (t - s)
    (x - y) (k / M) hl hd0 hd1 hb0 hb1 hdecay (Real.cos_le_one _)
      (Real.neg_one_le_cos _) hcos hn (sub_nonneg.mpr hst)
  have heT : Real.exp (-(t + t) * l) = d ^ 2 * b := by
    dsimp [d, b]
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have heTS : Real.exp (-(t + s) * l) = d * b := by
    dsimp [d, b]
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_left hscalar
    (by positivity : 0 ≤ (2 * Real.pi * M)⁻¹)
  convert hmul using 1
  dsimp [covMode]
  simp only [sub_self, abs_zero, neg_zero, zero_mul, mul_zero, Real.exp_zero,
    Real.cos_zero, mul_one, abs_of_nonneg (sub_nonneg.mpr hst)]
  change (2 * Real.pi * M)⁻¹ * ((1 - Real.exp (-(t + t) * l)) / (2 * l)) +
    (2 * Real.pi * M)⁻¹ * ((1 - b) / (2 * l)) -
    2 * ((2 * Real.pi * M)⁻¹ * Real.cos (k / M * (x - y)) *
      ((d - Real.exp (-(t + s) * l)) / (2 * l))) = _
  rw [heT, heTS]
  ring

private theorem summable_min_jp (M h : ℝ) (hM : 0 < M) (hh : 0 ≤ h) :
    Summable (fun k : ℤ => min ((jp (k / M) ^ 2)⁻¹) h) := by
  apply Summable.of_nonneg_of_le (fun k => le_min (by positivity) hh)
    (fun k => min_le_left _ _) (summable_jp_inv_sq M hM)

private theorem integral_heatKerM_sub_sq_le_of_le (M t s x y : ℝ) (hM : 0 < M)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ z, (heatKerM M t x z - heatKerM M s y z) ^ 2 ∂stMeasure ≤
      (2 * Real.pi)⁻¹ * (M⁻¹ + 4) * (2 * |t - s| ^ (1 / 2 : ℝ) + 4 * |x - y|) := by
  have ht := hs.trans hst
  have htt := (integral_heatKerM_mul M t t x x hM ht ht).2
  have hss := (integral_heatKerM_mul M s s y y hM hs hs).2
  have hts := (integral_heatKerM_mul M t s x y hM ht hs).2
  change HasSum (covMode M t t x x) _ at htt
  change HasSum (covMode M s s y y) _ at hss
  change HasSum (covMode M t s x y) _ at hts
  have hseries := (htt.add hss).sub (hts.mul_left 2)
  have hiTT := integrable_heatKerM_mul M t t x x hM ht ht
  have hiSS := integrable_heatKerM_mul M s s y y hM hs hs
  have hiTS := integrable_heatKerM_mul M t s x y hM ht hs
  have hid : ∫ z, (heatKerM M t x z - heatKerM M s y z) ^ 2 ∂stMeasure =
      (∫ z, heatKerM M t x z * heatKerM M t x z ∂stMeasure) +
      (∫ z, heatKerM M s y z * heatKerM M s y z ∂stMeasure) -
      2 * (∫ z, heatKerM M t x z * heatKerM M s y z ∂stMeasure) := by
    have hfun : (fun z => (heatKerM M t x z - heatKerM M s y z) ^ 2) =
        (fun z => heatKerM M t x z * heatKerM M t x z +
          heatKerM M s y z * heatKerM M s y z - 2 * (heatKerM M t x z * heatKerM M s y z)) := by
      funext z
      ring
    rw [hfun]
    calc
      _ = (∫ z, heatKerM M t x z * heatKerM M t x z +
          heatKerM M s y z * heatKerM M s y z ∂stMeasure) -
          ∫ z, 2 * (heatKerM M t x z * heatKerM M s y z) ∂stMeasure := by
        exact integral_sub (f := fun z => heatKerM M t x z * heatKerM M t x z +
          heatKerM M s y z * heatKerM M s y z) (hiTT.add hiSS) (hiTS.const_mul 2)
      _ = _ := by rw [integral_add hiTT hiSS, integral_const_mul]
  rw [hid, ← hseries.tsum_eq]
  have hA := summable_min_jp M (t - s) hM (sub_nonneg.mpr hst)
  have hB := summable_min_jp M ((x - y) ^ 2) hM (sq_nonneg _)
  have hsum := ((hA.mul_left 2).add (hB.mul_left 4)).mul_left ((2 * Real.pi * M)⁻¹)
  calc
    _ ≤ ∑' k : ℤ, (2 * Real.pi * M)⁻¹ *
        (2 * min ((jp (k / M) ^ 2)⁻¹) (t - s) +
          4 * min ((jp (k / M) ^ 2)⁻¹) ((x - y) ^ 2)) :=
      hseries.summable.tsum_le_tsum (fun k => covMode_sub_le M t s x y k hM hs hst) hsum
    _ = (2 * Real.pi)⁻¹ * (2 * (M⁻¹ * ∑' k : ℤ, min ((jp (k / M) ^ 2)⁻¹) (t - s)) +
        4 * (M⁻¹ * ∑' k : ℤ, min ((jp (k / M) ^ 2)⁻¹) ((x - y) ^ 2))) := by
      rw [tsum_mul_left, (hA.mul_left 2).tsum_add (hB.mul_left 4),
        tsum_mul_left, tsum_mul_left]
      simp only [mul_inv_rev]
      ring
    _ ≤ (2 * Real.pi)⁻¹ * (2 * ((M⁻¹ + 4) * Real.sqrt (t - s)) +
        4 * ((M⁻¹ + 4) * Real.sqrt ((x - y) ^ 2))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add
        (mul_le_mul_of_nonneg_left (tsum_min_jp_inv_sq_le M (t - s) hM
          (sub_nonneg.mpr hst)) (by norm_num))
        (mul_le_mul_of_nonneg_left (tsum_min_jp_inv_sq_le M ((x - y) ^ 2) hM
          (sq_nonneg _)) (by norm_num))
    _ = _ := by
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, abs_of_nonneg (sub_nonneg.mpr hst)]
      ring

/-- Lemma S3.2(c): `‖k_{t,x} - k_{s,y}‖² ≤ (2π)⁻¹(M⁻¹ + 4)(2|t - s|^{1/2} + 4|x - y|)`. -/
theorem integral_heatKerM_sub_sq_le (M t s x y : ℝ) (hM : 0 < M) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∫ z, (heatKerM M t x z - heatKerM M s y z) ^ 2 ∂stMeasure ≤
      (2 * Real.pi)⁻¹ * (M⁻¹ + 4) * (2 * |t - s| ^ (1 / 2 : ℝ) + 4 * |x - y|) := by
  rcases le_total s t with h | h
  · exact integral_heatKerM_sub_sq_le_of_le M t s x y hM hs h
  · have hbound := integral_heatKerM_sub_sq_le_of_le M s t y x hM ht h
    rw [abs_sub_comm s t, abs_sub_comm y x] at hbound
    convert hbound using 1
    congr 1
    funext z
    ring

private theorem norm_toLp_sub_sq {f g : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 stMeasure) (hg : MemLp g 2 stMeasure) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ z, (f z - g z) ^ 2 ∂stMeasure := by
  rw [← MemLp.toLp_sub hf hg, norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def]
  simp only [RCLike.re_to_real]
  apply integral_congr_ae
  filter_upwards [(hf.sub hg).coeFn_toLp] with z hz
  simp [hz]

private theorem heatKerM_max_zero (M t x : ℝ) : heatKerM M t x = heatKerM M (max t 0) x := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht]
  · rw [max_eq_right ht, heatKerM_eq_zero_of_nonpos M t x ht,
      heatKerM_eq_zero_of_nonpos M 0 x le_rfl]

/-- Lemma S3.2(e): `(t, x) ↦ k_{t,x} ∈ H` is continuous. -/
theorem continuous_heatKerM (M : ℝ) (hM : 0 < M) :
    Continuous fun q : ℝ × ℝ ↦ (memLp_heatKerM M q.1 q.2 hM).toLp (heatKerM M q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : Tendsto (fun q' : ℝ × ℝ => (2 * Real.pi)⁻¹ * (M⁻¹ + 4) *
      (2 * |max q'.1 0 - max q.1 0| ^ (1 / 2 : ℝ) + 4 * |q'.2 - q.2|)) (𝓝 q) (𝓝 0) := by
    have hc : Continuous (fun q' : ℝ × ℝ => (2 * Real.pi)⁻¹ * (M⁻¹ + 4) *
        (2 * |max q'.1 0 - max q.1 0| ^ (1 / 2 : ℝ) + 4 * |q'.2 - q.2|)) := by
      fun_prop (disch := norm_num)
    convert hc.tendsto q using 1; norm_num
  have hsq : Tendsto (fun q' : ℝ × ℝ =>
      ‖(memLp_heatKerM M q'.1 q'.2 hM).toLp (heatKerM M q'.1 q'.2) -
        (memLp_heatKerM M q.1 q.2 hM).toLp (heatKerM M q.1 q.2)‖ ^ 2) (𝓝 q) (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) (fun q' => ?_) hb
    rw [norm_toLp_sub_sq, heatKerM_max_zero M q'.1 q'.2, heatKerM_max_zero M q.1 q.2]
    exact integral_heatKerM_sub_sq_le M _ _ _ _ hM (le_max_right _ _) (le_max_right _ _)
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

end InfiniteVolume.Stochastic
