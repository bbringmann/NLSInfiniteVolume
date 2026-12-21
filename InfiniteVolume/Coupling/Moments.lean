module

public import InfiniteVolume.Stochastic.Stationarity
public import InfiniteVolume.Stochastic.Galerkin.Invariance
public import InfiniteVolume.Coupling.Weighted
import InfiniteVolume.Probability.TailMoment
import InfiniteVolume.Stochastic.Barrier
import InfiniteVolume.Stochastic.LinearObject
import InfiniteVolume.Stochastic.InteriorNoise
import InfiniteVolume.Stochastic.NoiseWindow
import InfiniteVolume.Gibbs.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Uniform moments for the coupling argument

The space-time tail bound, weighted solution moments, and weighted linear-noise estimates.
The first-moment argument uses the uniform tail bound for every volume `L ≥ 1` (Deviation 21 in
`docs/ERRATA-AND-DEVIATIONS.md`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Coupling

open InfiniteVolume.Stochastic

/-- `measure:cor-Ltx-bound` (tex L736–752), in law form, for all `L ≥ 1` (Deviation 12; the paper
states `L ≥ 10`): `P(‖ψ_L‖_{L^∞([0,T]×[-R,R])} ≥ C(log(T + R) + λ)^{1/2}) ≤ Ce^{-cλ}`. -/
theorem cor_Ltx_bound (p : ℝ) (hp : 1 < p) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ L : ℝ, 1 ≤ L → ∀ T R lam : ℝ, 1 ≤ T → 10 ≤ R → 0 < lam →
      shePathLaw p L (gibbs p L) {ψ | ENNReal.ofReal (C * (Real.log (T + R) + lam) ^ (1 / 2 : ℝ)) ≤
        ⨆ q ∈ Set.Icc 0 T ×ˢ Set.Icc (-R) R, ‖ψ q‖ₑ} ≤
          ENNReal.ofReal (C * Real.exp (-c * lam)) := by
  obtain ⟨C, c, hC, hc, h⟩ := cor_Ltx_bound_of_invariant p hp
  refine ⟨C, c, hC, hc, ?_⟩
  intro L hL
  exact h L hL (fun t ht => gibbs_invariant_she p L t hp (by linarith) ht)

/-- `measure:cor-Ltx-bound` on an arbitrary probability space: datum `Φ ∼ μ_L` independent of the
noise of an isonormal pair (Cor. S6.5(c)). -/
theorem cor_Ltx_bound_of_indep (p : ℝ) (hp : 1 < p) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ), IsIsonormalPair P W → ∀ (Φ : Ω → C(ℝ, ℂ)),
      Measurable Φ → ∀ L : ℝ, 1 ≤ L → P.map Φ = gibbs p L →
      Indep (MeasurableSpace.comap Φ inferInstance) (windowSigma P W (Set.Ioi 0)) P →
      ∀ T R lam : ℝ, 1 ≤ T → 10 ≤ R → 0 < lam →
        P {ω | ENNReal.ofReal (C * (Real.log (T + R) + lam) ^ (1 / 2 : ℝ)) ≤
          ⨆ q ∈ Set.Icc 0 T ×ˢ Set.Icc (-R) R, ‖sheSol p L W Φ ω q‖ₑ} ≤
            ENNReal.ofReal (C * Real.exp (-c * lam)) := by
  obtain ⟨C, c, hC, hc, h⟩ := cor_Ltx_bound p hp
  refine ⟨C, c, hC, hc, ?_⟩
  intro Ω mΩ P W hW Φ hΦ L hL hlaw hind T R lam hT hR hlam
  have hmap := hW.map_sheSol p L hp (by linarith) Φ hΦ hind
  rw [hlaw] at hmap
  have hb := h L hL T R lam hT hR hlam
  have hE : MeasurableSet {ψ : C(ℝ × ℝ, ℂ) |
      ENNReal.ofReal (C * (Real.log (T + R) + lam) ^ (1 / 2 : ℝ)) ≤
        ⨆ q ∈ Icc 0 T ×ˢ Icc (-R) R, ‖ψ q‖ₑ} :=
    measurableSet_le measurable_const (measurable_iSup_enorm _ (isCompact_Icc.prod isCompact_Icc))
  rw [← hmap, Measure.map_apply (hW.measurable_sheSol p L hp (by linarith) Φ hΦ) hE] at hb
  exact hb

/-- `measure:lem-Wasserstein#local-OU-supremum` (tex L1172–1183): uniformly in `M ≥ 1` and `j`,
`𝔼 sup_{[0,4]×[j,j+1]} |z_M| ≤ C`. -/
theorem local_OU_supremum :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ),
      IsIsonormalPair P W → ∀ M : ℝ, 1 ≤ M → ∀ j : ℤ,
      ∫⁻ ω, ⨆ q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc (j : ℝ) (j + 1), ‖linearObject M W ω q‖ₑ ∂P ≤
        ENNReal.ofReal C := by
  refine ⟨2400, ?_⟩
  intro Ω mΩ P W hW M hM j
  have hi : M⁻¹ ≤ 1 := by
    simpa using (inv_le_inv₀ (by linarith : 0 < M) (by norm_num : (0 : ℝ) < 1)).mpr hM
  have hA : linA M = 16 := by rw [linA, max_eq_left hi]; norm_num
  have h := (hW.linearObject_box M (by linarith) 0 j (by norm_num) 4 1
    (by norm_num) (by norm_num)).1 1 le_rfl
  have hs : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num only [hA, chainC0, mul_one, hs, Nat.cast_ofNat, Nat.cast_one, zero_add,
    one_div, ENNReal.rpow_one] at h
  exact h

private def unitSup (ψ : C(ℝ × ℝ, ℂ)) (j : ℤ) : ℝ≥0∞ :=
  ⨆ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (j : ℝ) (j + 1), ‖ψ q‖ₑ

private def pathWeight (a : ℝ) (ψ : C(ℝ × ℝ, ℂ)) : ℝ≥0∞ :=
  ⨆ t ∈ Icc (0 : ℝ) 4, ceNorm a (fun x => ψ (t, x))

private theorem measurable_unitSup (j : ℤ) : Measurable (fun ψ => unitSup ψ j) :=
  measurable_iSup_enorm _ (isCompact_Icc.prod isCompact_Icc)

private theorem summable_weights (a : ℝ) (ha : 0 < a) :
    Summable (fun j : ℤ => Real.exp (-a * |(j : ℝ)|)) := by
  have hn : Summable (fun n : ℕ => Real.exp ((n : ℝ) * (-a))) :=
    Real.summable_exp_nat_mul_iff.mpr (by linarith)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> convert hn using 1 <;> funext n <;>
    simp [Int.cast_natCast, Int.cast_neg, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)), mul_comm]

private theorem lp_const_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ≥0∞} (hX : Measurable X) (A : ℝ≥0∞) (r : ℝ) (hr : 0 < r) :
    (∫⁻ ω, (A * X ω) ^ r ∂P) ^ (1 / r) = A * (∫⁻ ω, X ω ^ r ∂P) ^ (1 / r) := by
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [lintegral_const_mul _ (hX.pow_const r),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / r), ← ENNReal.rpow_mul,
    show r * (1 / r) = 1 by field_simp, ENNReal.rpow_one]

private theorem lp_tsum_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℤ → Ω → ℝ≥0∞) (hX : ∀ j, Measurable (X j)) (r : ℝ) (hr : 1 ≤ r) :
    (∫⁻ ω, (∑' j, X j ω) ^ r ∂P) ^ (1 / r) ≤
      ∑' j, (∫⁻ ω, X j ω ^ r ∂P) ^ (1 / r) := by
  have h := lintegral_tsum_rpow_le P r hr (fun n => X (Equiv.intEquivNat.symm n))
    (fun n => (hX _).aemeasurable)
  have he (f : ℤ → ℝ≥0∞) :
      (∑' n : ℕ, f (Equiv.intEquivNat.symm n)) = ∑' j : ℤ, f j :=
    Equiv.intEquivNat.symm.tsum_eq f
  have hI : (∫⁻ ω, (∑' n : ℕ, X (Equiv.intEquivNat.symm n) ω) ^ r ∂P) =
      ∫⁻ ω, (∑' j : ℤ, X j ω) ^ r ∂P := by
    apply lintegral_congr
    intro ω
    rw [he (fun j => X j ω)]
  have hR := he (fun j => (∫⁻ ω, X j ω ^ r ∂P) ^ (1 / r))
  rw [hI, hR] at h
  exact h

private theorem pathWeight_cover (a : ℝ) (ha : 0 ≤ a) (ψ : C(ℝ × ℝ, ℂ)) :
    pathWeight a ψ ≤ ENNReal.ofReal (Real.exp a) *
      ∑' j : ℤ, ENNReal.ofReal (Real.exp (-a * |(j : ℝ)|)) * unitSup ψ j := by
  apply iSup₂_le
  intro t ht
  apply (ceNorm_le_tsum_unit a ha (fun x => ψ (t, x))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply tsum_le_tsum
  intro j
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply iSup₂_le
  intro x hx
  exact le_iSup_of_le (t, x) (le_iSup (fun _ => ‖ψ (t, x)‖ₑ) ⟨ht, hx⟩)

private theorem weighted_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Ω → C(ℝ × ℝ, ℂ)) (hF : Measurable F) (a r D : ℝ) (ha : 0 < a) (hr : 1 ≤ r)
    (_hD : 0 ≤ D) (hU : ∀ j : ℤ,
      (∫⁻ ω, unitSup (F ω) j ^ r ∂P) ^ (1 / r) ≤ ENNReal.ofReal D) :
    (∫⁻ ω, pathWeight a (F ω) ^ r ∂P) ^ (1 / r) ≤
      ENNReal.ofReal (Real.exp a * D * ∑' j : ℤ, Real.exp (-a * |(j : ℝ)|)) := by
  let X : ℤ → Ω → ℝ≥0∞ := fun j ω =>
    ENNReal.ofReal (Real.exp (-a * |(j : ℝ)|)) * unitSup (F ω) j
  have hX (j : ℤ) : Measurable (X j) :=
    measurable_const.mul ((measurable_unitSup j).comp hF)
  have hS : Measurable (fun ω => ∑' j, X j ω) := Measurable.tsum hX
  have hmono : (∫⁻ ω, pathWeight a (F ω) ^ r ∂P) ^ (1 / r) ≤
      (∫⁻ ω, (ENNReal.ofReal (Real.exp a) * ∑' j, X j ω) ^ r ∂P) ^ (1 / r) := by
    apply ENNReal.rpow_le_rpow _ (by positivity)
    apply lintegral_mono
    intro ω
    exact ENNReal.rpow_le_rpow (pathWeight_cover a ha.le (F ω)) (by linarith)
  apply hmono.trans
  rw [lp_const_mul P hS _ r (by linarith)]
  calc
    _ ≤ ENNReal.ofReal (Real.exp a) * ∑' j : ℤ,
        ENNReal.ofReal (Real.exp (-a * |(j : ℝ)|)) * ENNReal.ofReal D := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (lp_tsum_int P X hX r hr).trans
      apply tsum_le_tsum
      intro j
      change (∫⁻ ω, (ENNReal.ofReal (Real.exp (-a * |(j : ℝ)|)) * unitSup (F ω) j) ^ r
        ∂P) ^ (1 / r) ≤ _
      rw [lp_const_mul P (X := fun ω => unitSup (F ω) j)
        ((measurable_unitSup j).comp hF) _ r (by linarith)]
      exact mul_le_mul_of_nonneg_left (hU j) (by positivity)
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
        (fun j => (Real.exp_pos _).le) (summable_weights a ha)]
      rw [← ENNReal.ofReal_mul (tsum_nonneg (fun j : ℤ => (Real.exp_pos (-a * |(j : ℝ)|)).le)),
        ← ENNReal.ofReal_mul (Real.exp_pos a).le]
      congr 1
      ring

private theorem pathLaw_probability (p L : ℝ) (hp : 1 < p) (hL : 0 < L) :
    IsProbabilityMeasure (shePathLaw p L (gibbs p L)) := by
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  let : IsProbabilityMeasure (gibbs p L) := (gibbs_characterization p L hp hL).1
  let : IsProbabilityMeasure (linLaw L) := by unfold linLaw; infer_instance
  unfold shePathLaw
  infer_instance

private theorem shifted_unit_box (a : ℝ) :
    (fun q : ℝ × ℝ => (q.1 + 0, q.2 + a)) '' (Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1) =
      Icc (0 : ℝ) 4 ×ˢ Icc a (a + 1) := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨by simpa only [add_zero] using hz.1, ?_⟩
    constructor <;> linarith [hz.2.1, hz.2.2]
  · intro hq
    refine ⟨(q.1, q.2 - a), ⟨hq.1, ?_⟩, ?_⟩
    · constructor <;> dsimp <;> linarith [hq.2.1, hq.2.2]
    · simp

private theorem unit_tail (p : ℝ) (hp : 1 < p) :
    ∃ A B c : ℝ, 0 < A ∧ 0 < B ∧ 0 < c ∧ ∀ L : ℝ, 1 ≤ L → ∀ j : ℤ, ∀ lam : ℝ,
      1 ≤ lam → shePathLaw p L (gibbs p L)
        {ψ | ENNReal.ofReal (A * lam ^ (1 / 2 : ℝ)) ≤ unitSup ψ j} ≤
          ENNReal.ofReal (B * Real.exp (-c * lam)) := by
  obtain ⟨C, c, hC, hc, h⟩ := cor_Ltx_bound p hp
  have hlog : 0 ≤ Real.log (14 : ℝ) := Real.log_nonneg (by norm_num)
  let A := C * (Real.log (14 : ℝ) + 1) ^ (1 / 2 : ℝ)
  have hA : 0 < A := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨A, C, c, hA, by linarith, hc, ?_⟩
  intro L hL j lam hlam
  have hLpos : 0 < L := by linarith
  let r := ENNReal.ofReal (A * lam ^ (1 / 2 : ℝ))
  have hs := shePathLaw_iSup_shift p L 0 j hp hLpos
    (fun t ht => gibbs_invariant_she p L t hp hLpos ht) (by norm_num)
    (Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1) (isCompact_Icc.prod isCompact_Icc)
    (fun q hq => ⟨hq.1.1, mem_univ _⟩) r
  rw [shifted_unit_box] at hs
  change shePathLaw p L (gibbs p L) {ψ | r ≤
    ⨆ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (j : ℝ) (j + 1), ‖ψ q‖ₑ} ≤ _
  rw [hs]
  have ht : C * (Real.log (4 + 10 : ℝ) + lam) ^ (1 / 2 : ℝ) ≤ A * lam ^ (1 / 2 : ℝ) := by
    have hb : Real.log (14 : ℝ) + lam ≤ (Real.log (14 : ℝ) + 1) * lam := by nlinarith
    have he := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log (14 : ℝ) + lam) hb
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (by linarith : 0 ≤ Real.log (14 : ℝ) + 1) (by linarith : 0 ≤ lam)] at he
    have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ C by linarith)
    simpa only [A, mul_assoc, show (4 + 10 : ℝ) = 14 by norm_num] using hm
  apply (measure_mono (show {ψ : C(ℝ × ℝ, ℂ) | r ≤
      ⨆ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1, ‖ψ q‖ₑ} ⊆
      {ψ | ENNReal.ofReal (C * (Real.log (4 + 10 : ℝ) + lam) ^ (1 / 2 : ℝ)) ≤
        ⨆ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (-10 : ℝ) 10, ‖ψ q‖ₑ} from ?_)).trans
    (h L hL 4 10 lam (by norm_num) (by norm_num) (by linarith))
  intro ψ hψ
  apply (ENNReal.ofReal_le_ofReal ht).trans (hψ.trans ?_)
  apply iSup₂_le
  intro q hq
  exact le_iSup_of_le q (le_iSup (fun _ => ‖ψ q‖ₑ)
    ⟨hq.1, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩)

private theorem unit_moments (p : ℝ) (hp : 1 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ L : ℝ, 1 ≤ L → ∀ j : ℤ, ∀ r : ℝ, 1 ≤ r →
      (∫⁻ ψ, unitSup ψ j ^ r ∂shePathLaw p L (gibbs p L)) ^ (1 / r) ≤
        ENNReal.ofReal (D * r ^ (1 / 2 : ℝ)) := by
  obtain ⟨A, B, c, hA, hB, hc, ht⟩ := unit_tail p hp
  obtain ⟨D, hD, h⟩ := lintegral_rpow_le_of_tail (1 / 2 : ℝ) B c (by norm_num) hB hc
  refine ⟨D * A, mul_pos hD hA, ?_⟩
  intro L hL j r hr
  let : IsProbabilityMeasure (shePathLaw p L (gibbs p L)) :=
    pathLaw_probability p L hp (by linarith)
  exact h _ _ (fun ψ => unitSup ψ j) (measurable_unitSup j).aemeasurable A hA (ht L hL j) r hr

private theorem continuous_timeSlice_local (t : ℝ) : Continuous (timeSlice t) :=
  ContinuousMap.continuous_precomp ⟨fun x : ℝ => (t, x), by fun_prop⟩

/-- The uniform first moments in the proof of Lemma 3.14 (tex L1054–1060), for all real `L ≥ 1`
(the dyadic `L < 10` by `cor_Ltx_bound`, Deviation 21). -/
theorem uniform_first_moments (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∫⁻ φ, ceNorm θ ⇑φ ∂gibbs p L ≤ ENNReal.ofReal C := by
  obtain ⟨D, hD, hU⟩ := unit_moments p hp
  refine ⟨Real.exp θ * D * ∑' j : ℤ, Real.exp (-θ * |(j : ℝ)|), ?_⟩
  intro L hL
  have hLp : 0 < L := by linarith
  let : IsProbabilityMeasure (gibbs p L) := (gibbs_characterization p L hp hLp).1
  let P := shePathLaw p L (gibbs p L)
  have hmap : P.map (timeSlice 0) = gibbs p L :=
    (map_timeSlice_shePathLaw p L 0 hp hLp (by norm_num) (gibbs p L)).trans
      (gibbs_invariant_she p L 0 hp hLp (by norm_num)).def
  have hW := weighted_moment P id measurable_id θ 1 D hθ le_rfl hD.le
    (fun j => by simpa only [P, id_eq, Real.one_rpow, mul_one] using hU L hL j 1 le_rfl)
  simp only [one_div, inv_one, ENNReal.rpow_one] at hW
  calc
    _ = ∫⁻ ψ, ceNorm θ (timeSlice 0 ψ) ∂P := by
      conv_lhs => rw [← hmap]
      exact lintegral_map (measurable_ceNorm θ) (continuous_timeSlice_local 0).measurable
    _ ≤ ∫⁻ ψ, pathWeight θ ψ ∂P := by
      apply lintegral_mono
      intro ψ
      exact le_iSup_of_le 0 (le_iSup (fun _ => ceNorm θ (fun x => ψ (0, x)))
        (by constructor <;> norm_num))
    _ ≤ _ := hW

/-- `measure:lem-Wasserstein#moment-A` (tex L1143–1149): `𝔼[‖ψ_M‖^p_{L^∞_t CE^{θ/p}([0,4]×ℝ)}] ≤ C`
uniformly in `M ≥ 1`. -/
theorem moment_A (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L →
      ∫⁻ ψ, (⨆ t ∈ Set.Icc (0 : ℝ) 4, ceNorm (θ / p) (fun x ↦ ψ (t, x))) ^ p
        ∂shePathLaw p L (gibbs p L) ≤ ENNReal.ofReal C := by
  obtain ⟨D, hD, hU⟩ := unit_moments p hp
  let a := θ / p
  let E := Real.exp a * (D * p ^ (1 / 2 : ℝ)) * ∑' j : ℤ, Real.exp (-a * |(j : ℝ)|)
  refine ⟨E ^ p, ?_⟩
  intro L hL
  have ha : 0 < a := div_pos hθ (by linarith)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have h := weighted_moment (shePathLaw p L (gibbs p L)) id measurable_id a p
    (D * p ^ (1 / 2 : ℝ)) ha hp.le (by positivity) (hU L hL · p hp.le)
  have hh := ENNReal.rpow_le_rpow h (by linarith : 0 ≤ p)
  rw [← ENNReal.rpow_mul, show (1 / p) * p = 1 by field_simp, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hE (by linarith : 0 ≤ p)] at hh
  exact hh

private theorem point_weight_le (a : ℝ) (ψ : C(ℝ × ℝ, ℂ)) (t x : ℝ) (ht : t ∈ Icc 0 4) :
    ‖ψ (t, x)‖ₑ * ENNReal.ofReal (Real.exp (-a * |x|)) ≤ pathWeight a ψ :=
  le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun x =>
    ‖ψ (t, x)‖ₑ * ENNReal.ofReal (Real.exp (-a * |x|))) x))

private theorem pathWeight_sub_le (a : ℝ) (ψ φ : C(ℝ × ℝ, ℂ)) :
    pathWeight a (ψ - φ) ≤ pathWeight a ψ + pathWeight a φ := by
  apply iSup₂_le
  intro t ht
  apply iSup_le
  intro x
  change ‖ψ (t, x) - φ (t, x)‖ₑ * ENNReal.ofReal (Real.exp (-a * |x|)) ≤ _
  calc
    _ ≤ (‖ψ (t, x)‖ₑ + ‖φ (t, x)‖ₑ) * ENNReal.ofReal (Real.exp (-a * |x|)) :=
      mul_le_mul_of_nonneg_right enorm_sub_le (by positivity)
    _ = _ := add_mul _ _ _
    _ ≤ _ := add_le_add (point_weight_le a ψ t x ht) (point_weight_le a φ t x ht)

private theorem pathWeight_split (a R : ℝ) (ha : 0 < a) (ψ : C(ℝ × ℝ, ℂ)) :
    pathWeight a ψ ≤ (⨆ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (-R) R, ‖ψ q‖ₑ) +
      ENNReal.ofReal (Real.exp (-(a / 2) * R)) * pathWeight (a / 2) ψ := by
  apply iSup₂_le
  intro t ht
  apply iSup_le
  intro x
  change ‖ψ (t, x)‖ₑ * ENNReal.ofReal (Real.exp (-a * |x|)) ≤ _
  by_cases hx : |x| ≤ R
  · have hw : ENNReal.ofReal (Real.exp (-a * |x|)) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x]))
    have hn : ‖ψ (t, x)‖ₑ ≤ ⨆ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (-R) R, ‖ψ q‖ₑ :=
      le_iSup_of_le (t, x) (le_iSup (fun _ => ‖ψ (t, x)‖ₑ) ⟨ht, abs_le.mp hx⟩)
    exact (mul_le_of_le_one_right (by positivity) hw).trans (hn.trans (le_add_right le_rfl))
  · have hw : Real.exp (-a * |x|) ≤ Real.exp (-(a / 2) * R) *
        Real.exp (-(a / 2) * |x|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [lt_of_not_ge hx]
    have hb : ‖ψ (t, x)‖ₑ * ENNReal.ofReal (Real.exp (-a * |x|)) ≤
        ENNReal.ofReal (Real.exp (-(a / 2) * R)) * pathWeight (a / 2) ψ := by
      calc
        _ ≤ ‖ψ (t, x)‖ₑ * ENNReal.ofReal
            (Real.exp (-(a / 2) * R) * Real.exp (-(a / 2) * |x|)) := by gcongr
        _ = ENNReal.ofReal (Real.exp (-(a / 2) * R)) *
            (‖ψ (t, x)‖ₑ * ENNReal.ofReal (Real.exp (-(a / 2) * |x|))) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left (point_weight_le (a / 2) ψ t x ht) (by positivity)
    exact hb.trans (le_add_left le_rfl)

private theorem measurable_linearObject_ambient {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M : ℝ) (hM : 0 < M) : Measurable (linearObject M W) :=
  (hW.measurable_linearObject M hM).1.mono (hW.windowSigma_le (Ioi 0)) le_rfl

private theorem linear_weighted_mean (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ), IsIsonormalPair P W → ∀ M : ℝ, 1 ≤ M →
      ∫⁻ ω, pathWeight a (linearObject M W ω) ∂P ≤ ENNReal.ofReal B := by
  obtain ⟨D, hU⟩ := local_OU_supremum
  let E := Real.exp a * max D 1 * ∑' j : ℤ, Real.exp (-a * |(j : ℝ)|)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨E + 1, by linarith, ?_⟩
  intro Ω mΩ P W hW M hM
  have hD : 0 ≤ max D 1 := le_trans (by norm_num) (le_max_right D 1)
  have h := weighted_moment P (linearObject M W)
    (measurable_linearObject_ambient hW M (by linarith)) a 1 (max D 1) ha le_rfl hD
    (fun j => by
      simpa only [unitSup, one_div, inv_one, ENNReal.rpow_one] using
        (hU P W hW M hM j).trans (ENNReal.ofReal_le_ofReal (le_max_left D 1)))
  simp only [one_div, inv_one, ENNReal.rpow_one] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (by dsimp [E]; linarith))

private theorem difference_weighted_mean (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ K L : ℝ, 1 ≤ K → 1 ≤ L →
      ∫⁻ ω, pathWeight a (linearObject K stdNoise ω - linearObject L stdNoise ω) ∂noiseP ≤
        ENNReal.ofReal B := by
  obtain ⟨B, hB, h⟩ := linear_weighted_mean a ha
  refine ⟨2 * B, by positivity, ?_⟩
  intro K L hK hL
  have hmK := (measurable_iSup_ceNorm_slice a 4).comp
    (measurable_linearObject_ambient isIsonormalPair_stdNoise K (by linarith))
  calc
    _ ≤ ∫⁻ ω, pathWeight a (linearObject K stdNoise ω) +
        pathWeight a (linearObject L stdNoise ω) ∂noiseP :=
      lintegral_mono fun ω => pathWeight_sub_le a _ _
    _ = _ := lintegral_add_left hmK _
    _ ≤ ENNReal.ofReal B + ENNReal.ofReal B :=
      add_le_add (h noiseP stdNoise isIsonormalPair_stdNoise K hK)
        (h noiseP stdNoise isIsonormalPair_stdNoise L hL)
    _ = _ := by rw [← ENNReal.ofReal_add hB.le hB.le]; congr 1; ring

private theorem polynomial_gaussian_bound (A c L : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hL : 0 ≤ L) :
    A * (1 + L) ^ A * Real.exp (-c * L ^ 2) ≤
      (A * Real.exp ((A + 1) ^ 2 / (4 * c))) * Real.exp (-L) := by
  have hp : (1 + L) ^ A ≤ Real.exp (L * A) := by
    have hbase : 1 + L ≤ Real.exp L := by simpa only [add_comm] using Real.add_one_le_exp L
    have h := Real.rpow_le_rpow (by linarith : 0 ≤ 1 + L) hbase hA.le
    rwa [← Real.exp_mul] at h
  have hq : L * A - c * L ^ 2 + L ≤ (A + 1) ^ 2 / (4 * c) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * c)).mpr
    nlinarith [sq_nonneg (2 * c * L - (A + 1))]
  have he : Real.exp (L * A) * Real.exp (-c * L ^ 2) ≤
      Real.exp ((A + 1) ^ 2 / (4 * c)) * Real.exp (-L) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ = A * ((1 + L) ^ A * Real.exp (-c * L ^ 2)) := by ring
    _ ≤ A * (Real.exp (L * A) * Real.exp (-c * L ^ 2)) := by gcongr
    _ ≤ A * (Real.exp ((A + 1) ^ 2 / (4 * c)) * Real.exp (-L)) :=
      mul_le_mul_of_nonneg_left he hA.le
    _ = _ := by ring

private theorem split_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Ω → C(ℝ × ℝ, ℂ)) (hF : Measurable F) (a R : ℝ) (ha : 0 < a) :
    ∫⁻ ω, pathWeight a (F ω) ∂P ≤
      (∫⁻ ω, ⨆ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (-R) R, ‖F ω q‖ₑ ∂P) +
        ENNReal.ofReal (Real.exp (-(a / 2) * R)) * ∫⁻ ω, pathWeight (a / 2) (F ω) ∂P := by
  have hb : Measurable (fun ω => ⨆ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (-R) R, ‖F ω q‖ₑ) :=
    (measurable_iSup_enorm _ (isCompact_Icc.prod isCompact_Icc)).comp hF
  have hw : Measurable (fun ω => pathWeight (a / 2) (F ω)) :=
    (measurable_iSup_ceNorm_slice (a / 2) 4).comp hF
  calc
    _ ≤ ∫⁻ ω, (⨆ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (-R) R, ‖F ω q‖ₑ) +
        ENNReal.ofReal (Real.exp (-(a / 2) * R)) * pathWeight (a / 2) (F ω) ∂P :=
      lintegral_mono fun ω => pathWeight_split a R ha (F ω)
    _ = _ := by rw [lintegral_add_left hb, lintegral_const_mul _ hw]

/-- The weighted noise term `B` in the proof of Lemma 3.14 (tex L1184–1185): `𝔼 B ≤ Ce^{-cL}`,
`B = ‖z_K - z_L‖_{L^∞_t CE^θ([0,4]×ℝ)}`, uniformly in `K ≥ L ≥ 1`. -/
theorem weighted_noise_B (θ : ℝ) (hθ : 0 < θ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ K L : ℝ, 1 ≤ L → L ≤ K →
      ∫⁻ ω, ⨆ t ∈ Set.Icc (0 : ℝ) 4, ceNorm θ (fun x ↦
          linearObject K stdNoise ω (t, x) - linearObject L stdNoise ω (t, x)) ∂noiseP ≤
        ENNReal.ofReal (C * Real.exp (-c * L)) := by
  obtain ⟨D, hD, hfull⟩ := difference_weighted_mean θ hθ
  obtain ⟨B, hB, hhalf⟩ := difference_weighted_mean (θ / 2) (by positivity)
  obtain ⟨A₀, c₀, hA₀, hc₀, hi⟩ := interior_noise_decay
  let A := A₀ * Real.exp ((A₀ + 1) ^ 2 / (4 * c₀))
  have hA : 0 < A := mul_pos hA₀ (Real.exp_pos _)
  let α := θ * Real.pi / 4
  have hα : 0 < α := by dsimp [α]; positivity
  let c := min 1 α
  have hc : 0 < c := lt_min (by norm_num) hα
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcα : c ≤ α := min_le_right _ _
  let C := max (A + B) (D * Real.exp (c * 10))
  have hC : 0 < C := lt_of_lt_of_le (add_pos hA hB) (le_max_left _ _)
  refine ⟨C, c, hC, hc, ?_⟩
  intro K L hL hKL
  have hK : 1 ≤ K := hL.trans hKL
  have hL0 : 0 ≤ L := by linarith
  change (∫⁻ ω, pathWeight θ (linearObject K stdNoise ω - linearObject L stdNoise ω)
    ∂noiseP) ≤ _
  by_cases hten : 10 ≤ L
  · have hF : Measurable (fun ω => linearObject K stdNoise ω - linearObject L stdNoise ω) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro q
      change Measurable (fun ω => linearObject K stdNoise ω q - linearObject L stdNoise ω q)
      exact ((ContinuousMap.measurable_eval q).comp
        (measurable_linearObject_ambient isIsonormalPair_stdNoise K (by linarith))).sub
        ((ContinuousMap.measurable_eval q).comp
          (measurable_linearObject_ambient isIsonormalPair_stdNoise L (by linarith)))
    have hs := split_mean noiseP (fun ω => linearObject K stdNoise ω - linearObject L stdNoise ω)
      hF θ (Real.pi * L / 2) hθ
    have hI := hi noiseP stdNoise isIsonormalPair_stdNoise K L hten hKL
    have hH := hhalf K L hK hL
    have he1 : Real.exp (-L) ≤ Real.exp (-c * L) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hc1 hL0])
    have he2 : Real.exp (-(θ / 2) * (Real.pi * L / 2)) ≤ Real.exp (-c * L) := by
      rw [show -(θ / 2) * (Real.pi * L / 2) = -α * L by dsimp [α]; ring]
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right hcα hL0]
    have hpoly : A₀ * (1 + L) ^ A₀ * Real.exp (-c₀ * L ^ 2) ≤ A * Real.exp (-c * L) :=
      (polynomial_gaussian_bound A₀ c₀ L hA₀ hc₀ hL0).trans
        (mul_le_mul_of_nonneg_left he1 hA.le)
    apply hs.trans
    calc
      _ ≤ ENNReal.ofReal (A₀ * (1 + L) ^ A₀ * Real.exp (-c₀ * L ^ 2)) +
          ENNReal.ofReal (Real.exp (-(θ / 2) * (Real.pi * L / 2))) * ENNReal.ofReal B :=
        add_le_add hI (mul_le_mul_of_nonneg_left hH (by positivity))
      _ = ENNReal.ofReal (A₀ * (1 + L) ^ A₀ * Real.exp (-c₀ * L ^ 2) +
          Real.exp (-(θ / 2) * (Real.pi * L / 2)) * B) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ A * Real.exp (-c * L) + B * Real.exp (-c * L) :=
            add_le_add hpoly (by simpa only [mul_comm] using
              mul_le_mul_of_nonneg_right he2 hB.le)
          _ = (A + B) * Real.exp (-c * L) := by ring
          _ ≤ C * Real.exp (-c * L) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have he : 1 ≤ Real.exp (c * 10) * Real.exp (-c * L) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [lt_of_not_ge hten]
    have hb : D ≤ C * Real.exp (-c * L) := by
      calc
        D = D * 1 := by ring
        _ ≤ D * (Real.exp (c * 10) * Real.exp (-c * L)) :=
          mul_le_mul_of_nonneg_left he hD.le
        _ = (D * Real.exp (c * 10)) * Real.exp (-c * L) := by ring
        _ ≤ C * Real.exp (-c * L) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    exact (hfull K L hK hL).trans (ENNReal.ofReal_le_ofReal hb)

end InfiniteVolume.Coupling
