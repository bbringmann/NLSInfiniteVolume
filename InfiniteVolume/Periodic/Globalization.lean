module

public import InfiniteVolume.Periodic.Galerkin
public import InfiniteVolume.Periodic.Fourier
public import InfiniteVolume.Periodic.Sobolev
public import InfiniteVolume.Periodic.LocalTheory
public import InfiniteVolume.Frozen.Defs.Gibbs
import InfiniteVolume.Periodic.TruncatedGibbs
import InfiniteVolume.Periodic.Continuation
import InfiniteVolume.Periodic.GalerkinConvergence
import InfiniteVolume.Probability.RandomBlocks
import InfiniteVolume.GFF.Coefficients
import InfiniteVolume.Gibbs.Characterization
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Globalization

Bourgain's globalization: Proposition 8.1 and Corollary 8.2 of
`docs/notes/periodic-flow-strichartz.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- The `k`-th Fourier coefficient of the Galerkin solution `Ψ^N_t(P_N φ)` for data
`φ ∈ C(ℝ, ℂ)` (continuous in `φ`; Corollary 8.2). -/
noncomputable def galCoeff (p L N t : ℝ) (φ : C(ℝ, ℂ)) (k : ℤ) : ℂ :=
  galExt L N (galFlow p L N t (toGal L N (coeffVec L φ))) k

/-- The coefficients `\widehat{U(φ)(t)}(k/L)` of the strong solution, realized as the limit of
the Galerkin coefficients along dyadic `N` where it exists, `0` elsewhere (Corollary 8.2:
Borel, and equal to the strong solution's coefficients on `A_glob`). -/
noncomputable def solCoeff (p L t : ℝ) (φ : C(ℝ, ℂ)) (k : ℤ) : ℂ :=
  {φ' : C(ℝ, ℂ) | ∃ c, Tendsto (fun m : ℕ ↦ galCoeff p L (2 ^ m) t φ' k) atTop (𝓝 c)}.indicator
    (fun φ' ↦ limUnder atTop fun m : ℕ ↦ galCoeff p L (2 ^ m) t φ' k) φ

/-- `φ ∈ A_glob`-type data: periodic, in `H^σ`, with a global strong solution (Corollary 8.2). -/
def HasGlobalSol (p L : ℝ) (φ : C(ℝ, ℂ)) : Prop :=
  Function.Periodic φ (2 * Real.pi * L) ∧ sobolevNorm L sigma φ < ⊤ ∧
    ∃ u w, IsStrongSol p L Set.univ Set.univ 0 (toHsig L φ) u w

/-- The Galerkin coefficient limit is Borel for every initial datum. -/
theorem measurable_solCoeff (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (t : ℝ) (k : ℤ) :
    Measurable fun φ : C(ℝ, ℂ) ↦ solCoeff p L t φ k := by
  classical
  let S : Set C(ℝ, ℂ) := {φ | ∃ c,
    Tendsto (fun m : ℕ ↦ galCoeff p L (2 ^ m) t φ k) atTop (𝓝 c)}
  have hc (m : ℕ) : Continuous fun φ : C(ℝ, ℂ) ↦ galCoeff p L (2 ^ m) t φ k := by
    have hflow : Continuous fun φ : C(ℝ, ℂ) ↦
        galFlow p L (2 ^ m) t (toGal L (2 ^ m) (coeffVec L φ)) :=
      (map_galFlow_truncGibbs p hp L hL (2 ^ m) t).1
    have heval : Continuous fun a : GalSpace L (2 ^ m) ↦ galExt L (2 ^ m) a k := by
      by_cases hk : k ∈ modes L (2 ^ m)
      · let q : modes L (2 ^ m) := ⟨k, hk⟩
        simpa [galExt, hk, q] using
          (continuous_apply q : Continuous fun a : GalSpace L (2 ^ m) ↦ a q)
      · simpa [galExt, hk] using (continuous_const :
          Continuous fun _ : GalSpace L (2 ^ m) ↦ (0 : ℂ))
    exact heval.comp hflow
  have hS : MeasurableSet S := by
    have hsm (m : ℕ) : StronglyMeasurable
        (fun φ : C(ℝ, ℂ) ↦ galCoeff p L (2 ^ m) t φ k) :=
      (hc m).stronglyMeasurable
    change MeasurableSet {φ : C(ℝ, ℂ) | ∃ c,
      Tendsto (fun m : ℕ ↦ galCoeff p L (2 ^ m) t φ k) atTop (𝓝 c)}
    exact StronglyMeasurable.measurableSet_exists_tendsto hsm
  let modified : ℕ → C(ℝ, ℂ) → ℂ := fun m φ ↦
    if φ ∈ S then galCoeff p L (2 ^ m) t φ k else 0
  have hm (m : ℕ) : Measurable (modified m) := by
    change Measurable (fun φ : C(ℝ, ℂ) ↦
      if φ ∈ S then galCoeff p L (2 ^ m) t φ k else 0)
    exact Measurable.ite hS (hc m).measurable measurable_const
  have hpnt (φ : C(ℝ, ℂ)) :
      Tendsto (fun m ↦ modified m φ) atTop (𝓝 (solCoeff p L t φ k)) := by
    by_cases hφ : φ ∈ S
    · obtain ⟨c, hc⟩ := hφ
      have hmem : φ ∈ S := ⟨c, hc⟩
      have hlim : limUnder atTop (fun m : ℕ ↦ galCoeff p L (2 ^ m) t φ k) = c :=
        hc.limUnder_eq
      have hvalue : solCoeff p L t φ k = c := by
        simp [solCoeff, Set.indicator, S, hmem, hlim]
      simpa [modified, hmem, hvalue] using hc
    · change ¬ ∃ c, Tendsto (fun m : ℕ ↦ galCoeff p L (2 ^ m) t φ k) atTop (𝓝 c) at hφ
      have hvalue : solCoeff p L t φ k = 0 := by
        simp [solCoeff, Set.indicator, hφ]
      rw [hvalue]
      change Tendsto (fun m : ℕ ↦
        if φ ∈ S then galCoeff p L (2 ^ m) t φ k else 0) atTop (𝓝 0)
      simp [S, hφ]
  have hpointwise : Tendsto modified atTop (𝓝 (solCoeff p L t · k)) :=
    tendsto_pi_nhds.2 hpnt
  change Measurable (solCoeff p L t · k)
  exact measurable_of_tendsto_metrizable (β := ℂ) hm hpointwise

private theorem galExt_memℓp_aux (L N : ℝ) (a : GalSpace L N) :
    Memℓp (fun j : ℤ ↦ ((jp ((j : ℝ) / L) ^ sigma : ℝ) : ℂ) * galExt L N a j) 2 := by
  classical
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
  have hs : Summable (fun j : ℤ ↦
      ‖((jp ((j : ℝ) / L) ^ sigma : ℝ) : ℂ) * galExt L N a j‖ ^ 2) := by
    apply summable_of_ne_finset_zero (s := modes L N)
    intro j hj
    simp [galExt, hj]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs

private theorem hcoeff_ofGal_aux (L N : ℝ) (a : GalSpace L N) (k : ℤ) :
    hcoeff L (ofGal L N a) k = galExt L N a k := by
  change hcoeff L (ofCoeff L (galExt L N a)) k = galExt L N a k
  exact hcoeff_ofCoeff L (galExt L N a) (galExt_memℓp_aux L N a) k

private noncomputable def galNormSq_aux (L N : ℝ) (a : GalSpace L N) : ℝ :=
  ∑ k ∈ modes L N, jp ((k : ℝ) / L) ^ (2 * sigma) * ‖galExt L N a k‖ ^ 2

private theorem ofGal_norm_sq_aux (L N : ℝ) (a : GalSpace L N) :
    ‖ofGal L N a‖ ^ 2 = galNormSq_aux L N a := by
  classical
  calc
    ‖ofGal L N a‖ ^ 2 =
        ∑' k : ℤ, jp ((k : ℝ) / L) ^ (2 * sigma) * ‖hcoeff L (ofGal L N a) k‖ ^ 2 :=
      norm_sq_eq_tsum L (ofGal L N a)
    _ = ∑' k : ℤ, jp ((k : ℝ) / L) ^ (2 * sigma) * ‖galExt L N a k‖ ^ 2 := by
      apply tsum_congr
      intro k
      rw [hcoeff_ofGal_aux]
    _ = galNormSq_aux L N a := by
      rw [galNormSq_aux, tsum_eq_sum]
      intro k hk
      simp [galExt, hk]

private theorem continuous_galNormSq_aux (L N : ℝ) :
    Continuous (fun a : GalSpace L N ↦ galNormSq_aux L N a) := by
  apply continuous_finsetSum (modes L N)
  intro k hk
  have heval : Continuous fun a : GalSpace L N ↦ galExt L N a k := by
    by_cases h : k ∈ modes L N
    · let q : modes L N := ⟨k, h⟩
      simpa [galExt, h, q] using (continuous_apply q :
        Continuous fun a : GalSpace L N ↦ a q)
    · simpa [galExt, h] using (continuous_const :
        Continuous fun _ : GalSpace L N ↦ (0 : ℂ))
  exact continuous_const.mul ((continuous_norm.comp heval).pow 2)

private theorem continuous_ofGal_norm_aux (L N : ℝ) :
    Continuous (fun a : GalSpace L N ↦ ‖ofGal L N a‖) := by
  have hEq : (fun a : GalSpace L N ↦ ‖ofGal L N a‖) =
      fun a ↦ Real.sqrt (galNormSq_aux L N a) := by
    funext a
    rw [← ofGal_norm_sq_aux L N a]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hEq]
  exact Real.continuous_sqrt.comp (continuous_galNormSq_aux L N)

private theorem continuous_ofGal_enorm_aux (L N : ℝ) :
    Continuous (fun a : GalSpace L N ↦ ‖ofGal L N a‖ₑ) := by
  have heq : (fun a : GalSpace L N ↦ ‖ofGal L N a‖ₑ) =
      fun a ↦ ENNReal.ofReal (‖ofGal L N a‖) := by
    funext a
    rw [enorm_eq_nnnorm, ENNReal.coe_nnreal_eq]
    rfl
  rw [heq]
  exact ENNReal.continuous_ofReal.comp (continuous_ofGal_norm_aux L N)

private theorem sobolevNorm_proj_lt_top_aux (L N : ℝ) (hL : 0 < L)
    (φ : C(ℝ, ℂ)) : sobolevNorm L sigma (proj L N φ) < ⊤ := by
  classical
  have hsupp : ∀ k ∉ modes L N,
      ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) *
        ‖coeff L k (proj L N φ)‖ₑ ^ 2 = 0 := by
    intro k hk
    have he : coeff L k (proj L N φ) = 0 := by
      simpa [proj, hk] using
        (coeff_synthB L hL (modes L N) (fun j ↦ coeff L j φ) k)
    simp [he]
  unfold sobolevNorm
  rw [tsum_eq_sum (s := modes L N) hsupp]
  apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
  apply ne_of_lt
  rw [ENNReal.sum_lt_top]
  intro k hk
  finiteness

private theorem ofGal_toGal_eq_toHsig_proj_aux (L N : ℝ) (hL : 0 < L)
    (φ : C(ℝ, ℂ)) :
    ofGal L N (toGal L N (coeffVec L φ)) = toHsig L (proj L N φ) := by
  apply hsig_ext L
  intro k
  have hspec := toHsig_spec L (proj L N φ) (sobolevNorm_proj_lt_top_aux L N hL φ)
  rw [hcoeff_ofGal_aux, hspec.1]
  have hproj : coeff L k (proj L N φ) =
      if k ∈ modes L N then coeff L k φ else 0 := by
    simpa [proj] using (coeff_synthB L hL (modes L N) (fun j ↦ coeff L j φ) k)
  rw [hproj]
  simp [galExt, toGal, coeffVec]

private theorem ofGal_toGal_enorm_eq_proj_aux (L N : ℝ) (hL : 0 < L)
    (φ : C(ℝ, ℂ)) :
    ‖ofGal L N (toGal L N (coeffVec L φ))‖ₑ = sobolevNorm L sigma (proj L N φ) := by
  rw [ofGal_toGal_eq_toHsig_proj_aux L N hL φ]
  exact (toHsig_spec L (proj L N φ) (sobolevNorm_proj_lt_top_aux L N hL φ)).2

private noncomputable def goodGridSet_aux (p L N δ K : ℝ) (J : ℕ) : Set C(ℝ, ℂ) :=
  {φ | ∀ j : ℤ, j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) →
    ‖ofGal L N (galFlow p L N (j * δ) (toGal L N (coeffVec L φ)))‖ₑ ≤ ENNReal.ofReal K}

private noncomputable def badGridEvent_aux (p L N δ K : ℝ) (j : ℤ) : Set C(ℝ, ℂ) :=
  {φ | ENNReal.ofReal K <
    ‖ofGal L N (galFlow p L N (j * δ) (toGal L N (coeffVec L φ)))‖ₑ}

private theorem compl_goodGridSet_aux (p L N δ K : ℝ) (J : ℕ) :
    (goodGridSet_aux p L N δ K J)ᶜ =
      ⋃ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), badGridEvent_aux p L N δ K j := by
  ext φ
  simp [goodGridSet_aux, badGridEvent_aux]; aesop

private theorem measurableSet_periodic_aux (T : ℝ) :
    MeasurableSet {φ : C(ℝ, ℂ) | Function.Periodic φ T} := by
  have hc : IsClosed {φ : C(ℝ, ℂ) | Function.Periodic φ T} := by
    simpa only [Function.Periodic, Set.ofPred_forall] using
      (isClosed_iInter fun x : ℝ ↦
        isClosed_eq (continuous_eval_const (x + T)) (continuous_eval_const x))
  exact hc.measurableSet

private theorem ofGal_enorm_le_ofReal_aux {L N : ℝ} {a : GalSpace L N} {K : ℝ}
    (hK : 0 ≤ K) (h : ‖ofGal L N a‖ₑ ≤ ENNReal.ofReal K) : ‖ofGal L N a‖ ≤ K := by
  apply (ENNReal.ofReal_le_ofReal_iff hK).mp
  simpa only [← ofReal_norm] using h

private theorem tendsto_pow8_exp_neg_sq_aux :
    Tendsto (fun K : ℝ ↦ K ^ 8 * Real.exp (-(K ^ 2 / 4))) atTop (𝓝 0) := by
  have hsq : Tendsto (fun K : ℝ ↦ K ^ 2) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop (max 0 b + 1)] with K hK
    have hmax : max 0 b ≤ K := by linarith
    have hK0 : 0 ≤ K := le_trans (le_max_left _ _) hmax
    by_cases hb : 0 ≤ b
    · have hKb : b + 1 ≤ K := by simpa [max_eq_right hb] using hK
      nlinarith [sq_nonneg (K - 1)]
    · nlinarith [sq_nonneg K]
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4 : ℕ) : ℝ) (1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hbase' : Tendsto (fun x : ℝ ↦ x ^ 4 * Real.exp (-(1 / 4 : ℝ) * x))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using hbase
  have h := hbase'.comp hsq
  have hEq : (fun K : ℝ ↦ K ^ 8 * Real.exp (-(K ^ 2 / 4))) =
      fun K ↦ (K ^ 2) ^ 4 * Real.exp (-(1 / 4 : ℝ) * K ^ 2) := by
    funext K
    congr 1
    · exact pow_mul K 2 4
    · congr 1; ring
  rw [hEq]
  exact h

private theorem measurableSet_goodGridSet_aux (p : ℝ) (hp3 : 3 ≤ p) (L : ℝ)
    (hL : 0 < L) (N δ K : ℝ) (J : ℕ) : MeasurableSet (goodGridSet_aux p L N δ K J) := by
  classical
  have heq : goodGridSet_aux p L N δ K J = ⋂ j : ℤ,
      {φ | j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) →
        ‖ofGal L N (galFlow p L N (j * δ) (toGal L N (coeffVec L φ)))‖ₑ ≤ ENNReal.ofReal K} := by
    ext φ
    simp [goodGridSet_aux]
  rw [heq]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ)
  · have hm : Continuous fun φ : C(ℝ, ℂ) ↦
        ‖ofGal L N (galFlow p L N (j * δ) (toGal L N (coeffVec L φ)))‖ₑ :=
      (continuous_ofGal_enorm_aux L N).comp
        (map_galFlow_truncGibbs p hp3 L hL N (j * δ)).1
    have hset : MeasurableSet {φ : C(ℝ, ℂ) |
        ‖ofGal L N (galFlow p L N (j * δ) (toGal L N (coeffVec L φ)))‖ₑ ≤ ENNReal.ofReal K} :=
      (isClosed_Iic.preimage hm).measurableSet
    simpa [hj] using hset
  · simp [hj]

private theorem gibbsPotential_nonneg_global_aux (p L : ℝ) (hp : 1 < p) (hL : 0 < L)
    (φ : C(ℝ, ℂ)) : 0 ≤ gibbsPotential p L φ := by
  unfold gibbsPotential
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by positivity : 0 ≤ 2 * Real.pi * L)
  intro x _
  exact Real.rpow_nonneg (norm_nonneg _) _

private theorem truncGibbs_le_gff_aux (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (s : Set C(ℝ, ℂ)) :
    truncGibbs p L N s ≤ ENNReal.ofReal (galZ p L N)⁻¹ * gff L s := by
  have := isProbabilityMeasure_gff L hL
  obtain ⟨hZ, _⟩ := galZ_pos p hp L hL N
  rw [truncGibbs, withDensity_apply']
  calc
    _ ≤ ∫⁻ φ in s, ENNReal.ofReal (galZ p L N)⁻¹ ∂gff L := by
      apply lintegral_mono
      intro φ
      change ENNReal.ofReal ((galZ p L N)⁻¹ *
        Real.exp (-gibbsPotential p L (proj L N φ))) ≤ _
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), ENNReal.ofReal_inv_of_pos hZ]
      apply mul_le_of_le_one_right (by positivity)
      apply ENNReal.ofReal_le_one.mpr
      apply Real.exp_le_one_iff.mpr
      linarith [gibbsPotential_nonneg_global_aux p L hp hL (proj L N φ)]
    _ = _ := by rw [setLIntegral_const]

private theorem truncGibbs_flow_bad_le_aux (p : ℝ) (hp3 : 3 ≤ p) (L : ℝ)
    (hL : 0 < L) (N t K : ℝ) :
    truncGibbs p L N
        {φ | ENNReal.ofReal K <
          ‖ofGal L N (galFlow p L N t (toGal L N (coeffVec L φ)))‖ₑ} ≤
      ENNReal.ofReal (galZ p L N)⁻¹ *
        gff L {φ | ENNReal.ofReal K < sobolevNorm L sigma (proj L N φ)} := by
  let f₀ : C(ℝ, ℂ) → GalSpace L N := fun φ ↦ toGal L N (coeffVec L φ)
  let fₜ : C(ℝ, ℂ) → GalSpace L N := fun φ ↦ galFlow p L N t (f₀ φ)
  let B : Set (GalSpace L N) := {a | ENNReal.ofReal K < ‖ofGal L N a‖ₑ}
  have hf₀ : Continuous f₀ := by
    change Continuous fun φ : C(ℝ, ℂ) ↦ fun k : modes L N ↦ coeff L k φ
    exact continuous_pi fun k ↦ continuous_coeff L k
  have hfₜ : Continuous fₜ := (map_galFlow_truncGibbs p hp3 L hL N t).1
  have hnorm := continuous_ofGal_enorm_aux L N
  have hB : MeasurableSet B := (isOpen_Ioi.preimage hnorm).measurableSet
  have hmap : (truncGibbs p L N).map fₜ = (truncGibbs p L N).map f₀ := by
    exact (map_galFlow_truncGibbs p hp3 L hL N t).2 |>.trans
      (map_toGal_truncGibbs p (by linarith) L hL N).symm
  have hmapB : truncGibbs p L N (fₜ ⁻¹' B) = truncGibbs p L N (f₀ ⁻¹' B) := by
    have h := congrArg (fun μ : Measure (GalSpace L N) ↦ μ B) hmap
    rw [Measure.map_apply hfₜ.measurable hB, Measure.map_apply hf₀.measurable hB] at h
    exact h
  have hset : f₀ ⁻¹' B =
      {φ | ENNReal.ofReal K < sobolevNorm L sigma (proj L N φ)} := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B]
    rw [ofGal_toGal_enorm_eq_proj_aux L N hL φ]
  calc
    _ = truncGibbs p L N (fₜ ⁻¹' B) := by rfl
    _ = truncGibbs p L N (f₀ ⁻¹' B) := hmapB
    _ ≤ ENNReal.ofReal (galZ p L N)⁻¹ * gff L (f₀ ⁻¹' B) :=
      truncGibbs_le_gff_aux p (by linarith) L hL N _
    _ = _ := by rw [hset]

private theorem gibbs_badGrid_le_aux (p : ℝ) (hp3 : 3 ≤ p) (L : ℝ) (hL : 0 < L)
    (m : ℕ) (δ K Ctail : ℝ) (j : ℤ)
    (hZlower : gibbsZ p L / 2 ≤ galZ p L (2 ^ m))
    (hprojTail : gff L {φ | ENNReal.ofReal K <
      sobolevNorm L sigma (proj L (2 ^ m) φ)} ≤
        ENNReal.ofReal (Ctail * Real.exp (-(K ^ 2 / 4))))
    (err : ℕ → ℝ) (hTV : ∀ (n : ℕ) (f : C(ℝ, ℂ) → ℝ) (B : ℝ), Measurable f →
      (∀ φ, |f φ| ≤ B) →
        |∫ φ, f φ ∂truncGibbs p L (2 ^ n) - ∫ φ, f φ ∂gibbs p L| ≤ B * err n)
    (herr : 0 ≤ err m) :
    gibbs p L (badGridEvent_aux p L (2 ^ m) δ K j) ≤
      ENNReal.ofReal (2 * (gibbsZ p L)⁻¹ * Ctail * Real.exp (-(K ^ 2 / 4))) +
        ENNReal.ofReal (err m) := by
  classical
  let N : ℝ := ↑(2 ^ m)
  let bad := badGridEvent_aux p L N δ K j
  have hprobG : IsProbabilityMeasure (gibbs p L) :=
    (InfiniteVolume.Gibbs.gibbs_characterization p L (by linarith) hL).1
  have hprobT : IsProbabilityMeasure (truncGibbs p L N) :=
    (truncGibbs_tendsto_gibbs p (by linarith) L hL).1 N
  let _ : IsProbabilityMeasure (gibbs p L) := hprobG
  let _ : IsProbabilityMeasure (truncGibbs p L N) := hprobT
  have hflow : Continuous fun φ : C(ℝ, ℂ) ↦
      galFlow p L N (j * δ) (toGal L N (coeffVec L φ)) :=
    (map_galFlow_truncGibbs p hp3 L hL N (j * δ)).1
  have hnorm : Continuous fun φ : C(ℝ, ℂ) ↦
      ‖ofGal L N (galFlow p L N (j * δ) (toGal L N (coeffVec L φ)))‖ₑ :=
    (continuous_ofGal_enorm_aux L N).comp hflow
  have hbad : MeasurableSet bad := by
    change MeasurableSet ((fun φ : C(ℝ, ℂ) ↦
      ‖ofGal L N (galFlow p L N (j * δ) (toGal L N (coeffVec L φ)))‖ₑ) ⁻¹'
        Set.Ioi (ENNReal.ofReal K))
    exact (isOpen_Ioi.preimage hnorm).measurableSet
  let f : C(ℝ, ℂ) → ℝ := bad.indicator fun _ ↦ 1
  have hf : Measurable f := by
    change Measurable fun φ : C(ℝ, ℂ) ↦ if φ ∈ bad then 1 else 0
    exact Measurable.ite hbad measurable_const measurable_const
  have hfBound : ∀ φ, |f φ| ≤ 1 := by
    intro φ
    by_cases hφ : φ ∈ bad <;> simp [f, hφ]
  have htv := hTV m f 1 hf hfBound
  have hIt : ∫ φ, f φ ∂truncGibbs p L N = (truncGibbs p L N).real bad := by
    exact integral_indicator_one hbad
  have hIg : ∫ φ, f φ ∂gibbs p L = (gibbs p L).real bad := by
    exact integral_indicator_one hbad
  have htv' : |(truncGibbs p L N).real bad - (gibbs p L).real bad| ≤ err m := by
    rw [hIt, hIg] at htv
    simpa only [one_mul] using htv
  have hreal : (gibbs p L).real bad ≤ (truncGibbs p L N).real bad + err m := by
    have h := abs_le.mp htv'
    linarith
  have hGtop : gibbs p L bad ≠ ⊤ := (measure_lt_top (gibbs p L) bad).ne
  have hTtop : truncGibbs p L N bad ≠ ⊤ := (measure_lt_top (truncGibbs p L N) bad).ne
  have hsumtop : truncGibbs p L N bad + ENNReal.ofReal (err m) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hTtop, ENNReal.ofReal_ne_top⟩
  have hEN : gibbs p L bad ≤ truncGibbs p L N bad + ENNReal.ofReal (err m) := by
    apply (ENNReal.toReal_le_toReal hGtop hsumtop).mp
    rw [ENNReal.toReal_add hTtop ENNReal.ofReal_ne_top]
    simpa only [Measure.real, ENNReal.toReal_ofReal herr] using hreal
  have hZ : 0 < gibbsZ p L := (gibbs_le_gff p (by linarith) L hL).1
  have hgalZ : 0 < galZ p L N := lt_of_lt_of_le (half_pos hZ) hZlower
  have hInv : ENNReal.ofReal ((galZ p L N)⁻¹) ≤
      ENNReal.ofReal (2 * (gibbsZ p L)⁻¹) := by
    apply ENNReal.ofReal_le_ofReal
    calc
      (galZ p L N)⁻¹ = 1 / galZ p L N := by rw [one_div]
      _ ≤ 1 / (gibbsZ p L / 2) :=
        one_div_le_one_div_of_le (half_pos hZ) (by simpa [N] using hZlower)
      _ = 2 * (gibbsZ p L)⁻¹ := by field_simp [ne_of_gt hZ]
  have htrunc : truncGibbs p L N bad ≤
      ENNReal.ofReal (2 * (gibbsZ p L)⁻¹ * Ctail * Real.exp (-(K ^ 2 / 4))) := by
    calc
      _ ≤ ENNReal.ofReal (galZ p L N)⁻¹ *
          gff L {φ | ENNReal.ofReal K < sobolevNorm L sigma (proj L N φ)} :=
        truncGibbs_flow_bad_le_aux p hp3 L hL N (j * δ) K
      _ ≤ ENNReal.ofReal (2 * (gibbsZ p L)⁻¹) *
          ENNReal.ofReal (Ctail * Real.exp (-(K ^ 2 / 4))) :=
        mul_le_mul hInv hprojTail (by positivity) (by positivity)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (gibbsZ p L)⁻¹)]
        congr 1
        ring
  exact hEN.trans (by
    simpa [add_comm] using add_le_add_right htrunc (ENNReal.ofReal (err m)))

/-- Proposition 8.1 (Bourgain's good sets), in the form consumed by Corollary 8.2. -/
theorem exists_goodSet (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (L : ℝ) (hL : 0 < L) (T : ℝ)
    (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Set C(ℝ, ℂ), MeasurableSet G ∧ gibbs p L Gᶜ ≤ ENNReal.ofReal ε ∧
      ∀ φ ∈ G, Function.Periodic φ (2 * Real.pi * L) ∧ sobolevNorm L sigma φ < ⊤ ∧
        ∃ u w, IsStrongSol p L Set.univ (Set.Icc (-T) T) 0 (toHsig L φ) u w := by
  classical
  obtain ⟨c₀, hc₀, hcontinue⟩ := deterministic_continuation p hp3 hp5 L hL
  obtain ⟨Ctail, hCtail, _, _, htail⟩ := gff_tail_sobolevNorm L hL
  obtain ⟨_, _, ⟨m₀, hm₀⟩, ⟨err, herr, hTV⟩⟩ :=
    truncGibbs_tendsto_gibbs p (by linarith) L hL
  have hprob : IsProbabilityMeasure (gibbs p L) :=
    (InfiniteVolume.Gibbs.gibbs_characterization p L (by linarith) hL).1
  let _ : IsProbabilityMeasure (gibbs p L) := hprob
  have hZ : 0 < gibbsZ p L := (gibbs_le_gff p (by linarith) L hL).1
  let ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀le : ε₀ ≤ ε := min_le_left _ _
  have hε₀one : ε₀ ≤ 1 := min_le_right _ _
  let γ := localExponent p
  have hθ : 0 < theta p := by
    unfold theta
    linarith [hp5]
  have hθhalf : (1 / 2 : ℝ) ≤ theta p := by
    unfold theta
    nlinarith [hp5]
  have hγ : 0 < γ := by
    dsimp [γ, localExponent]
    exact div_pos (by linarith) hθ
  have hγle : γ ≤ 8 := by
    dsimp [γ, localExponent]
    apply (div_le_iff₀ hθ).2
    unfold theta
    nlinarith [hp5]
  let Cmass := (2 * T * (1 + c₀⁻¹) + 3) *
    (2 * (gibbsZ p L)⁻¹ * Ctail)
  have hCmass : 0 < Cmass := by
    dsimp [Cmass]
    positivity
  have hdecay : Tendsto (fun K : ℝ ↦ Cmass *
      (K ^ 8 * Real.exp (-(K ^ 2 / 4)))) atTop (𝓝 0) :=
    by simpa using tendsto_const_nhds.mul tendsto_pow8_exp_neg_sq_aux
  have hsmallEvent : ∀ᶠ K : ℝ in atTop,
      Cmass * (K ^ 8 * Real.exp (-(K ^ 2 / 4))) < ε₀ / 2 :=
    hdecay.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε₀ / 2))
  obtain ⟨K, hK, hKtail⟩ :=
    (eventually_ge_atTop (1 : ℝ)).and hsmallEvent |>.exists
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hKγle : K ^ γ ≤ K ^ 8 := by
    calc
      K ^ γ ≤ K ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK hγle
      _ = K ^ 8 := by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hK8 : 1 ≤ K ^ 8 := one_le_pow₀ hK
  let δ := localTime c₀ γ K
  have hδ : 0 < δ := lt_min zero_lt_one
    (mul_pos hc₀ (Real.rpow_pos_of_pos hKpos (-γ)))
  have hδinv : δ⁻¹ ≤ 1 + c₀⁻¹ * K ^ γ := by
    by_cases hcase : c₀ * K ^ (-γ) ≤ 1
    · have hδeq : δ = c₀ * K ^ (-γ) := by
        simp [δ, localTime, min_eq_right hcase]
      have hKpow : 0 < K ^ γ := Real.rpow_pos_of_pos hKpos γ
      rw [hδeq, Real.rpow_neg hK0 γ]
      have heq : (c₀ * (K ^ γ)⁻¹)⁻¹ = c₀⁻¹ * K ^ γ := by
        field_simp [ne_of_gt hc₀, ne_of_gt hKpow]
      rw [heq]
      have : 0 ≤ c₀⁻¹ * K ^ γ := by positivity
      linarith
    · have hδeq : δ = 1 := by
        simp [δ, localTime, min_eq_left (le_of_not_ge hcase)]
      rw [hδeq]
      have : 0 ≤ c₀⁻¹ * K ^ γ := by positivity
      linarith
  have hδinv8 : δ⁻¹ ≤ (1 + c₀⁻¹) * K ^ 8 := by
    calc
      δ⁻¹ ≤ 1 + c₀⁻¹ * K ^ γ := hδinv
      _ ≤ 1 + c₀⁻¹ * K ^ 8 := by
        gcongr
      _ ≤ (1 + c₀⁻¹) * K ^ 8 := by nlinarith [hK8]
  let J := Nat.ceil (T / δ)
  have hJlower : T / δ ≤ (J : ℝ) := Nat.le_ceil _
  have hJupper : (J : ℝ) ≤ T / δ + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hT.le hδ.le)).le
  let S : Finset ℤ := Finset.Icc (-(J : ℤ)) (J : ℤ)
  have hScard : S.card = 2 * J + 1 := by
    have hScardInt : (S.card : ℤ) = 2 * (J : ℤ) + 1 := by
      dsimp [S]
      rw [Int.card_Icc_of_le (a := -(J : ℤ)) (b := (J : ℤ)) (by omega)]
      omega
    exact_mod_cast hScardInt
  have hJbound : 2 * (J : ℝ) + 1 ≤
      (2 * T * (1 + c₀⁻¹) + 3) * K ^ 8 := by
    calc
      2 * (J : ℝ) + 1 ≤ 2 * T * δ⁻¹ + 3 := by
        calc
          _ ≤ 2 * (T / δ + 1) + 1 := by gcongr
          _ = 2 * T * δ⁻¹ + 3 := by field_simp [ne_of_gt hδ]; ring
      _ ≤ 2 * T * ((1 + c₀⁻¹) * K ^ 8) + 3 := by gcongr
      _ ≤ (2 * T * (1 + c₀⁻¹) + 3) * K ^ 8 := by nlinarith [hK8]
  have hScardReal : (S.card : ℝ) ≤ (2 * T * (1 + c₀⁻¹) + 3) * K ^ 8 := by
    rw [hScard]
    push_cast
    exact hJbound
  have hScardPos : 0 < (S.card : ℝ) := by
    rw [hScard]
    positivity
  let α := 2 * (gibbsZ p L)⁻¹ * Ctail * Real.exp (-(K ^ 2 / 4))
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hcardAlpha : (S.card : ℝ) * α ≤
      Cmass * (K ^ 8 * Real.exp (-(K ^ 2 / 4))) := by
    dsimp [α, Cmass]
    calc
      _ ≤ ((2 * T * (1 + c₀⁻¹) + 3) * K ^ 8) *
          (2 * (gibbsZ p L)⁻¹ * Ctail * Real.exp (-(K ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_right hScardReal (by positivity)
      _ = _ := by ring
  have herr_nonneg (m : ℕ) : 0 ≤ err m := by
    have h := hTV m (fun _ ↦ (0 : ℝ)) 1 measurable_const
      (by intro φ; simp)
    simpa using h
  let errBound := ε₀ / (2 * (S.card : ℝ))
  have herrBound : 0 < errBound := by dsimp [errBound]; positivity
  obtain ⟨mε, hmε⟩ := Filter.eventually_atTop.1
    (herr.eventually (Iio_mem_nhds herrBound))
  let m₁ := max m₀ mε
  have hm₁ : m₀ ≤ m₁ := le_max_left _ _
  have hmε₁ : mε ≤ m₁ := le_max_right _ _
  let Gm : ℕ → Set C(ℝ, ℂ) := fun m ↦ goodGridSet_aux p L (2 ^ m) δ K J
  have hGm (m : ℕ) : MeasurableSet (Gm m) := by
    exact measurableSet_goodGridSet_aux p hp3 L hL (2 ^ m) δ K J
  have hgridLoss (m : ℕ) (hm : m₁ ≤ m) :
      gibbs p L (Gm m)ᶜ ≤ ENNReal.ofReal ε₀ := by
    let N : ℝ := ↑(2 ^ m)
    have hproj : gff L {φ | ENNReal.ofReal K <
        sobolevNorm L sigma (proj L N φ)} ≤
        ENNReal.ofReal (Ctail * Real.exp (-(K ^ 2 / 4))) :=
      (htail K hK0).2 N
    have hbad (j : ℤ) (hj : j ∈ S) :
        gibbs p L (badGridEvent_aux p L N δ K j) ≤
          ENNReal.ofReal α + ENNReal.ofReal (err m) := by
      exact gibbs_badGrid_le_aux p hp3 L hL m δ K Ctail j
        (hm₀ m (le_trans hm₁ hm)) hproj err hTV (herr_nonneg m)
    have hrealErr : (S.card : ℝ) * err m < ε₀ / 2 := by
      calc
        _ < (S.card : ℝ) * errBound := by
          exact mul_lt_mul_of_pos_left (hmε m (le_trans hmε₁ hm)) hScardPos
        _ = ε₀ / 2 := by dsimp [errBound]; field_simp [ne_of_gt hScardPos]
    have hrealSum : (S.card : ℝ) * (α + err m) < ε₀ := by
      have htail' : (S.card : ℝ) * α < ε₀ / 2 := lt_of_le_of_lt hcardAlpha hKtail
      nlinarith
    have hsum : gibbs p L (Gm m)ᶜ ≤
        ENNReal.ofReal ((S.card : ℝ) * (α + err m)) := by
      change gibbs p L (goodGridSet_aux p L (2 ^ m) δ K J)ᶜ ≤ _
      rw [compl_goodGridSet_aux]
      calc
        gibbs p L (⋃ j ∈ S, badGridEvent_aux p L N δ K j) ≤
            ∑ j ∈ S, gibbs p L (badGridEvent_aux p L N δ K j) :=
          measure_biUnion_finset_le S (fun j ↦ badGridEvent_aux p L N δ K j)
        _ ≤ ∑ j ∈ S, (ENNReal.ofReal α + ENNReal.ofReal (err m)) := by
          apply Finset.sum_le_sum
          intro j hj
          exact hbad j hj
        _ = (S.card : ℝ≥0∞) *
            (ENNReal.ofReal α + ENNReal.ofReal (err m)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
        _ = ENNReal.ofReal ((S.card : ℝ) * (α + err m)) := by
          rw [← ENNReal.ofReal_add hα (herr_nonneg m)]
          rw [← ENNReal.ofReal_natCast S.card]
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
    exact hsum.trans (ENNReal.ofReal_le_ofReal (le_of_lt hrealSum))
  let Q : Set C(ℝ, ℂ) := {φ | Function.Periodic φ (2 * Real.pi * L) ∧
    sobolevNorm L sigma φ < ⊤}
  let H : Set C(ℝ, ℂ) := Filter.limsup Gm atTop
  have hQmeas : MeasurableSet Q := by
    change MeasurableSet
      ({φ : C(ℝ, ℂ) | Function.Periodic φ (2 * Real.pi * L)} ∩
        {φ | sobolevNorm L sigma φ < ⊤})
    apply (measurableSet_periodic_aux (2 * Real.pi * L)).inter
    exact measurableSet_Iio.preimage (measurable_sobolevNorm L sigma)
  have hHmeas : MeasurableSet H := by
    change MeasurableSet (Filter.limsup Gm atTop)
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iUnion fun _ ↦ hGm m
  have hHlower : ENNReal.ofReal (1 - ε₀) ≤ gibbs p L H := by
    have hfreq : ∀ᶠ m : ℕ in atTop,
        ENNReal.ofReal (1 - ε₀) ≤ gibbs p L (Gm m) := by
      filter_upwards [eventually_ge_atTop m₁] with m hm
      have hbad := hgridLoss m hm
      have hbadReal : (gibbs p L).real (Gm m)ᶜ ≤ ε₀ := by
        have htop : gibbs p L (Gm m)ᶜ ≠ ⊤ := (measure_lt_top _ _).ne
        have h := (ENNReal.toReal_le_toReal htop ENNReal.ofReal_ne_top).mpr hbad
        simpa only [Measure.real, ENNReal.toReal_ofReal hε₀.le] using h
      have hprobReal := probReal_add_probReal_compl (μ := gibbs p L) (hGm m)
      have hrealLower : 1 - ε₀ ≤ (gibbs p L).real (Gm m) := by linarith
      apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
        (measure_lt_top _ _).ne).mp
      simpa only [ENNReal.toReal_ofReal (sub_nonneg.mpr hε₀one), Measure.real] using hrealLower
    have hlimLower : ENNReal.ofReal (1 - ε₀) ≤ Filter.limsup
        (fun m ↦ gibbs p L (Gm m)) atTop := le_limsup_of_frequently_le hfreq.frequently
    exact hlimLower.trans (limsup_measure_le_measure_limsup (gibbs p L) Gm hGm)
  have hHcomp : gibbs p L Hᶜ ≤ ENNReal.ofReal ε₀ := by
    have hHreal : 1 - ε₀ ≤ (gibbs p L).real H := by
      have h := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
        (measure_lt_top _ _).ne).mpr hHlower
      simpa only [ENNReal.toReal_ofReal (sub_nonneg.mpr hε₀one), Measure.real] using h
    have hprobReal := probReal_add_probReal_compl (μ := gibbs p L) hHmeas
    have hHcompReal : (gibbs p L).real Hᶜ ≤ ε₀ := by linarith
    apply (ENNReal.toReal_le_toReal (measure_lt_top _ _).ne ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hε₀.le, Measure.real] using hHcompReal
  have hQae : ∀ᵐ φ : C(ℝ, ℂ) ∂gibbs p L, φ ∈ Q := by
    obtain ⟨_, _, hQfull, _⟩ := gibbs_tail_sobolevNorm p (by linarith) L hL
    simpa only [Q, Set.mem_ofPred_eq] using hQfull
  have hQnull : gibbs p L Qᶜ = 0 := mem_ae_iff.mp hQae
  let G : Set C(ℝ, ℂ) := Q ∩ H
  refine ⟨G, hQmeas.inter hHmeas, ?_, ?_⟩
  · have hsub : Gᶜ ⊆ Hᶜ ∪ Qᶜ := by
      intro φ hφ
      simp only [G, Set.mem_compl_iff, Set.mem_inter_iff, not_and_or] at hφ ⊢
      exact hφ.elim (Or.inr) (Or.inl)
    calc
      gibbs p L Gᶜ ≤ gibbs p L (Hᶜ ∪ Qᶜ) := measure_mono hsub
      _ ≤ gibbs p L Hᶜ + gibbs p L Qᶜ := measure_union_le _ _
      _ = gibbs p L Hᶜ := by rw [hQnull]; simp
      _ ≤ ENNReal.ofReal ε₀ := hHcomp
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hε₀le
  · intro φ hφ
    have hQφ : φ ∈ Q := hφ.1
    have hHφ : φ ∈ H := hφ.2
    change φ ∈ (Filter.limsup Gm atTop) at hHφ
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hHφ
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter,
      Set.mem_iUnion] at hHφ
    let 𝒩 : Set ℕ := {m | φ ∈ Gm m}
    have h𝒩 : 𝒩.Infinite := by
      intro hfinite
      obtain ⟨b, hb⟩ := hfinite.bddAbove
      obtain ⟨m, hm, hmem⟩ := hHφ (b + 1)
      have hmemN : m ∈ 𝒩 := hmem
      exact (not_le_of_gt (by omega)) (hb hmemN)
    have hφfinite : sobolevNorm L sigma φ < ⊤ := hQφ.2
    have hspec := toHsig_spec L φ hφfinite
    have hgrid : ∀ m ∈ 𝒩, ∀ j : ℤ, |j| ≤ J →
        ‖galSol p L (2 ^ m) (j * δ) (toHsig L φ)‖ ≤ K := by
      intro m hm j hj
      have hjS : j ∈ S := by
        dsimp [S]
        rw [Finset.mem_Icc]
        have h := abs_le.mp hj
        omega
      have hbound := (hm : φ ∈ Gm m) j hjS
      have hinput : toGal L (2 ^ m) (hcoeff L (toHsig L φ)) =
          toGal L (2 ^ m) (coeffVec L φ) := by
        funext q
        exact hspec.1 q
      rw [galSol, hinput]
      exact ofGal_enorm_le_ofReal_aux hK0 hbound
    obtain ⟨u, w, hu, _⟩ := hcontinue K hK J (toHsig L φ) 𝒩 h𝒩 hgrid
    have hreach : T ≤ (J : ℝ) * δ := by
      calc
        T = (T / δ) * δ := by field_simp [ne_of_gt hδ]
        _ ≤ (J : ℝ) * δ := mul_le_mul_of_nonneg_right hJlower hδ.le
    have hsub : Set.Icc (-T) T ⊆
        Set.Icc (-((J : ℝ) * δ)) ((J : ℝ) * δ) := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hzero : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨by linarith, by linarith⟩
    have huT := hu.recenter hp3 hp5 hL Set.ordConnected_Icc Set.ordConnected_Icc hsub hzero
    rw [hu.apply_initial] at huT
    refine ⟨hQφ.1, hQφ.2, u, w, ?_⟩
    simpa only [δ] using huT

private theorem strong_eqOn_intervals_global_aux {p L : ℝ} (hp3 : 3 ≤ p)
    (hp5 : p ≤ 5) (hL : 0 < L) (ψ : Hsig) (n m : ℕ)
    {u v : ℝ → Hsig} {w z : ℝ → ℝ →ᵇ ℂ}
    (hu : IsStrongSol p L Set.univ (Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
      0 ψ u w)
    (hv : IsStrongSol p L Set.univ (Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1))
      0 ψ v z) :
    Set.EqOn u v
      (Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ∩
        Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)) := by
  let r := min ((n : ℝ) + 1) ((m : ℝ) + 1)
  let J := Set.Icc (-r) r
  have hJn : J ⊆ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    exact Set.Icc_subset_Icc (by dsimp [J, r]; linarith [min_le_left ((n : ℝ) + 1) ((m : ℝ) + 1)])
      (by dsimp [J, r]; exact min_le_left _ _)
  have hJm : J ⊆ Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
    exact Set.Icc_subset_Icc (by dsimp [J, r]; linarith [min_le_right ((n : ℝ) + 1) ((m : ℝ) + 1)])
      (by dsimp [J, r]; exact min_le_right _ _)
  have hzero : (0 : ℝ) ∈ J := by
    have hr : 0 ≤ r := by dsimp [r]; positivity
    change -r ≤ 0 ∧ 0 ≤ r
    exact ⟨by linarith, hr⟩
  have hu' := hu.recenter hp3 hp5 hL Set.ordConnected_Icc Set.ordConnected_Icc hJn hzero
  have hv' := hv.recenter hp3 hp5 hL Set.ordConnected_Icc Set.ordConnected_Icc hJm hzero
  have heq : u 0 = v 0 := by rw [hu.apply_initial, hv.apply_initial]
  have hEq := hu'.eqOn hp3 hp5 hL Set.ordConnected_Icc hv' hzero heq
  intro t ht
  have htN : t ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := ht.1
  have htM : t ∈ Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := ht.2
  have hAbsN : |t| ≤ (n : ℝ) + 1 := abs_le.mpr htN
  have hAbsM : |t| ≤ (m : ℝ) + 1 := abs_le.mpr htM
  have hAbs : |t| ≤ r := le_min hAbsN hAbsM
  have htJ : t ∈ J := by exact abs_le.mp (by simpa [J] using hAbs)
  exact hEq htJ

private theorem strong_congr_path_global_aux {p L : ℝ} {Λ : Set ℤ} {J : Set ℝ}
    {t₀ : ℝ} {ψ : Hsig} {u v : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (h : IsStrongSol p L Λ J t₀ ψ u w) (heq : Set.EqOn u v J) :
    IsStrongSol p L Λ J t₀ ψ v w := by
  refine ⟨h.1, fun a b hab ↦ (h.2.1 a b hab).congr (heq.mono hab), ?_⟩
  intro t ht
  rw [← heq ht]
  exact h.2.2 t ht

/-- A full-measure Borel domain on which the local solutions patch to global solutions. -/
theorem exists_globalDomain (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (L : ℝ) (hL : 0 < L) :
    ∃ A₀ : Set C(ℝ, ℂ), MeasurableSet A₀ ∧ gibbs p L A₀ᶜ = 0 ∧
      ∀ φ ∈ A₀, HasGlobalSol p L φ := by
  classical
  have hprob : IsProbabilityMeasure (gibbs p L) :=
    (InfiniteVolume.Gibbs.gibbs_characterization p L (by linarith) hL).1
  let _ : IsProbabilityMeasure (gibbs p L) := hprob
  let εseq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let G : ℕ → ℕ → Set C(ℝ, ℂ) := fun n k ↦ Classical.choose
    (exists_goodSet p hp3 hp5 L hL ((n : ℝ) + 1) (by positivity) (εseq k)
      (by dsimp [εseq]; positivity))
  have hGspec (n k : ℕ) :
      MeasurableSet (G n k) ∧ gibbs p L (G n k)ᶜ ≤ ENNReal.ofReal (εseq k) ∧
        ∀ φ ∈ G n k, Function.Periodic φ (2 * Real.pi * L) ∧
          sobolevNorm L sigma φ < ⊤ ∧
          ∃ u w, IsStrongSol p L Set.univ
            (Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) 0 (toHsig L φ) u w := by
    exact Classical.choose_spec
      (exists_goodSet p hp3 hp5 L hL ((n : ℝ) + 1) (by positivity) (εseq k)
        (by dsimp [εseq]; positivity))
  let S : ℕ → Set C(ℝ, ℂ) := fun n ↦ ⋃ k, G n k
  let A₀ : Set C(ℝ, ℂ) := ⋂ n, S n
  have hAmeas : MeasurableSet A₀ := by
    apply MeasurableSet.iInter
    intro n
    apply MeasurableSet.iUnion
    intro k
    exact (hGspec n k).1
  have hεlim : Tendsto εseq atTop (𝓝 0) := by
    simpa only [εseq] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1))
  have hSnull (n : ℕ) : gibbs p L (S n)ᶜ = 0 := by
    have hcomp (k : ℕ) : gibbs p L (S n)ᶜ ≤ ENNReal.ofReal (εseq k) := by
      apply le_trans (measure_mono ?_) (hGspec n k).2.1
      intro φ hφ
      simp only [Set.mem_compl_iff] at hφ ⊢
      intro hg
      apply hφ
      exact Set.mem_iUnion.mpr ⟨k, hg⟩
    have hfinite : gibbs p L (S n)ᶜ ≠ ⊤ := measure_lt_top _ _ |>.ne
    have hrealBound (k : ℕ) : (gibbs p L).real (S n)ᶜ ≤ εseq k := by
      change (gibbs p L (S n)ᶜ).toReal ≤ εseq k
      have h := (ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).mpr (hcomp k)
      have hε : 0 ≤ εseq k := by dsimp [εseq]; positivity
      simpa only [ENNReal.toReal_ofReal hε] using h
    have hreal : (gibbs p L).real (S n)ᶜ = 0 := by
      apply le_antisymm
      · exact ge_of_tendsto' hεlim hrealBound
      · exact measureReal_nonneg
    exact (measureReal_eq_zero_iff hfinite).mp hreal
  have hAae' : ∀ᵐ φ : C(ℝ, ℂ) ∂gibbs p L, ∀ n, φ ∈ S n :=
    ae_all_iff.mpr fun n ↦ mem_ae_iff.mpr (hSnull n)
  have hAae : ∀ᵐ φ : C(ℝ, ℂ) ∂gibbs p L, φ ∈ A₀ := by
    filter_upwards [hAae'] with φ hφ
    simpa only [A₀, Set.mem_iInter] using hφ
  have hAnull : gibbs p L A₀ᶜ = 0 := mem_ae_iff.mp hAae
  refine ⟨A₀, hAmeas, hAnull, ?_⟩
  intro φ hAφ
  simp only [A₀, Set.mem_iInter] at hAφ
  have hlocal (n : ℕ) :
      ∃ u w, IsStrongSol p L Set.univ
        (Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) 0 (toHsig L φ) u w := by
    obtain ⟨k, hk⟩ := by simpa only [S, Set.mem_iUnion] using hAφ n
    obtain ⟨_, _, hGood⟩ := hGspec n k
    exact (hGood φ hk).2.2
  choose uLoc wLoc hLoc using hlocal
  let uGlob : ℝ → Hsig := fun t ↦ uLoc (Nat.ceil |t|) t
  have hceil (t : ℝ) : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil _
  have htime (n : ℕ) (t : ℝ) (ht : t ∈
      Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) :
      uGlob t = uLoc n t := by
    have hm : t ∈ Set.Icc (-((Nat.ceil |t| : ℝ) + 1))
        ((Nat.ceil |t| : ℝ) + 1) := by
      have hb : |t| ≤ (Nat.ceil |t| : ℝ) + 1 := by linarith [hceil t]
      exact abs_le.mp hb
    have heq := strong_eqOn_intervals_global_aux hp3 hp5 hL (toHsig L φ) n
      (Nat.ceil |t|) (hLoc n) (hLoc (Nat.ceil |t|))
    have ht' : t ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ∩
        Set.Icc (-((Nat.ceil |t| : ℝ) + 1)) ((Nat.ceil |t| : ℝ) + 1) := ⟨ht, hm⟩
    exact (heq ht').symm
  have hGlobalRep (a b : ℝ) : ∃ w, IsYRep L (Set.Icc a b) uGlob w := by
    let n := Nat.ceil (max |a| |b|)
    have hn : max |a| |b| ≤ (n : ℝ) := Nat.le_ceil _
    have ha : |a| ≤ (n : ℝ) := le_trans (le_max_left _ _) hn
    have hb : |b| ≤ (n : ℝ) := le_trans (le_max_right _ _) hn
    have hsub : Set.Icc a b ⊆
        Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      apply Set.Icc_subset_Icc
      · have := abs_le.mp ha
        linarith
      · have := abs_le.mp hb
        linarith
    refine ⟨wLoc n, ?_⟩
    exact (hLoc n).2.1 a b hsub |>.congr (fun t ht ↦ (htime n t (hsub ht)).symm)
  have hGlobalRep' : ∀ a b, Set.Icc a b ⊆ Set.univ →
      ∃ w, IsYRep L (Set.Icc a b) uGlob w := by
    intro a b _
    exact hGlobalRep a b
  obtain ⟨wGlob, hwGlob⟩ := exists_isYRep_of_forall_Icc hL Set.univ
    Set.ordConnected_univ uGlob hGlobalRep'
  have hstrong : IsStrongSol p L Set.univ Set.univ 0 (toHsig L φ) uGlob wGlob := by
    refine ⟨Set.mem_univ 0, fun a b hab ↦ hwGlob a b hab, ?_⟩
    intro t ht
    let n := Nat.ceil |t|
    have htn : t ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      have hb : |t| ≤ (n : ℝ) + 1 := by
        dsimp [n]
        linarith [Nat.le_ceil (|t| : ℝ)]
      exact abs_le.mp hb
    have hlocal' := strong_congr_path_global_aux (hLoc n)
      (fun s hs ↦ (htime n s hs).symm)
    have hlocal'' := hlocal'.congr_rep Set.ordConnected_Icc (fun a b hab ↦
      hwGlob a b (hab.trans (Set.subset_univ _)))
    exact hlocal''.2.2 t htn
  have hbase : Function.Periodic φ (2 * Real.pi * L) ∧ sobolevNorm L sigma φ < ⊤ := by
    obtain ⟨k, hk⟩ := by simpa only [S, Set.mem_iUnion] using hAφ 0
    obtain ⟨_, _, hGood⟩ := hGspec 0 k
    obtain ⟨hper, hfinite, _⟩ := hGood φ hk
    exact ⟨hper, hfinite⟩
  exact ⟨hbase.1, hbase.2, uGlob, wGlob, hstrong⟩

private theorem hcoeff_galSol_aux (p L N t : ℝ) (φ : C(ℝ, ℂ))
    (hφ : sobolevNorm L sigma φ < ⊤) (k : ℤ) :
    galCoeff p L N t φ k = hcoeff L (galSol p L N t (toHsig L φ)) k := by
  classical
  have hspec := toHsig_spec L φ hφ
  have hinput : toGal L N (hcoeff L (toHsig L φ)) = toGal L N (coeffVec L φ) := by
    funext j
    exact hspec.1 j
  let c : ℤ → ℂ := galExt L N (galFlow p L N t (toGal L N (coeffVec L φ)))
  rw [galCoeff, galSol, hinput]
  change c k = hcoeff L (ofCoeff L c) k
  exact (hcoeff_ofGal_aux L N (galFlow p L N t (toGal L N (coeffVec L φ))) k).symm

/-- The Galerkin coefficients converge to those of every strong solution. -/
theorem IsStrongSol.tendsto_galCoeff {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L)
    {φ : C(ℝ, ℂ)} (hφ : sobolevNorm L sigma φ < ⊤) {u : ℝ → Hsig}
    {w : ℝ → ℝ →ᵇ ℂ}
    (hu : IsStrongSol p L Set.univ Set.univ 0 (toHsig L φ) u w) (t : ℝ) (k : ℤ) :
    Tendsto (fun m : ℕ ↦ galCoeff p L (2 ^ m) t φ k) atTop (𝓝 (hcoeff L (u t) k)) ∧
      solCoeff p L t φ k = hcoeff L (u t) k := by
  let T := |t| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have ht : t ∈ Set.Icc (-T) T := by
    constructor <;> dsimp [T] <;> linarith [neg_abs_le t, le_abs_self t]
  have hzero : (0 : ℝ) ∈ Set.Icc (-T) T := by
    constructor <;> dsimp [T] <;> linarith [abs_nonneg t, hT]
  have huT := hu.recenter hp3 hp5 hL Set.ordConnected_univ Set.ordConnected_Icc
    (Set.subset_univ (Set.Icc (-T) T)) hzero
  rw [hu.apply_initial] at huT
  have hy := tendsto_yNorm_galSol p hp3 hp5 L hL T hT (toHsig L φ) u w huT
  have hpoint (m : ℕ) :
      ‖galSol p L (2 ^ m) t (toHsig L φ) - u t‖ₑ ≤
        yNorm (Set.Icc (-T) T) (fun s ↦ galSol p L (2 ^ m) s (toHsig L φ) - u s)
          (fun s ↦ galRep p L (2 ^ m) s (toHsig L φ) - w s) := by
    unfold yNorm
    apply le_add_right
    exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  have hzero' := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy
    (Filter.Eventually.of_forall fun _ ↦ (bot_le : (0 : ℝ≥0∞) ≤ _))
    (Filter.Eventually.of_forall hpoint)
  have hsol : Tendsto (fun m : ℕ ↦ galSol p L (2 ^ m) t (toHsig L φ)) atTop (𝓝 (u t)) := by
    apply tendsto_iff_enorm_sub_tendsto_zero.mpr
    simpa only [enorm_sub_rev] using hzero'
  have hcoeffCont : Continuous fun v : Hsig ↦ hcoeff L v k := by
    change Continuous fun v : Hsig ↦ _ * v k
    exact continuous_const.mul (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).continuous
  have hcoeffTend : Tendsto
      (fun m : ℕ ↦ hcoeff L (galSol p L (2 ^ m) t (toHsig L φ)) k)
      atTop (𝓝 (hcoeff L (u t) k)) := hcoeffCont.continuousAt.tendsto.comp hsol
  have heq : (fun m : ℕ ↦ galCoeff p L (2 ^ m) t φ k) =
      (fun m : ℕ ↦ hcoeff L (galSol p L (2 ^ m) t (toHsig L φ)) k) := by
    funext m
    exact hcoeff_galSol_aux p L (2 ^ m) t φ hφ k
  have hgal : Tendsto (fun m : ℕ ↦ galCoeff p L (2 ^ m) t φ k) atTop
      (𝓝 (hcoeff L (u t) k)) := by
    rw [heq]
    exact hcoeffTend
  refine ⟨hgal, ?_⟩
  have hmem : ∃ c, Tendsto (fun m : ℕ ↦ galCoeff p L (2 ^ m) t φ k) atTop (𝓝 c) :=
    ⟨hcoeff L (u t) k, hgal⟩
  have hlim : limUnder atTop (fun m : ℕ ↦ galCoeff p L (2 ^ m) t φ k) = hcoeff L (u t) k :=
    hgal.limUnder_eq
  simp [solCoeff, Set.indicator, hmem, hlim]

end InfiniteVolume.Periodic

end
