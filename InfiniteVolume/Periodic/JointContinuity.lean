module

public import InfiniteVolume.Periodic.Invariance

import InfiniteVolume.Periodic.Bernstein
import InfiniteVolume.Periodic.NonlinearY
import InfiniteVolume.Probability.RandomBlocks
import InfiniteVolume.Frozen.Gibbs.Characterization
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# JointContinuity

Joint continuity of the solution: Proposition 10.1 and Lemma 10.2 of
`docs/notes/periodic-flow-strichartz.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `sup_{[-T,T] × [0,2πL]} |Δ_j U(φ)|`, taken over rational points (equal to the supremum over
all points where the blocks are continuous, i.e. on `A_glob`; Borel for every `φ`). -/
noncomputable def blockSupQ (p L T : ℝ) (j : ℕ) (φ : C(ℝ, ℂ)) : ℝ≥0∞ :=
  ⨆ q : ℚ × ℚ, ⨆ (_ : (q.1 : ℝ) ∈ Set.Icc (-T) T ∧
    (q.2 : ℝ) ∈ Set.Icc 0 (2 * Real.pi * L)),
    ‖solBlock p L j q.1 q.2 φ‖ₑ

/-- `{φ : s_T(φ) < ∞ for all T ∈ ℕ}` (Proposition 10.1; `A = A_glob ∩ contSet`). -/
def contSet (p L : ℝ) : Set C(ℝ, ℂ) := {φ | ∀ T : ℕ, ∑' j, blockSupQ p L T j φ < ⊤}

private theorem measurable_solBlock (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L)
    (j : ℕ) (t x : ℝ) : Measurable (fun φ : C(ℝ, ℂ) ↦ solBlock p L j t x φ) := by
  classical
  unfold solBlock
  apply Finset.measurable_fun_sum
  intro k hk
  exact (measurable_solCoeff p hp L hL t k).mul_const (mode L k x)

private theorem measurable_blockSupQ (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L)
    (T : ℝ) (j : ℕ) : Measurable (fun φ : C(ℝ, ℂ) ↦ blockSupQ p L T j φ) := by
  unfold blockSupQ
  apply Measurable.iSup
  intro q
  exact Measurable.iSup_Prop _ ((measurable_solBlock p hp L hL j q.1 q.2).enorm)

/-- Proposition 10.1, Step 1 (measurability). -/
theorem measurableSet_contSet (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) :
    MeasurableSet (contSet p L) := by
  classical
  unfold contSet
  have hEq : {φ : C(ℝ, ℂ) | ∀ T : ℕ, ∑' j, blockSupQ p L T j φ < ⊤} =
      ⋂ T : ℕ, {φ : C(ℝ, ℂ) | ∑' j, blockSupQ p L T j φ < ⊤} := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hEq]
  apply MeasurableSet.iInter
  intro T
  apply measurableSet_lt ?_ measurable_const
  apply Measurable.tsum
  intro j
  exact measurable_blockSupQ p hp L hL T j

/-- Proposition 10.1, Step 1: the blocks of a global strong solution are jointly continuous. -/
theorem HasGlobalSol.continuous_solBlock {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L)
    {φ : C(ℝ, ℂ)} (hφ : HasGlobalSol p L φ) (j : ℕ) :
    Continuous fun z : ℝ × ℝ ↦ solBlock p L j z.1 z.2 φ := by
  classical
  obtain ⟨hper, hφN, u, w, hu⟩ := hφ
  have hcoeff (k : ℤ) : Continuous fun t : ℝ ↦ solCoeff p L t φ k := by
    have hcont := (hu.coeff_eq hp3 hp5 hL Set.ordConnected_univ k).1
    rw [continuousOn_univ] at hcont
    have hsol (t : ℝ) : solCoeff p L t φ k = hcoeff L (u t) k :=
      (IsStrongSol.tendsto_galCoeff hp3 hp5 hL hφN hu t k).2
    simpa only [hsol] using hcont
  unfold solBlock
  fun_prop

private theorem hcoeff_component_norm_le (L : ℝ) (v : Hsig) (k : ℤ) :
    ‖hcoeff L v k‖ ≤ ‖v k‖ := by
  have hbase : 1 ≤ jp ((k : ℝ) / L) := by
    dsimp [jp]
    apply Real.one_le_sqrt.2
    nlinarith [sq_nonneg ((k : ℝ) / L)]
  have hscale : jp ((k : ℝ) / L) ^ (-sigma) ≤ 1 := by
    rw [Real.rpow_neg (by positivity : 0 ≤ jp ((k : ℝ) / L))]
    apply inv_le_one_of_one_le₀
    exact Real.one_le_rpow hbase (by unfold sigma; norm_num)
  rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  calc
    jp ((k : ℝ) / L) ^ (-sigma) * ‖v k‖ ≤ 1 * ‖v k‖ :=
      mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
    _ = ‖v k‖ := one_mul _

private theorem sum_hcoeff_sq_le (L : ℝ) (v : Hsig) (S : Finset ℤ) :
    ∑ k ∈ S, ‖hcoeff L v k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hs : Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp v).summable (by norm_num)
  have hsq (k : ℤ) : ‖hcoeff L v k‖ ^ 2 ≤ ‖v k‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hcoeff_component_norm_le L v k)
  have ha : Summable (fun k : ℤ ↦ ‖hcoeff L v k‖ ^ 2) :=
    hs.of_nonneg_of_le (fun k ↦ sq_nonneg _) hsq
  have ht : ‖v‖ ^ 2 = ∑' k : ℤ, ‖v k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
  calc
    ∑ k ∈ S, ‖hcoeff L v k‖ ^ 2 ≤ ∑' k : ℤ, ‖hcoeff L v k‖ ^ 2 :=
      ha.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
    _ ≤ ∑' k : ℤ, ‖v k‖ ^ 2 := ha.tsum_le_tsum hsq hs
    _ = ‖v‖ ^ 2 := ht.symm

private theorem sum_hcoeff_norm_le (L : ℝ) (v : Hsig) (S : Finset ℤ) :
    ∑ k ∈ S, ‖hcoeff L v k‖ ≤ Real.sqrt S.card * ‖v‖ := by
  have hc : ∑ k ∈ S, ‖hcoeff L v k‖ ≤
      Real.sqrt S.card * Real.sqrt (∑ k ∈ S, ‖hcoeff L v k‖ ^ 2) := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, Nat.cast_ofNat,
      mul_one] using
        (Real.sum_mul_le_sqrt_mul_sqrt S (fun _ ↦ (1 : ℝ))
          (fun k ↦ ‖hcoeff L v k‖))
  calc
    ∑ k ∈ S, ‖hcoeff L v k‖ ≤
        Real.sqrt S.card * Real.sqrt (∑ k ∈ S, ‖hcoeff L v k‖ ^ 2) := hc
    _ ≤ Real.sqrt S.card * Real.sqrt (‖v‖ ^ 2) := by
      gcongr
      exact sum_hcoeff_sq_le L v S
    _ = Real.sqrt S.card * ‖v‖ := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

private theorem freq_abs_lt_pow_two {L : ℝ} (hL : 0 < L) (j : ℕ) {k : ℤ}
    (hk : k ∈ blockModes L j) : |(k : ℝ) / L| < 2 ^ j := by
  cases j with
  | zero =>
      simpa only [blockModes, Nat.cast_ofNat, pow_zero] using
        (mem_modes L 1 hL k).1 hk
  | succ j =>
      have hk' : k ∈ modes L (2 ^ (j + 1)) :=
        (Finset.mem_sdiff.mp (by simpa only [blockModes] using hk)).1
      simpa only [mem_modes L _ hL k] using hk'

private theorem sqrt_card_blockModes_le (L : ℝ) (hL : 0 < L) (j : ℕ) :
    Real.sqrt (blockModes L j).card ≤ Real.sqrt (2 * (L + 1)) * 2 ^ ((j : ℝ) / 2) := by
  have hcard := card_blockModes_le L hL j
  have hpow : ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ 2 = 2 ^ (j : ℝ) := by
    calc
      ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ 2 =
          ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ = 2 ^ (((j : ℝ) / 2) * 2) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = 2 ^ (j : ℝ) := by congr 1; ring
  apply (sq_le_sq₀ (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (by positivity))).1
  rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, Real.sq_sqrt (by positivity), hpow]
  calc
    (blockModes L j).card ≤ (2 : ℝ) ^ (j + 1 : ℕ) * (L + 1) := hcard
    _ = 2 * (L + 1) * 2 ^ (j : ℝ) := by
      rw [pow_succ, ← Real.rpow_natCast (2 : ℝ) j]
      ring

private theorem solBlock_eq_synthB (p L : ℝ) (j : ℕ) (t x : ℝ)
    (φ : C(ℝ, ℂ)) :
    solBlock p L j t x φ =
      synthB L (blockModes L j) (fun k ↦ solCoeff p L t φ k) x := by
  simp [solBlock, synthB, modeB]

private theorem solBlock_space_increment_le {p L : ℝ} (hL : 0 < L) (j : ℕ)
    (t : ℝ) (φ : C(ℝ, ℂ)) (u : ℝ → Hsig)
    (hc : ∀ k, solCoeff p L t φ k = hcoeff L (u t) k) (x y : ℝ) :
    ‖solBlock p L j t x φ - solBlock p L j t y φ‖ ≤
      (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * (L + 1)) * ‖u t‖ *
        (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * |x - y| := by
  let S := blockModes L j
  let c := fun k ↦ hcoeff L (u t) k
  have hfun : (fun k ↦ solCoeff p L t φ k) = c := funext hc
  have hval (z : ℝ) : solBlock p L j t z φ = synthB L S c z := by
    rw [solBlock_eq_synthB, hfun]
  have hfreq (k : ℤ) (hk : k ∈ S) : |(k : ℝ) / L| < 2 ^ j :=
    freq_abs_lt_pow_two hL j hk
  have hM : 1 ≤ (2 : ℝ) ^ j := by
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hderiv (z : ℝ) :
      ‖deriv (synthB L S c) z‖ ≤
        (2 : ℝ) ^ j * (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt S.card * ‖u t‖ := by
    calc
      ‖deriv (synthB L S c) z‖ ≤ (2 : ℝ) ^ j * (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt S.card * Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2) :=
        norm_deriv_synthB_le L hL (2 ^ j) hM S hfreq c z
      _ ≤ (2 : ℝ) ^ j * (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt S.card * ‖u t‖ := by
        gcongr
        calc
          Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2) ≤ Real.sqrt (‖u t‖ ^ 2) := by
            exact Real.sqrt_le_sqrt (by simpa only [c] using sum_hcoeff_sq_le L (u t) S)
          _ = ‖u t‖ := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hmean := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hasDerivAt_synthB L S c z).differentiableAt)
    (fun z _ ↦ hderiv z)
    (Set.mem_univ y) (Set.mem_univ x)
  have hcard := sqrt_card_blockModes_le L hL j
  have hpow : (2 : ℝ) ^ j * 2 ^ ((j : ℝ) / 2) ≤
      2 ^ ((5 / 2 : ℝ) * j) := by
    calc
      (2 : ℝ) ^ j * 2 ^ ((j : ℝ) / 2) = 2 ^ ((j : ℝ) + j / 2) := by
        rw [← Real.rpow_natCast (2 : ℝ) j]
        rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      _ ≤ 2 ^ ((5 / 2 : ℝ) * j) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ))
        nlinarith
  calc
    ‖solBlock p L j t x φ - solBlock p L j t y φ‖ =
        ‖synthB L S c x - synthB L S c y‖ := by rw [hval x, hval y]
    _ ≤ ((2 : ℝ) ^ j * (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt S.card * ‖u t‖) * |x - y| := by
      simpa only [Real.norm_eq_abs] using hmean
    _ ≤ ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * (L + 1)) *
        ‖u t‖ * (2 : ℝ) ^ ((5 / 2 : ℝ) * j)) * |x - y| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc
        (2 : ℝ) ^ j * (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * Real.sqrt S.card * ‖u t‖ =
            (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * ‖u t‖ *
              ((2 : ℝ) ^ j * Real.sqrt S.card) := by ring
        _ ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * ‖u t‖ *
              (Real.sqrt (2 * (L + 1)) *
                ((2 : ℝ) ^ j * 2 ^ ((j : ℝ) / 2))) := by
          have hcard' : (2 : ℝ) ^ j * Real.sqrt S.card ≤
              (2 : ℝ) ^ j * (Real.sqrt (2 * (L + 1)) * 2 ^ ((j : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
          calc
            _ ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * ‖u t‖ *
                ((2 : ℝ) ^ j *
                  (Real.sqrt (2 * (L + 1)) * 2 ^ ((j : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hcard' (by positivity)
            _ = _ := by ring
        _ ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * ‖u t‖ *
              (Real.sqrt (2 * (L + 1)) * 2 ^ ((5 / 2 : ℝ) * j)) := by
          have hpow' : Real.sqrt (2 * (L + 1)) *
              ((2 : ℝ) ^ j * 2 ^ ((j : ℝ) / 2)) ≤
              Real.sqrt (2 * (L + 1)) * 2 ^ ((5 / 2 : ℝ) * j) :=
            mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left hpow' (by positivity)
        _ = (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * (L + 1)) *
              ‖u t‖ * 2 ^ ((5 / 2 : ℝ) * j) := by ring

private theorem yNorm_Icc_lt_top {L a b : ℝ} {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (h : IsYRep L (Set.Icc a b) u w) : yNorm (Set.Icc a b) u w < ⊤ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.1
  have hsup : (⨆ t ∈ Set.Icc a b, ‖u t‖ₑ) ≤ ENNReal.ofReal B := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB t ht)
  exact ENNReal.add_lt_top.mpr ⟨hsup.trans_lt ENNReal.ofReal_lt_top, h.2.2.2.1⟩

private noncomputable def hcoeffCLM_joint (L : ℝ) (k : ℤ) : Hsig →L[ℂ] ℂ :=
  (((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ)) •
    lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k

private theorem hcoeffCLM_joint_apply (L : ℝ) (k : ℤ) (v : Hsig) :
    hcoeffCLM_joint L k v = hcoeff L v k := rfl

private theorem coeff_nonlin_integral_norm_le {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    (hL : 0 < L) {a b : ℝ} (hab : a ≤ b) {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (hrep : IsYRep L (Set.Icc a b) u w) (k : ℤ) :
    ‖∫ r in a..b, coeff L k (fun x ↦ nlsNonlin p (w r x))‖ ≤
      Classical.choose (lintegral_nonlinH_le p hp3 hp5) * (b - a) ^ theta p *
        (yNorm (Set.Icc a b) u w).toReal ^ p := by
  classical
  let N := fun r ↦ nonlinH p L Set.univ (w r)
  let g := fun r ↦ coeff L k (fun x ↦ nlsNonlin p (w r x))
  let C : ℝ := Classical.choose (lintegral_nonlinH_le p hp3 hp5)
  have hCspec := Classical.choose_spec (lintegral_nonlinH_le p hp3 hp5)
  have hC : 0 < C := hCspec.1
  have hlin := hCspec.2
  have hY := yNorm_Icc_lt_top hrep
  have hNint := (hlin L hL a b hab Set.univ u w hrep).1
  have hNbound := (hlin L hL a b hab Set.univ u w hrep).2
  have hNcoeff := (hrep.aestronglyMeasurable_nonlinH hp3 hL Set.univ).2
  have hnormReal : ∀ᵐ r ∂(volume.restrict (Set.Icc a b)), ‖g r‖ ≤ ‖N r‖ := by
    filter_upwards [hNcoeff] with r hr
    change ‖coeff L k (fun x ↦ nlsNonlin p (w r x))‖ ≤ ‖N r‖
    have hr' : hcoeff L (N r) k = coeff L k (fun x ↦ nlsNonlin p (w r x)) := by
      simpa only [Set.indicator_of_mem (Set.mem_univ k)] using hr k
    rw [← hr']
    exact norm_hcoeff_le L (N r) k
  have hnorm : ∀ᵐ r ∂(volume.restrict (Set.Icc a b)), ‖g r‖ₑ ≤ ‖N r‖ₑ := by
    filter_upwards [hnormReal] with r hr
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hr
  have hIcc : ∫⁻ r in Set.Icc a b, ‖g r‖ₑ ≤
      ∫⁻ r in Set.Icc a b, ‖N r‖ₑ := lintegral_mono_ae hnorm
  have hIoc : ∫⁻ r in Set.Ioc a b, ‖g r‖ₑ ≤
      ENNReal.ofReal C * ENNReal.ofReal ((b - a) ^ theta p) *
        yNorm (Set.Icc a b) u w ^ p := by
    calc
      ∫⁻ r in Set.Ioc a b, ‖g r‖ₑ ≤ ∫⁻ r in Set.Icc a b, ‖g r‖ₑ :=
        lintegral_mono_set Set.Ioc_subset_Icc_self
      _ ≤ ∫⁻ r in Set.Icc a b, ‖N r‖ₑ := hIcc
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((b - a) ^ theta p) *
          yNorm (Set.Icc a b) u w ^ p := hNbound
  have hboundTop : ENNReal.ofReal C * ENNReal.ofReal ((b - a) ^ theta p) *
      yNorm (Set.Icc a b) u w ^ p < ⊤ := by
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) hY.ne)
  have htoReal : (ENNReal.ofReal C * ENNReal.ofReal ((b - a) ^ theta p) *
      yNorm (Set.Icc a b) u w ^ p).toReal =
      C * (b - a) ^ theta p * (yNorm (Set.Icc a b) u w).toReal ^ p := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _), ENNReal.toReal_rpow]
  have hcoeffCont : Continuous (fun z : Hsig ↦ hcoeff L z k) := by
    exact (hcoeffCLM_joint L k).continuous.congr fun z ↦ (hcoeffCLM_joint_apply L k z).symm
  have hgsm : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)) := by
    have hsm := hrep.aestronglyMeasurable_nonlinH hp3 hL Set.univ
    have hEq : (fun r ↦ hcoeff L (N r) k) =ᵐ[volume.restrict (Set.Icc a b)] g := by
      filter_upwards [hNcoeff] with r hr
      simpa only [Set.indicator_of_mem (Set.mem_univ k)] using hr k
    exact (hcoeffCont.comp_aestronglyMeasurable hsm.1).congr hEq
  have hNnormInt : Integrable (fun r ↦ ‖N r‖) (volume.restrict (Set.Icc a b)) :=
    hNint.norm
  have hgInt : Integrable g (volume.restrict (Set.Icc a b)) :=
    hNnormInt.mono' hgsm hnormReal
  have hg : IntegrableOn g (Set.Icc a b) := hgInt
  have hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b)) :=
    hg.1.mono_measure (Measure.restrict_mono_set volume Set.Ioc_subset_Icc_self)
  have hreal : ∫ r in a..b, ‖g r‖ = (∫⁻ r in Set.Ioc a b, ‖g r‖ₑ).toReal := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_norm_eq_lintegral_enorm hgm
  calc
    ‖∫ r in a..b, g r‖ ≤ ∫ r in a..b, ‖g r‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ = (∫⁻ r in Set.Ioc a b, ‖g r‖ₑ).toReal := hreal
    _ ≤ (ENNReal.ofReal C * ENNReal.ofReal ((b - a) ^ theta p) *
        yNorm (Set.Icc a b) u w ^ p).toReal := ENNReal.toReal_mono hboundTop.ne hIoc
    _ = C * (b - a) ^ theta p * (yNorm (Set.Icc a b) u w).toReal ^ p := htoReal

private theorem mode_norm_joint (L : ℝ) (hL : 0 < L) (k : ℤ) (x : ℝ) :
    ‖mode L k x‖ = (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) := by
  rw [mode, ContinuousMap.coe_mk, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)

private theorem solCoeff_increment_eq {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    (hL : 0 < L) {φ : C(ℝ, ℂ)} (hφ : HasGlobalSol p L φ) {u : ℝ → Hsig}
    {w : ℝ → ℝ →ᵇ ℂ} (hu : IsStrongSol p L Set.univ Set.univ 0 (toHsig L φ) u w)
    (k : ℤ) (s t : ℝ) :
    solCoeff p L t φ k - solCoeff p L s φ k =
      ∫ r in s..t, (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) *
        hcoeff L (u r) k) - Complex.I * coeff L k (fun x ↦ nlsNonlin p (w r x))) := by
  have hcoeffEq := (hu.coeff_eq hp3 hp5 hL Set.ordConnected_univ k).2.2.2
    s (Set.mem_univ _) t (Set.mem_univ _)
  have hsolS : solCoeff p L s φ k = hcoeff L (u s) k :=
    (IsStrongSol.tendsto_galCoeff hp3 hp5 hL hφ.2.1 hu s k).2
  have hsolT : solCoeff p L t φ k = hcoeff L (u t) k :=
    (IsStrongSol.tendsto_galCoeff hp3 hp5 hL hφ.2.1 hu t k).2
  rw [hsolT, hsolS]
  simpa only [Set.indicator_of_mem (Set.mem_univ k)] using hcoeffEq

private theorem coeff_nonlin_integral_norm_le_abs {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    (hL : 0 < L) {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ} {a b : ℝ} (hab : a ≤ b)
    (hrep : IsYRep L (Set.Icc a b) u w) (k : ℤ) :
    ‖∫ r in a..b, coeff L k (fun x ↦ nlsNonlin p (w r x))‖ ≤
      Classical.choose (lintegral_nonlinH_le p hp3 hp5) * |b - a| ^ theta p *
        (yNorm (Set.Icc a b) u w).toReal ^ p := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
    coeff_nonlin_integral_norm_le hp3 hp5 hL hab hrep k

private theorem coeff_nonlin_interval_norm_le {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    (hL : 0 < L) {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ} {s t : ℝ}
    (hrep : IsYRep L (Set.Icc (min s t) (max s t)) u w) (k : ℤ) :
    ‖∫ r in s..t, coeff L k (fun x ↦ nlsNonlin p (w r x))‖ ≤
      Classical.choose (lintegral_nonlinH_le p hp3 hp5) * |t - s| ^ theta p *
        (yNorm (Set.Icc (min s t) (max s t)) u w).toReal ^ p := by
  by_cases hst : s ≤ t
  · have hrep' : IsYRep L (Set.Icc s t) u w := by
      simpa only [min_eq_left hst, max_eq_right hst] using hrep
    rw [min_eq_left hst, max_eq_right hst]
    simpa only [intervalIntegral.integral_of_le hst, abs_of_nonneg (sub_nonneg.mpr hst)] using
      coeff_nonlin_integral_norm_le_abs hp3 hp5 hL hst hrep' k
  · have hts : t ≤ s := le_of_not_ge hst
    have hrep' : IsYRep L (Set.Icc t s) u w := by
      simpa only [min_eq_right hts, max_eq_left hts] using hrep
    rw [min_eq_right hts, max_eq_left hts, intervalIntegral.integral_symm, norm_neg,
      abs_sub_comm]
    exact coeff_nonlin_integral_norm_le_abs hp3 hp5 hL hts hrep' k

private theorem solCoeff_increment_norm_le {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    (hL : 0 < L) {φ : C(ℝ, ℂ)} (hφ : HasGlobalSol p L φ)
    {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (hu : IsStrongSol p L Set.univ Set.univ 0 (toHsig L φ) u w)
    {T M Y : ℝ} (hM : ∀ r ∈ Set.Icc (-T) T, ‖u r‖ ≤ M)
    (hYtop : yNorm (Set.Icc (-T) T) u w < ⊤)
    (hY : (yNorm (Set.Icc (-T) T) u w).toReal ≤ Y) (j : ℕ)
    {s t : ℝ} (hs : s ∈ Set.Icc (-T) T) (ht : t ∈ Set.Icc (-T) T)
    (hk : k ∈ blockModes L j) :
    ‖solCoeff p L t φ k - solCoeff p L s φ k‖ ≤
      2 ^ (2 * (j : ℝ)) * M * |t - s| +
        Classical.choose (lintegral_nonlinH_le p hp3 hp5) * |t - s| ^ theta p * Y ^ p := by
  let lin := fun r : ℝ ↦
    -(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * hcoeff L (u r) k)
  let non := fun r : ℝ ↦ coeff L k (fun z ↦ nlsNonlin p (w r z))
  have hlinCont : Continuous (fun r : ℝ ↦ hcoeff L (u r) k) := by
    have hh := (hu.coeff_eq hp3 hp5 hL Set.ordConnected_univ k).1
    rwa [continuousOn_univ] at hh
  have hlinInt : IntervalIntegrable lin volume s t := by
    have hlinContinuous : Continuous lin := by fun_prop
    exact hlinContinuous.intervalIntegrable s t
  have hnonOn := (hu.coeff_eq hp3 hp5 hL Set.ordConnected_univ k).2.2.1
    (min s t) (max s t) (by intro r hr; exact Set.mem_univ r)
  have hnonInt : IntervalIntegrable non volume s t := by
    have hnonOn' : IntegrableOn non (Set.Icc (min s t) (max s t)) := by
      simpa only [non, Set.indicator_of_mem (Set.mem_univ k)] using hnonOn
    have hnonU : IntegrableOn non (Set.uIcc s t) := by
      rw [← Set.Icc_min_max]
      exact hnonOn'
    exact hnonU.intervalIntegrable
  have hinc : solCoeff p L t φ k - solCoeff p L s φ k =
      (∫ r in s..t, lin r) - ∫ r in s..t, Complex.I * non r := by
    calc
      _ = ∫ r in s..t, (lin r - Complex.I * non r) :=
        solCoeff_increment_eq hp3 hp5 hL hφ hu k s t
      _ = _ := intervalIntegral.integral_sub hlinInt (hnonInt.const_mul Complex.I)
  have hfreq : (((k : ℝ) / L) ^ 2) ≤ (2 : ℝ) ^ (2 * (j : ℝ)) := by
    have hf := freq_abs_lt_pow_two hL j hk
    have hf' : |(k : ℝ) / L| < (2 : ℝ) ^ (j : ℝ) := by
      simpa only [Real.rpow_natCast] using hf
    have hsquare : |(k : ℝ) / L| ^ 2 ≤ ((2 : ℝ) ^ (j : ℝ)) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hf'.le
    have hpowsq : ((2 : ℝ) ^ (j : ℝ)) ^ 2 = (2 : ℝ) ^ (2 * (j : ℝ)) := by
      calc
        _ = ((2 : ℝ) ^ (j : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
        _ = (2 : ℝ) ^ ((j : ℝ) * 2) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = _ := by congr 1; ring
    calc
      ((k : ℝ) / L) ^ 2 = |(k : ℝ) / L| ^ 2 := by rw [← sq_abs]
      _ ≤ ((2 : ℝ) ^ (j : ℝ)) ^ 2 := hsquare
      _ = (2 : ℝ) ^ (2 * (j : ℝ)) := hpowsq
  have hlinear : ‖∫ r in s..t, lin r‖ ≤
      (2 : ℝ) ^ (2 * (j : ℝ)) * M * |t - s| := by
    have hn (r : ℝ) (hr : r ∈ Set.uIcc s t) : ‖lin r‖ ≤
        (2 : ℝ) ^ (2 * (j : ℝ)) * M := by
      have hrJ : r ∈ Set.Icc (-T) T := Set.uIcc_subset_Icc hs ht hr
      have hreal : ‖((((k : ℝ) / L) ^ 2 : ℝ) : ℂ)‖ =
          (((k : ℝ) / L) ^ 2) := by
        rw [Complex.norm_real]
        exact abs_of_nonneg (sq_nonneg ((k : ℝ) / L))
      calc
        ‖lin r‖ = (((k : ℝ) / L) ^ 2) * ‖hcoeff L (u r) k‖ := by
          calc
            ‖lin r‖ = ‖Complex.I‖ *
                ‖((((k : ℝ) / L) ^ 2 : ℝ) : ℂ)‖ * ‖hcoeff L (u r) k‖ := by
              dsimp [lin]
              rw [norm_neg, norm_mul, norm_mul]
            _ = (((k : ℝ) / L) ^ 2) * ‖hcoeff L (u r) k‖ := by
              rw [Complex.norm_I, hreal]
              ring
        _ ≤ (2 : ℝ) ^ (2 * (j : ℝ)) * M := by
          apply mul_le_mul hfreq _ (norm_nonneg _) (by positivity)
          exact (hcoeff_component_norm_le L (u r) k).trans
            ((lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u r) k).trans
              (hM r hrJ))
    simpa only [abs_sub_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r hr ↦ hn r (Set.uIoc_subset_uIcc hr))
  have hrep : IsYRep L (Set.Icc (min s t) (max s t)) u w :=
    hu.2.1 (min s t) (max s t) (by intro r hr; exact Set.mem_univ r)
  have hnonlinear :
      ‖∫ r in s..t, Complex.I * non r‖ ≤
        Classical.choose (lintegral_nonlinH_le p hp3 hp5) * |t - s| ^ theta p * Y ^ p := by
    rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_I, one_mul]
    have h := coeff_nonlin_interval_norm_le hp3 hp5 hL hrep k
    have hsub : Set.Icc (min s t) (max s t) ⊆ Set.Icc (-T) T := by
      apply Set.Icc_subset_Icc
      · exact le_min hs.1 ht.1
      · exact max_le hs.2 ht.2
    have hYsub₀ := ENNReal.toReal_mono hYtop.ne
      (yNorm_mono hsub u w)
    have hYsub := hYsub₀.trans hY
    have hYpow : (yNorm (Set.Icc (min s t) (max s t)) u w).toReal ^ p ≤ Y ^ p :=
      Real.rpow_le_rpow (by positivity) hYsub (by linarith)
    calc
      ‖∫ r in s..t, non r‖ ≤
          Classical.choose (lintegral_nonlinH_le p hp3 hp5) *
            |t - s| ^ theta p *
              (yNorm (Set.Icc (min s t) (max s t)) u w).toReal ^ p := h
      _ ≤ Classical.choose (lintegral_nonlinH_le p hp3 hp5) *
          |t - s| ^ theta p * Y ^ p := by
        exact mul_le_mul_of_nonneg_left hYpow
          (mul_nonneg (le_of_lt (Classical.choose_spec
            (lintegral_nonlinH_le p hp3 hp5)).1) (Real.rpow_nonneg (abs_nonneg _) _))
  rw [hinc]
  calc
    ‖(∫ r in s..t, lin r) - ∫ r in s..t, Complex.I * non r‖ ≤
        ‖∫ r in s..t, lin r‖ + ‖∫ r in s..t, Complex.I * non r‖ := norm_sub_le _ _
    _ ≤ (2 : ℝ) ^ (2 * (j : ℝ)) * M * |t - s| +
        Classical.choose (lintegral_nonlinH_le p hp3 hp5) * |t - s| ^ theta p * Y ^ p :=
      add_le_add hlinear hnonlinear

private theorem solBlock_norm_le {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L)
    (j : ℕ) {φ : C(ℝ, ℂ)}
    (hφ : HasGlobalSol p L φ) {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (hu : IsStrongSol p L Set.univ Set.univ 0 (toHsig L φ) u w) (t x : ℝ) :
    ‖solBlock p L j t x φ‖ ≤
      (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (2 * (L + 1)) * ‖u t‖ * 2 ^ ((1 / 2 : ℝ) * j) := by
  let S := blockModes L j
  have hc (k : ℤ) : solCoeff p L t φ k = hcoeff L (u t) k :=
    (IsStrongSol.tendsto_galCoeff hp3 hp5 hL hφ.2.1 hu t k).2
  have hsum : ‖solBlock p L j t x φ‖ ≤
      (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * (∑ k ∈ S, ‖hcoeff L (u t) k‖) := by
    unfold solBlock
    calc
      ‖∑ k ∈ S, solCoeff p L t φ k * mode L k x‖ ≤
          ∑ k ∈ S, ‖solCoeff p L t φ k * mode L k x‖ := norm_sum_le _ _
      _ = (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
          (∑ k ∈ S, ‖hcoeff L (u t) k‖) := by
        calc
          _ = ∑ k ∈ S, (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
              ‖hcoeff L (u t) k‖ := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [hc, norm_mul, mode_norm_joint L hL]
            ring
          _ = _ := by rw [Finset.mul_sum]
  have hcard := sqrt_card_blockModes_le L hL j
  calc
    ‖solBlock p L j t x φ‖ ≤
        (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * (Real.sqrt S.card * ‖u t‖) := by
      exact hsum.trans (mul_le_mul_of_nonneg_left (sum_hcoeff_norm_le L (u t) S)
        (Real.rpow_nonneg (by positivity) _))
    _ ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
        (Real.sqrt (2 * (L + 1)) * 2 ^ ((j : ℝ) / 2) * ‖u t‖) := by
      gcongr
    _ = (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (2 * (L + 1)) * ‖u t‖ * 2 ^ ((1 / 2 : ℝ) * j) := by
      rw [show ((j : ℝ) / 2) = (1 / 2 : ℝ) * j by ring]
      ring

/-- Proposition 10.1, Step 2 (increment bounds; the only use of `p ≤ 5`):
time-Hölder and space-Lipschitz bounds with `β = 5/2`, `θ₀ = 1/2`. -/
theorem HasGlobalSol.solBlock_increment_le {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L)
    {φ : C(ℝ, ℂ)} (hφ : HasGlobalSol p L φ) (T : ℝ) (hT : 0 < T) :
    ∃ R : ℝ, ∀ (j : ℕ), ∀ t ∈ Set.Icc (-T) T, ∀ s ∈ Set.Icc (-T) T,
      ∀ x y : ℝ, |t - s| ≤ 1 →
      ‖solBlock p L j t x φ - solBlock p L j s y φ‖ ≤
        R * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * (|t - s| ^ (1 / 2 : ℝ) + |x - y|) := by
  classical
  obtain ⟨hper, hφN, u, w, hu⟩ := hφ
  let J := Set.Icc (-T) T
  have hrep : IsYRep L J u w := hu.2.1 (-T) T (by
    intro r hr
    exact Set.mem_univ r)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hrep.1.norm
  have h0mem : 0 ∈ J := by
    change -T ≤ 0 ∧ 0 ≤ T
    constructor <;> linarith [hT]
  have hBnonneg : 0 ≤ B := by
    have hb := hB 0 h0mem
    have hb' : ‖u 0‖ ≤ B := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hb
    exact (norm_nonneg (u 0)).trans hb'
  let M := B
  let A : ℝ := (2 * Real.pi * L) ^ (-(1 / 2 : ℝ))
  let D : ℝ := 2 * (L + 1)
  let C : ℝ := Classical.choose (lintegral_nonlinH_le p hp3 hp5)
  let Y : ℝ := (yNorm J u w).toReal
  have hM : ∀ r ∈ J, ‖u r‖ ≤ M := by
    intro r hr
    have hb := hB r hr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hb
  have hMnonneg : 0 ≤ M := hBnonneg
  have hA : 0 < A := by dsimp [A]; exact Real.rpow_pos_of_pos (by positivity) _
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := (Classical.choose_spec (lintegral_nonlinH_le p hp3 hp5)).1
  have hYtop : yNorm J u w < ⊤ := yNorm_Icc_lt_top hrep
  have hYnonneg : 0 ≤ Y := ENNReal.toReal_nonneg
  have hYpow : 0 ≤ Y ^ p := Real.rpow_nonneg hYnonneg _
  let R : ℝ := A * D * M + A * D * C * Y ^ p +
    2 * A * Real.sqrt D * M + A * Real.sqrt D * M + 1
  have hRtime : A * D * M + A * D * C * Y ^ p ≤ R := by
    have h1 : 0 ≤ A * Real.sqrt D * M := by positivity
    dsimp [R]
    linarith
  have hRlarge : 2 * A * Real.sqrt D * M ≤ R := by
    have h1 : 0 ≤ A * D * M := by positivity
    have h2 : 0 ≤ A * D * C * Y ^ p := by positivity
    have h3 : 0 ≤ A * Real.sqrt D * M := by positivity
    dsimp [R]
    linarith
  have hRspace : A * Real.sqrt D * M ≤ R := by
    have h1 : 0 ≤ A * D * M := by positivity
    have h2 : 0 ≤ A * D * C * Y ^ p := by positivity
    have h3 : 0 ≤ A * Real.sqrt D * M := by positivity
    dsimp [R]
    linarith
  have hcard (j : ℕ) :
      ((blockModes L j).card : ℝ) ≤ D * (2 : ℝ) ^ (j : ℝ) := by
    calc
      ((blockModes L j).card : ℝ) ≤ 2 ^ (j + 1 : ℕ) * (L + 1) :=
        card_blockModes_le L hL j
      _ = D * (2 : ℝ) ^ (j : ℝ) := by
        dsimp [D]
        rw [pow_succ, ← Real.rpow_natCast (2 : ℝ) j]
        ring
  have hθ : 1 / 2 ≤ theta p := by
    dsimp [theta]
    linarith
  refine ⟨R, ?_⟩
  intro j t ht s hs x y hts
  let δ := |t - s|
  have hδnonneg : 0 ≤ δ := abs_nonneg _
  have hδle : δ ≤ 1 := hts
  have htime : ‖solBlock p L j t x φ - solBlock p L j s x φ‖ ≤
      R * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * δ ^ (1 / 2 : ℝ) := by
    let S := blockModes L j
    let hGlobal : HasGlobalSol p L φ := ⟨hper, hφN, ⟨u, w, hu⟩⟩
    have hcoeff (k : ℤ) (hk : k ∈ S) :
        ‖solCoeff p L t φ k - solCoeff p L s φ k‖ ≤
          (2 : ℝ) ^ (2 * (j : ℝ)) * M * δ + C * δ ^ theta p * Y ^ p :=
      solCoeff_increment_norm_le hp3 hp5 hL hGlobal hu hM hYtop (by rfl) j hs ht
        (by simpa [S] using hk)
    have hblock :
        ‖solBlock p L j t x φ - solBlock p L j s x φ‖ ≤
          A * (S.card : ℝ) *
            ((2 : ℝ) ^ (2 * (j : ℝ)) * M * δ + C * δ ^ theta p * Y ^ p) := by
      rw [solBlock, solBlock]
      calc
        ‖∑ k ∈ S, solCoeff p L t φ k * mode L k x -
            ∑ k ∈ S, solCoeff p L s φ k * mode L k x‖ ≤
            ∑ k ∈ S, ‖solCoeff p L t φ k - solCoeff p L s φ k‖ *
              ‖mode L k x‖ := by
          rw [← Finset.sum_sub_distrib]
          calc
            _ ≤ ∑ k ∈ S, ‖solCoeff p L t φ k * mode L k x -
                solCoeff p L s φ k * mode L k x‖ := norm_sum_le _ _
            _ = _ := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [← sub_mul, norm_mul]
        _ ≤ ∑ k ∈ S, ((2 : ℝ) ^ (2 * (j : ℝ)) * M * δ +
            C * δ ^ theta p * Y ^ p) * A := by
          apply Finset.sum_le_sum
          intro k hk
          rw [mode_norm_joint L hL]
          exact mul_le_mul_of_nonneg_right (hcoeff k hk) (Real.rpow_nonneg (by positivity) _)
        _ = A * (S.card : ℝ) *
            ((2 : ℝ) ^ (2 * (j : ℝ)) * M * δ + C * δ ^ theta p * Y ^ p) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
    have hcard' : (S.card : ℝ) ≤ D * (2 : ℝ) ^ (j : ℝ) := hcard j
    have hsmallOrLarge : δ ≤ (2 : ℝ) ^ (-(j : ℝ)) ∨
        (2 : ℝ) ^ (-(j : ℝ)) ≤ δ := le_total δ ((2 : ℝ) ^ (-(j : ℝ)))
    rcases hsmallOrLarge with hsmall | hlarge
    · have hprod : (2 : ℝ) ^ (j : ℝ) * δ ≤ 1 := by
        calc
          _ ≤ (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) :=
            mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = 1 := by rw [← Real.rpow_add (by norm_num)]; norm_num
      have hpow2 (q : ℝ) : ((2 : ℝ) ^ q) ^ 2 = (2 : ℝ) ^ (2 * q) := by
        calc
          _ = ((2 : ℝ) ^ q) ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
          _ = (2 : ℝ) ^ (q * 2) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = _ := by congr 1; ring
      have hrootSq : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδnonneg
      have hpow6 : (2 : ℝ) ^ (5 * (j : ℝ)) * (2 : ℝ) ^ (j : ℝ) =
          (2 : ℝ) ^ (6 * (j : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring
      have hsmallPow :
          (2 : ℝ) ^ (3 * (j : ℝ)) * δ ≤
            (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ := by
        apply (sq_le_sq₀ (by positivity) (by positivity)).1
        have hleft : ((2 : ℝ) ^ (3 * (j : ℝ)) * δ) ^ 2 =
            (2 : ℝ) ^ (5 * (j : ℝ)) * δ *
              ((2 : ℝ) ^ (j : ℝ) * δ) := by
          calc
            _ = ((2 : ℝ) ^ (3 * (j : ℝ))) ^ 2 * δ ^ 2 := by rw [mul_pow]
            _ = (2 : ℝ) ^ (6 * (j : ℝ)) * δ ^ 2 := by
              rw [hpow2, show 2 * (3 * (j : ℝ)) = 6 * (j : ℝ) by ring]
            _ = ((2 : ℝ) ^ (5 * (j : ℝ)) * (2 : ℝ) ^ (j : ℝ)) * δ ^ 2 := by
              rw [← hpow6]
            _ = _ := by ring
        have hright :
            ((2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ) ^ 2 =
              (2 : ℝ) ^ (5 * (j : ℝ)) * δ := by
          rw [mul_pow, hpow2, hrootSq]
          congr 1
          ring_nf
        rw [hleft, hright]
        calc
          _ ≤ ((2 : ℝ) ^ (5 * (j : ℝ)) * δ) * 1 :=
            mul_le_mul_of_nonneg_left hprod
              (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
                hδnonneg)
          _ = _ := by ring
      have hthetaPow : δ ^ theta p ≤ Real.sqrt δ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge' hδnonneg hδle (by norm_num) hθ
      have hpowj : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (2 * (j : ℝ)) =
          (2 : ℝ) ^ (3 * (j : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring
      have hterm1 :
          (2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ (2 * (j : ℝ)) * M * δ) ≤
            M * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ := by
        calc
          _ = M * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (2 * (j : ℝ)) * δ) := by ring
          _ = M * ((2 : ℝ) ^ (3 * (j : ℝ)) * δ) := by rw [hpowj]
          _ ≤ M * ((2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ) :=
            mul_le_mul_of_nonneg_left hsmallPow hMnonneg
          _ = M * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ := by ring
      have hpowle : (2 : ℝ) ^ (j : ℝ) ≤
          (2 : ℝ) ^ ((5 / 2 : ℝ) * (j : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hterm2 :
          (2 : ℝ) ^ (j : ℝ) * (C * δ ^ theta p * Y ^ p) ≤
            C * Y ^ p * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ := by
        have hCY0 : C * δ ^ theta p ≤ C * Real.sqrt δ :=
          mul_le_mul_of_nonneg_left hthetaPow hC.le
        have hCY : C * δ ^ theta p * Y ^ p ≤ C * Real.sqrt δ * Y ^ p :=
          mul_le_mul_of_nonneg_right hCY0 hYpow
        calc
          _ ≤ (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * (C * δ ^ theta p * Y ^ p) :=
            mul_le_mul_of_nonneg_right hpowle
              (mul_nonneg (mul_nonneg (le_of_lt hC) (Real.rpow_nonneg hδnonneg _))
                hYpow)
          _ ≤ (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * (C * Real.sqrt δ * Y ^ p) :=
            mul_le_mul_of_nonneg_left hCY
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
          _ = _ := by ring
      have hshort : ‖solBlock p L j t x φ - solBlock p L j s x φ‖ ≤
          (A * D * M + A * D * C * Y ^ p) *
            (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ := by
        have hblk' : A * (S.card : ℝ) *
            ((2 : ℝ) ^ (2 * (j : ℝ)) * M * δ + C * δ ^ theta p * Y ^ p) ≤
            A * D * (2 : ℝ) ^ (j : ℝ) *
              ((2 : ℝ) ^ (2 * (j : ℝ)) * M * δ + C * δ ^ theta p * Y ^ p) :=
          calc
            _ ≤ A * (D * (2 : ℝ) ^ (j : ℝ)) *
                ((2 : ℝ) ^ (2 * (j : ℝ)) * M * δ + C * δ ^ theta p * Y ^ p) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard' hA.le)
                (by positivity)
            _ = _ := by ring
        calc
          _ ≤ A * (S.card : ℝ) *
              ((2 : ℝ) ^ (2 * (j : ℝ)) * M * δ + C * δ ^ theta p * Y ^ p) := hblock
          _ ≤ _ := hblk'
          _ = A * D *
              ((2 : ℝ) ^ (j : ℝ) *
                ((2 : ℝ) ^ (2 * (j : ℝ)) * M * δ + C * δ ^ theta p * Y ^ p)) := by ring
          _ = A * D *
              ((2 : ℝ) ^ (j : ℝ) *
                ((2 : ℝ) ^ (2 * (j : ℝ)) * M * δ) +
                (2 : ℝ) ^ (j : ℝ) * (C * δ ^ theta p * Y ^ p)) := by rw [mul_add]
          _ ≤ A * D *
              (M * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ +
                C * Y ^ p * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
              (mul_nonneg hA.le hD.le)
          _ = (A * D * M + A * D * C * Y ^ p) *
              (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ := by ring
      calc
        _ ≤ (A * D * M + A * D * C * Y ^ p) *
            (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ := hshort
        _ = (A * D * M + A * D * C * Y ^ p) *
            ((2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ) := by ring
        _ ≤ R * ((2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ) := by
          have hfactor : 0 ≤ (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ := by positivity
          exact mul_le_mul_of_nonneg_right hRtime hfactor
        _ = R * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ := by ring
        _ = R * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * δ ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
    · have hlargeTarget : (2 : ℝ) ^ (j : ℝ) ≤
          (2 : ℝ) ^ (5 * (j : ℝ)) * δ := by
        have hpowle : (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ (4 * (j : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hpoweq : (2 : ℝ) ^ (4 * (j : ℝ)) =
            (2 : ℝ) ^ (5 * (j : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
        calc
          _ ≤ (2 : ℝ) ^ (4 * (j : ℝ)) := hpowle
          _ = _ := hpoweq
          _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (by positivity)
      have hpow2 (q : ℝ) : ((2 : ℝ) ^ q) ^ 2 = (2 : ℝ) ^ (2 * q) := by
        calc
          _ = ((2 : ℝ) ^ q) ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
          _ = (2 : ℝ) ^ (q * 2) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = _ := by congr 1; ring
      have hlargePow : (2 : ℝ) ^ ((1 / 2 : ℝ) * j) ≤
          (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ := by
        apply (sq_le_sq₀ (by positivity) (by positivity)).1
        rw [hpow2 ((1 / 2 : ℝ) * j), mul_pow,
          hpow2 ((5 / 2 : ℝ) * j), Real.sq_sqrt hδnonneg]
        rw [show 2 * ((1 / 2 : ℝ) * j) = (j : ℝ) by ring,
          show 2 * ((5 / 2 : ℝ) * j) = 5 * (j : ℝ) by ring]
        exact hlargeTarget
      let hGlobal : HasGlobalSol p L φ := ⟨hper, hφN, ⟨u, w, hu⟩⟩
      have hbt : ‖solBlock p L j t x φ‖ ≤
          A * Real.sqrt D * M * (2 : ℝ) ^ ((1 / 2 : ℝ) * j) := by
        have h := solBlock_norm_le hp3 hp5 hL j hGlobal hu t x
        simpa only [A, D] using
          (calc
            ‖solBlock p L j t x φ‖ ≤
                (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
                  Real.sqrt (2 * (L + 1)) * ‖u t‖ *
                    (2 : ℝ) ^ ((1 / 2 : ℝ) * j) := h
            _ ≤ _ := by gcongr; exact hM t ht)
      have hbs : ‖solBlock p L j s x φ‖ ≤
          A * Real.sqrt D * M * (2 : ℝ) ^ ((1 / 2 : ℝ) * j) := by
        have h := solBlock_norm_le hp3 hp5 hL j hGlobal hu s x
        simpa only [A, D] using
          (calc
            ‖solBlock p L j s x φ‖ ≤
                (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
                  Real.sqrt (2 * (L + 1)) * ‖u s‖ *
                    (2 : ℝ) ^ ((1 / 2 : ℝ) * j) := h
            _ ≤ _ := by gcongr; exact hM s hs)
      calc
        ‖solBlock p L j t x φ - solBlock p L j s x φ‖ ≤
            ‖solBlock p L j t x φ‖ + ‖solBlock p L j s x φ‖ := norm_sub_le _ _
        _ ≤ 2 * A * Real.sqrt D * M * (2 : ℝ) ^ ((1 / 2 : ℝ) * j) := by
          nlinarith [hbt, hbs]
        _ ≤ R * ((2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ) := by
          calc
            _ ≤ 2 * A * Real.sqrt D * M *
                ((2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ) :=
              mul_le_mul_of_nonneg_left hlargePow (by positivity)
            _ ≤ R * ((2 : ℝ) ^ ((5 / 2 : ℝ) * j) * Real.sqrt δ) :=
              mul_le_mul_of_nonneg_right hRlarge (by positivity)
        _ = R * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * δ ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          ring
  have hspace : ‖solBlock p L j s x φ - solBlock p L j s y φ‖ ≤
      A * Real.sqrt D * M * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * |x - y| := by
    have hc (k : ℤ) : solCoeff p L s φ k = hcoeff L (u s) k :=
      (IsStrongSol.tendsto_galCoeff hp3 hp5 hL hφN hu s k).2
    have h := solBlock_space_increment_le hL j s φ u hc x y
    have h' : ‖solBlock p L j s x φ - solBlock p L j s y φ‖ ≤
        A * Real.sqrt D * ‖u s‖ * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * |x - y| := by
      simpa [A, D] using h
    calc
      _ ≤ A * Real.sqrt D * ‖u s‖ * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * |x - y| := h'
      _ = (A * Real.sqrt D * ‖u s‖) *
          ((2 : ℝ) ^ ((5 / 2 : ℝ) * j) * |x - y|) := by ring
      _ ≤ (A * Real.sqrt D * M) *
          ((2 : ℝ) ^ ((5 / 2 : ℝ) * j) * |x - y|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hM s hs)
            (mul_nonneg hA.le (Real.sqrt_nonneg _)))
          (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
            (abs_nonneg _))
      _ = _ := by ring
  calc
    ‖solBlock p L j t x φ - solBlock p L j s y φ‖ ≤
        ‖solBlock p L j t x φ - solBlock p L j s x φ‖ +
          ‖solBlock p L j s x φ - solBlock p L j s y φ‖ := by
      calc
        _ = ‖(solBlock p L j t x φ - solBlock p L j s x φ) +
            (solBlock p L j s x φ - solBlock p L j s y φ)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    _ ≤ R * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) *
        (|t - s| ^ (1 / 2 : ℝ) + |x - y|) := by
      have hspace' :
          ‖solBlock p L j s x φ - solBlock p L j s y φ‖ ≤
            R * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * |x - y| := by
        calc
          _ ≤ A * Real.sqrt D * M * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * |x - y| := hspace
          _ = (A * Real.sqrt D * M) *
              ((2 : ℝ) ^ ((5 / 2 : ℝ) * j) * |x - y|) := by ring
          _ ≤ R * ((2 : ℝ) ^ ((5 / 2 : ℝ) * j) * |x - y|) :=
            mul_le_mul_of_nonneg_right hRspace
              (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
                (abs_nonneg _))
          _ = _ := by ring
      calc
        _ ≤ R * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * δ ^ (1 / 2 : ℝ) +
            R * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) * |x - y| :=
          add_le_add htime hspace'
        _ = _ := by ring

/-- Proposition 10.1, Steps 3–4 (grids, Borel–Cantelli via invariance; I7 with Corollary 9.2). -/
theorem ae_mem_contSet (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (L : ℝ) (hL : 0 < L) :
    ∀ᵐ φ ∂gibbs p L, φ ∈ contSet p L := by
  classical
  let hprob : IsProbabilityMeasure (gibbs p L) :=
    (gibbs_characterization p L (by linarith) hL).1
  obtain ⟨A₀, _, hA₀, hGlobal⟩ := exists_globalDomain p hp3 hp5 L hL
  have hA₀ae : ∀ᵐ φ ∂gibbs p L, φ ∈ A₀ := by
    rw [ae_iff]
    convert hA₀ using 1
  obtain ⟨C, hC, htail⟩ := gibbs_tail_solBlock p hp3 hp5 L hL
  let X : ℕ → C(ℝ, ℂ) → ℝ × ℝ → ℂ := fun j φ z => solBlock p L j z.1 z.2 φ
  have hTae (T : ℕ) : ∀ᵐ φ ∂gibbs p L,
      (∑' j, ⨆ t ∈ Set.Icc (-(T + 1 : ℝ)) (T + 1),
        ⨆ x ∈ Set.Icc 0 (2 * Real.pi * L), ‖X j φ (t, x)‖ₑ) < ⊤ := by
    let T' : ℝ := (T : ℝ) + 1
    let R : C(ℝ, ℂ) → ℝ := fun φ =>
      if hφ : φ ∈ A₀ then
        Classical.choose
          (HasGlobalSol.solBlock_increment_le hp3 hp5 hL (hGlobal φ hφ) T'
            (by dsimp [T']; positivity))
      else 0
    have hTnonneg : 0 ≤ T' := by dsimp [T']; positivity
    have hmod : ∀ᵐ φ ∂gibbs p L, ∀ j : ℕ, ∀ t ∈ Set.Icc (-T') T',
        ∀ s ∈ Set.Icc (-T') T', ∀ x ∈ Set.Icc 0 (2 * Real.pi * L),
        ∀ y ∈ Set.Icc 0 (2 * Real.pi * L), |t - s| ≤ 1 →
          ‖X j φ (t, x) - X j φ (s, y)‖ ≤
            R φ * (2 : ℝ) ^ ((5 / 2 : ℝ) * j) *
              (|t - s| ^ (1 / 2 : ℝ) + |x - y|) := by
      filter_upwards [hA₀ae] with φ hφA
      dsimp [R]
      rw [dite_eq_left hφA]
      dsimp only [X]
      intro j t ht s hs x hx y hy hts
      exact Classical.choose_spec
        (HasGlobalSol.solBlock_increment_le hp3 hp5 hL (hGlobal φ hφA) T'
          (by dsimp [T']; positivity)) j t ht s hs x y hts
    have htail' : ∀ j : ℕ, ∀ t ∈ Set.Icc (-T') T',
        ∀ x ∈ Set.Icc 0 (2 * Real.pi * L), ∀ lam : ℝ, 0 < lam →
          gibbs p L {φ | lam < ‖X j φ (t, x)‖} ≤
            ENNReal.ofReal (C * Real.exp (-(lam ^ 2 * (2 : ℝ) ^ j / C))) := by
      intro j t ht x hx lam hlam
      exact htail.1 j t x lam hlam
    have hsum := @ae_tsum_iSup_blocks_lt_top (C(ℝ, ℂ)) inferInstance (gibbs p L) hprob
      T' (2 * Real.pi * L) (5 / 2) (1 / 2) C hTnonneg (by positivity) (by norm_num)
      (by norm_num) (by norm_num) hC X R hmod htail'
    simpa only [T'] using hsum
  have hforall : ∀ᵐ φ ∂gibbs p L, ∀ T : ℕ,
      ∑' j, blockSupQ p L T j φ < ⊤ := by
    rw [ae_all_iff]
    intro T
    filter_upwards [hTae T] with φ hsum
    have hle (j : ℕ) : blockSupQ p L T j φ ≤
        ⨆ t ∈ Set.Icc (-((T : ℝ) + 1)) ((T : ℝ) + 1),
          ⨆ x ∈ Set.Icc 0 (2 * Real.pi * L), ‖X j φ (t, x)‖ₑ := by
      unfold blockSupQ
      apply iSup_le
      intro q
      apply iSup_le
      intro hq
      have htm : (q.1 : ℝ) ∈ Set.Icc (-((T : ℝ) + 1)) ((T : ℝ) + 1) := by
        constructor
        · have hlow := hq.1.1
          linarith
        · have hupp := hq.1.2
          linarith
      have hxm : (q.2 : ℝ) ∈ Set.Icc 0 (2 * Real.pi * L) := hq.2
      exact le_iSup_of_le (q.1 : ℝ) (le_iSup_of_le htm
        (le_iSup_of_le (q.2 : ℝ) (le_iSup_of_le hxm le_rfl)))
    apply (tsum_le_tsum hle).trans_lt hsum
  exact hforall

private theorem solBlock_enorm_le_blockSupQ {p L T : ℝ} (hT : 0 < T) (hL : 0 < L)
    (j : ℕ) (φ : C(ℝ, ℂ))
    (hcont : Continuous fun z : ℝ × ℝ ↦ solBlock p L j z.1 z.2 φ)
    {t x : ℝ} (ht : t ∈ Set.Icc (-T) T) (hx : x ∈ Set.Icc 0 (2 * Real.pi * L)) :
    ‖solBlock p L j t x φ‖ₑ ≤ blockSupQ p L T j φ := by
  classical
  let U : Set (ℝ × ℝ) := Set.Ioo (-T) T ×ˢ Set.Ioo 0 (2 * Real.pi * L)
  let S : Set (ℝ × ℝ) := Set.range (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ)))
  have hS : Dense S :=
    Rat.isDenseEmbedding_coe_real.prodMap Rat.isDenseEmbedding_coe_real |>.dense
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUclose : U ⊆ closure (U ∩ S) := hS.open_subset_closure_inter hU
  have hclose : closure U ⊆ closure (U ∩ S) := closure_minimal hUclose isClosed_closure
  have hrect : (t, x) ∈ closure U := by
    dsimp only [U]
    rw [closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by positivity)]
    exact ⟨ht, hx⟩
  let f : ℝ × ℝ → ℝ≥0∞ := fun z => ‖solBlock p L j z.1 z.2 φ‖ₑ
  have hf : Continuous f := hcont.enorm
  let B : ℝ≥0∞ := blockSupQ p L T j φ
  have hsub : U ∩ S ⊆ {z | f z ≤ B} := by
    rintro z ⟨hzU, ⟨q, hq⟩⟩
    have hq1 : (q.1 : ℝ) = z.1 := congrArg Prod.fst hq
    have hq2 : (q.2 : ℝ) = z.2 := congrArg Prod.snd hq
    have hqmem : (q.1 : ℝ) ∈ Set.Icc (-T) T ∧
        (q.2 : ℝ) ∈ Set.Icc 0 (2 * Real.pi * L) := by
      constructor
      · rw [hq1]
        exact Set.Ioo_subset_Icc_self hzU.1
      · rw [hq2]
        exact Set.Ioo_subset_Icc_self hzU.2
    have heq : f z = ‖solBlock p L j (q.1 : ℝ) (q.2 : ℝ) φ‖ₑ := by
      simp only [f, hq1, hq2]
    change f z ≤ B
    rw [heq]
    change ‖solBlock p L j (q.1 : ℝ) (q.2 : ℝ) φ‖ₑ ≤ blockSupQ p L T j φ
    unfold blockSupQ
    exact le_iSup_of_le q (le_iSup_of_le hqmem le_rfl)
  have hclosed : IsClosed {z | f z ≤ B} := isClosed_Iic.preimage hf
  have hbound : (t, x) ∈ {z | f z ≤ B} :=
    hclosed.closure_subset_iff.mpr hsub (hclose hrect)
  simpa only [Set.mem_ofPred_eq, f, B] using hbound

private theorem synthB_modes_eq_sum_blocks (L : ℝ) (hL : 0 < L) (m : ℕ)
    (c : ℤ → ℂ) :
    synthB L (modes L (2 ^ m)) c =
      ∑ j ∈ Finset.range (m + 1), synthB L (blockModes L j) c := by
  classical
  obtain ⟨he, hd⟩ := modes_pow_eq_biUnion L hL m
  unfold synthB
  conv_lhs => rw [he, Finset.sum_biUnion hd]

/-- Proposition 10.1, Step 5 (uniform sum of the series): the continuous representative. -/
theorem HasGlobalSol.exists_continuous_sum {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L)
    {φ : C(ℝ, ℂ)} (hφ : HasGlobalSol p L φ) (hc : φ ∈ contSet p L) :
    ∃ v : C(ℝ × ℝ, ℂ), (∀ t x, HasSum (fun j ↦ solBlock p L j t x φ) (v (t, x))) ∧
      (∀ t x, v (t, x + 2 * Real.pi * L) = v (t, x)) ∧
      (∀ t k, coeff L k (fun x ↦ v (t, x)) = solCoeff p L t φ k) ∧
      ∀ x, v (0, x) = φ x := by
  classical
  let F : ℕ → ℝ × ℝ → ℂ := fun j z => solBlock p L j z.1 z.2 φ
  let g : ℝ × ℝ → ℂ := fun z => ∑' j, F j z
  have hcontF (j : ℕ) : Continuous (F j) := by
    dsimp [F]
    exact HasGlobalSol.continuous_solBlock hp3 hp5 hL hφ j
  have hsumLoc : HasSumLocallyUniformly F g := by
    apply hasSumLocallyUniformly_of_forall_compact
    intro K hK
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (continuous_fst.norm.continuousOn)
    obtain ⟨N, hN⟩ := exists_nat_gt B
    let Tn : ℝ := ((N + 1 : ℕ) : ℝ)
    let u : ℕ → ℝ := fun j => (blockSupQ p L Tn j φ).toReal
    have hfin := hc (N + 1)
    have hfin' : (∑' j, blockSupQ p L Tn j φ) < ⊤ := by
      simpa only [Tn, Nat.cast_add, Nat.cast_one] using hfin
    have hu : Summable u := by
      exact ENNReal.summable_toReal (ne_of_lt hfin')
    apply HasSumUniformlyOn.of_norm_le_summable hu
    intro j z hz
    have hcoord : |z.1| ≤ B := by
      have hb := hB z hz
      simpa only [Real.norm_eq_abs, abs_abs] using hb
    have ht : z.1 ∈ Set.Icc (-Tn) Tn := by
      constructor
      · have hB' : -B ≤ z.1 := (abs_le.mp hcoord).1
        have hN' : (N : ℝ) ≤ Tn := by dsimp [Tn]; exact_mod_cast Nat.le_succ N
        linarith
      · have hB' : z.1 ≤ B := (abs_le.mp hcoord).2
        have hN' : B < Tn := by
          dsimp [Tn]
          push_cast
          linarith [hN]
        linarith
    have hperBlock : Function.Periodic
        (fun x => solBlock p L j z.1 x φ) (2 * Real.pi * L) := by
      intro x
      change solBlock p L j z.1 (x + 2 * Real.pi * L) φ = solBlock p L j z.1 x φ
      simp only [solBlock_eq_synthB]
      exact periodic_synthB L hL _ _ x
    obtain ⟨y, hy, hxy⟩ := hperBlock.exists_mem_Ico₀ (by positivity) z.2
    have hy' : y ∈ Set.Icc 0 (2 * Real.pi * L) := ⟨hy.1, hy.2.le⟩
    have hnorm := solBlock_enorm_le_blockSupQ (by dsimp [Tn]; positivity) hL j φ
      (hcontF j) ht hy'
    have htop : blockSupQ p L Tn j φ < ⊤ :=
      (le_tsum (fun i => blockSupQ p L Tn i φ) j).trans_lt hfin'
    have hreal := ENNReal.toReal_mono (ne_of_lt htop) hnorm
    have heq : ‖F j z‖ = ‖solBlock p L j z.1 y φ‖ := by
      dsimp [F]
      rw [← hxy]
    simpa only [u, toReal_enorm, heq] using hreal
  have hcontg : Continuous g :=
    hsumLoc.tendstoLocallyUniformly_finsetRange.continuous
      (Filter.Frequently.of_forall fun n => by
        apply continuous_finsetSum
        intro j hj
        exact hcontF j)
  let v : C(ℝ × ℝ, ℂ) := ⟨g, hcontg⟩
  have hsum (t x : ℝ) : HasSum (fun j => solBlock p L j t x φ) (v (t, x)) := by
    have h := hsumLoc.hasSum (x := (t, x))
    simpa only [F, g, v, ContinuousMap.coe_mk] using h
  have hper (t x : ℝ) : v (t, x + 2 * Real.pi * L) = v (t, x) := by
    have hblock (j : ℕ) :
        F j (t, x + 2 * Real.pi * L) = F j (t, x) := by
      dsimp [F]
      simp only [solBlock_eq_synthB]
      exact periodic_synthB L hL _ _ x
    change (∑' j, F j (t, x + 2 * Real.pi * L)) = ∑' j, F j (t, x)
    exact tsum_congr hblock
  have hvCoeff (t : ℝ) (k : ℤ) :
      coeff L k (fun x => v (t, x)) = solCoeff p L t φ k := by
    let S : ℕ → C(ℝ, ℂ) := fun n =>
      ⟨fun x => ∑ j ∈ Finset.range (n + 1), F j (t, x), by
        apply continuous_finsetSum
        intro j hj
        exact (hcontF j).comp (continuous_const.prodMk continuous_id)⟩
    let V : C(ℝ, ℂ) := ⟨fun x => v (t, x), hcontg.comp
      (continuous_const.prodMk continuous_id)⟩
    have hlocal := hsumLoc.tendstoLocallyUniformly_finsetRange.comp
      (fun x => (t, x)) (continuous_const.prodMk continuous_id)
    have hlocal' : TendstoLocallyUniformly
        (fun n x => ∑ i ∈ Finset.range (n + 1), F i (t, x))
        (fun x => g (t, x)) atTop := by
      intro U hU x
      obtain ⟨s, hs, hevent⟩ := hlocal U hU x
      exact ⟨s, hs, (tendsto_add_atTop_nat 1).eventually hevent⟩
    have hraw : Tendsto S atTop (𝓝 V) := by
      apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
      exact hlocal'
    have hseq : Tendsto S atTop (𝓝 V) := hraw
    have hcoefflim : Tendsto (fun n => coeff L k (S n)) atTop (𝓝 (coeff L k V)) :=
      (continuous_coeff L k).continuousAt.tendsto.comp hseq
    have hpartial (m : ℕ) : S m =
        (synthB L (modes L (2 ^ m)) (fun k => solCoeff p L t φ k)).toContinuousMap := by
      apply ContinuousMap.ext
      intro x
      simp only [S, ContinuousMap.coe_mk, BoundedContinuousFunction.coe_toContinuousMap, F]
      calc
        ∑ j ∈ Finset.range (m + 1), solBlock p L j t x φ =
            ∑ j ∈ Finset.range (m + 1), synthB L (blockModes L j)
              (fun k => solCoeff p L t φ k) x := by
          apply Finset.sum_congr rfl
          intro j hj
          exact solBlock_eq_synthB p L j t x φ
        _ = synthB L (modes L (2 ^ m)) (fun k => solCoeff p L t φ k) x := by
          simpa only [FunLike.coe_sum, Finset.sum_apply] using
            congrArg (fun f : ℝ →ᵇ ℂ => f x)
              (synthB_modes_eq_sum_blocks L hL m _).symm
    have hpow : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hevent : ∀ᶠ m : ℕ in atTop, |(k : ℝ) / L| < (2 : ℝ) ^ m :=
      hpow.eventually (eventually_gt_atTop |(k : ℝ) / L|)
    have heq (m : ℕ) (hm : |(k : ℝ) / L| < (2 : ℝ) ^ m) :
        coeff L k (S m) = solCoeff p L t φ k := by
      rw [hpartial]
      change coeff L k (synthB L (modes L (2 ^ m))
        (fun k => solCoeff p L t φ k)) = solCoeff p L t φ k
      have hk : k ∈ modes L (2 ^ m) := (mem_modes L _ hL k).2 hm
      rw [coeff_synthB L hL]
      rw [ite_eq_left hk]
    have hseqCoeff : ∀ᶠ n : ℕ in atTop, coeff L k (S n) = solCoeff p L t φ k := by
      filter_upwards [hevent] with m hm
      exact heq m hm
    have hlim := tendsto_nhds_unique hcoefflim
      (tendsto_const_nhds.congr' (hseqCoeff.mono fun n hn => hn.symm))
    simpa only [V, ContinuousMap.coe_mk] using hlim
  obtain ⟨hperφ, hφN, u, w, hu⟩ := hφ
  have hinitCoeff (k : ℤ) : solCoeff p L 0 φ k = coeff L k φ := by
    calc
      solCoeff p L 0 φ k = hcoeff L (u 0) k :=
        (IsStrongSol.tendsto_galCoeff hp3 hp5 hL hφN hu 0 k).2
      _ = hcoeff L (toHsig L φ) k := by rw [hu.apply_initial]
      _ = coeff L k φ := (toHsig_spec L φ hφN).1 k
  have hslicePeriod : Function.Periodic (fun x => v (0, x)) (2 * Real.pi * L) :=
    fun x => hper 0 x
  have hsliceEq := eq_of_coeff_eq L hL (fun x => v (0, x)) φ
    (hcontg.comp (continuous_const.prodMk continuous_id)) φ.continuous hslicePeriod hperφ
    (fun k => (hvCoeff 0 k).trans (hinitCoeff k))
  refine ⟨v, ?_, hper, hvCoeff, ?_⟩
  · intro t x
    exact hsum t x
  · intro x
    exact congrFun hsliceEq x

/-- Lemma 10.2 (`C¹` coefficients of the continuous representative). -/
theorem HasGlobalSol.hasDerivAt_coeff {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L)
    {φ : C(ℝ, ℂ)} (hφ : HasGlobalSol p L φ) (v : C(ℝ × ℝ, ℂ))
    (hper : ∀ t x, v (t, x + 2 * Real.pi * L) = v (t, x))
    (hv : ∀ t k, coeff L k (fun x ↦ v (t, x)) = solCoeff p L t φ k) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ coeff L k fun x ↦ v (s, x))
      (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * coeff L k (fun x ↦ v (t, x))) -
        Complex.I * coeff L k (fun x ↦ nlsNonlin p (v (t, x)))) t := by
  classical
  obtain ⟨hperφ, hφN, u, w, hu⟩ := hφ
  have hVcoeff (s : ℝ) (j : ℤ) : coeff L j (fun x ↦ v (s, x)) = hcoeff L (u s) j :=
    (hv s j).trans (IsStrongSol.tendsto_galCoeff hp3 hp5 hL hφN hu s j).2
  let nlsV : C(ℝ × ℝ, ℂ) :=
    ⟨fun z ↦ nlsNonlin p (v z),
      (continuous_nlsNonlin p (by linarith)).comp v.continuous⟩
  have hcoeffVcont : Continuous (fun s ↦ coeff L k (fun x ↦ v (s, x))) :=
    (continuous_coeff L k).comp v.curry.continuous
  have hcoeffNcont : Continuous
      (fun s ↦ coeff L k (fun x ↦ nlsNonlin p (v (s, x)))) := by
    convert (continuous_coeff L k).comp nlsV.curry.continuous using 1
    funext s
    rfl
  let G : ℝ → ℂ := fun s ↦
    -(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * coeff L k (fun x ↦ v (s, x))) -
      Complex.I * coeff L k (fun x ↦ nlsNonlin p (v (s, x)))
  have hGcont : Continuous G := by
    dsimp [G]
    exact (continuous_const.mul hcoeffVcont).neg.sub (continuous_const.mul hcoeffNcont)
  have hstrongDiff (s t : ℝ) : hcoeff L (u t) k - hcoeff L (u s) k =
      ∫ r in s..t,
        (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * hcoeff L (u r) k) -
          Complex.I * coeff L k (fun x ↦ nlsNonlin p (w r x))) := by
    have h := (hu.coeff_eq hp3 hp5 hL Set.ordConnected_univ k).2.2.2 s
      (Set.mem_univ s) t (Set.mem_univ t)
    simpa only [Set.indicator_of_mem (Set.mem_univ k)] using h
  have hsliceEq (r : ℝ) (hwrper : Function.Periodic (w r) (2 * Real.pi * L))
      (hr : ∀ j, coeff L j (w r) = hcoeff L (u r) j) :
      (w r : ℝ → ℂ) = fun x ↦ v (r, x) := by
    apply eq_of_coeff_eq L hL (w r) (fun x ↦ v (r, x)) (w r).continuous
      (v.continuous.comp (continuous_const.prodMk continuous_id)) hwrper (hper r)
    intro j
    exact (hr j).trans (hVcoeff r j).symm
  have hInt (s t : ℝ) :
      ∫ r in s..t, G r =
        ∫ r in s..t,
          (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * hcoeff L (u r) k) -
            Complex.I * coeff L k (fun x ↦ nlsNonlin p (w r x))) := by
    have hIcc : Set.uIoc s t ⊆ Set.Icc (min s t) (max s t) := by
      simpa only [Set.Icc_min_max] using
        (Set.uIoc_subset_uIcc : Set.uIoc s t ⊆ Set.uIcc s t)
    have hrep := hu.2.1 (min s t) (max s t) (Set.subset_univ _)
    have hae := ae_mono (Measure.restrict_mono_set volume hIcc) hrep.2.2.2.2
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [hae] with r hr
    have heq := hsliceEq r (hrep.2.1 r) hr
    dsimp [G]
    rw [hVcoeff r k, heq]
  have hcoeffDiff (s t : ℝ) :
      coeff L k (fun x ↦ v (t, x)) - coeff L k (fun x ↦ v (s, x)) =
        ∫ r in s..t, G r := by
    rw [hVcoeff t k, hVcoeff s k]
    calc
      hcoeff L (u t) k - hcoeff L (u s) k = _ := hstrongDiff s t
      _ = ∫ r in s..t, G r := (hInt s t).symm
  have hprimitive (s : ℝ) :
      coeff L k (fun x ↦ v (s, x)) =
        coeff L k (fun x ↦ v (0, x)) + ∫ r in (0 : ℝ)..s, G r := by
    have h := hcoeffDiff 0 s
    exact (sub_eq_iff_eq_add.mp h).trans (by rw [add_comm])
  have hGderiv : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, G r) (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hGcont.intervalIntegrable 0 t)
      hGcont.aestronglyMeasurable.stronglyMeasurableAtFilter hGcont.continuousAt
  have hresult := hGderiv.const_add (coeff L k (fun x ↦ v (0, x)))
  have hfun : (fun s ↦ coeff L k (fun x ↦ v (s, x))) =
      fun s ↦ coeff L k (fun x ↦ v (0, x)) + ∫ r in (0 : ℝ)..s, G r := by
    funext s
    exact hprimitive s
  rw [hfun]
  exact hresult

end InfiniteVolume.Periodic

end
