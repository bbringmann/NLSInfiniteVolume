module

public import InfiniteVolume.LittlewoodPaley.Kernel
public import InfiniteVolume.LittlewoodPaley.Norms
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Littlewood–Paley operators

`P_{≤N}`, the dyadic blocks `P_{2^j}`, their symbols, `P_{<2^j}` and `P_{≥2^j}` (source
(2.3)–(2.4), lines 197–211).
-/

@[expose] public section

open MeasureTheory
open Filter
open Topology
open scoped ENNReal

namespace InfiniteVolume

/-- `P_{≤N} f = K_{≤N} * f` (source (2.4)), for real `N > 0` (Bochner integral; `0` when not
integrable, harmless because every estimate carries the weighted `L¹` norm in `[0, ∞]`).
-/
noncomputable def lowPass (N : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, lpKernel N (x - y) * f y

/-- Dyadic block `P_{2^j}`: `P_1 = P_{≤1}`, `P_{2^{j+1}} = P_{≤2^{j+1}} - P_{≤2^j}`
(source (2.3)). -/
noncomputable def lpBlock : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, f, x => lowPass 1 f x
  | j + 1, f, x => lowPass (2 ^ (j + 1)) f x - lowPass (2 ^ j) f x

/-- Dyadic symbol `ρ_{2^j}` (source (2.3), lines 198–201). -/
noncomputable def lpBlockSymbol : ℕ → ℝ → ℝ
  | 0, ξ => lpBump ξ
  | j + 1, ξ => lpBump (ξ / 2 ^ (j + 1)) - lpBump (ξ / 2 ^ j)

/-- `P_{<2^j} = ∑_{i < j} P_{2^i}` (source line 207). -/
noncomputable def lowFreq (j : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ i ∈ Finset.range j, lpBlock i f x

/-- `P_{≥2^j} = I - P_{<2^j}` (source line 207). -/
noncomputable def highFreq (j : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ := f x - lowFreq j f x

theorem lowFreq_zero (f : ℝ → ℂ) (x : ℝ) : lowFreq 0 f x = 0 := by
  simp [lowFreq]

theorem lowFreq_succ (j : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    lowFreq (j + 1) f x = lowPass (2 ^ j) f x := by
  induction j with
  | zero => simp [lowFreq, lpBlock]
  | succ j ih =>
      have hrec : lowFreq (j + 2) f x = lowFreq (j + 1) f x + lpBlock (j + 1) f x := by
        simp only [lowFreq, Finset.sum_range_succ]
      rw [hrec, ih]
      simp only [lpBlock]
      ring

theorem lowFreq_add_highFreq (j : ℕ) (f : ℝ → ℂ) : lowFreq j f + highFreq j f = f := by
  funext x
  simp [highFreq]

theorem abs_lpBlockSymbol_le (j : ℕ) (ξ : ℝ) : |lpBlockSymbol j ξ| ≤ 1 := by
  cases j with
  | zero =>
      simp only [lpBlockSymbol]
      rw [abs_le]
      exact ⟨by linarith [lpBump_nonneg ξ], lpBump_le_one ξ⟩
  | succ j =>
      simp only [lpBlockSymbol]
      have h₁ := lpBump_nonneg (ξ / 2 ^ (j + 1))
      have h₂ := lpBump_le_one (ξ / 2 ^ (j + 1))
      have h₃ := lpBump_nonneg (ξ / 2 ^ j)
      have h₄ := lpBump_le_one (ξ / 2 ^ j)
      rw [abs_le]
      constructor <;> linarith

theorem lpBlockSymbol_eq_zero (j : ℕ) (ξ : ℝ)
    (h : 9 / 8 * 2 ^ j ≤ |ξ| ∨ (j ≠ 0 ∧ |ξ| ≤ 2 ^ j / 2)) : lpBlockSymbol j ξ = 0 := by
  cases j with
  | zero =>
      simp only [lpBlockSymbol]
      rcases h with h | ⟨h0, _⟩
      · have h' : (9 : ℝ) / 8 ≤ |ξ| := by simpa using h
        rw [lpBump_eq_zero h']
      · exact (h0 rfl).elim
  | succ j =>
      simp only [lpBlockSymbol]
      rcases h with hhigh | ⟨_, hlow⟩
      · have hp₁ : 0 < (2 : ℝ) ^ (j + 1) := by positivity
        have hp₀ : 0 < (2 : ℝ) ^ j := by positivity
        have hpow : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := by
          rw [pow_succ]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
        have hab₁ : |ξ / (2 : ℝ) ^ (j + 1)| = |ξ| / (2 : ℝ) ^ (j + 1) := by
          rw [abs_div, abs_of_pos hp₁]
        have hab₀ : |ξ / (2 : ℝ) ^ j| = |ξ| / (2 : ℝ) ^ j := by
          rw [abs_div, abs_of_pos hp₀]
        have hz₁ : (9 : ℝ) / 8 ≤ |ξ / (2 : ℝ) ^ (j + 1)| := by
          rw [hab₁]
          apply (le_div_iff₀ hp₁).2
          exact hhigh
        have hz₀ : (9 : ℝ) / 8 ≤ |ξ / (2 : ℝ) ^ j| := by
          rw [hab₀]
          apply (le_div_iff₀ hp₀).2
          calc
            (9 : ℝ) / 8 * (2 : ℝ) ^ j ≤ (9 : ℝ) / 8 * 2 ^ (j + 1) := by gcongr
            _ ≤ |ξ| := hhigh
        rw [lpBump_eq_zero hz₁, lpBump_eq_zero hz₀]
        ring
      · have hp₁ : 0 < (2 : ℝ) ^ (j + 1) := by positivity
        have hp₀ : 0 < (2 : ℝ) ^ j := by positivity
        have hab₁ : |ξ / (2 : ℝ) ^ (j + 1)| = |ξ| / (2 : ℝ) ^ (j + 1) := by
          rw [abs_div, abs_of_pos hp₁]
        have hab₀ : |ξ / (2 : ℝ) ^ j| = |ξ| / (2 : ℝ) ^ j := by
          rw [abs_div, abs_of_pos hp₀]
        have hbound₀ : |ξ| ≤ (2 : ℝ) ^ j := by
          rw [pow_succ] at hlow
          nlinarith
        have hone₁ : |ξ / (2 : ℝ) ^ (j + 1)| ≤ 1 := by
          rw [hab₁]
          apply (div_le_iff₀ hp₁).2
          rw [pow_succ]
          nlinarith
        have hone₀ : |ξ / (2 : ℝ) ^ j| ≤ 1 := by
          rw [hab₀]
          exact (div_le_iff₀ hp₀).2 (by simpa using hbound₀)
        rw [lpBump_eq_one hone₁, lpBump_eq_one hone₀]
        ring

theorem lowPass_exp (N : ℝ) (hN : 0 < N) (ξ x : ℝ) :
    lowPass N (fun y ↦ Complex.exp (Complex.I * ξ * y)) x =
      (lpBump (ξ / N) : ℂ) * Complex.exp (Complex.I * ξ * x) := by
  unfold lowPass
  let g : ℝ → ℂ := fun z => lpKernel N z * Complex.exp (Complex.I * ξ * (x - z))
  have hchange : (∫ y : ℝ, lpKernel N (x - y) * Complex.exp (Complex.I * ξ * y)) =
      ∫ z : ℝ, lpKernel N z * Complex.exp (Complex.I * ξ * (x - z)) := by
    simpa [g, Homeomorph.toMeasurableEquiv, Homeomorph.coe_subLeft, sub_sub_cancel] using
      (volume.measurePreserving_sub_left x).integral_comp'
        (f := (Homeomorph.subLeft x).toMeasurableEquiv) g
  have hexp (z : ℝ) : Complex.exp (Complex.I * ξ * (x - z)) =
      Complex.exp (Complex.I * ξ * x) * Complex.exp (-(Complex.I * ξ * z)) := by
    rw [show Complex.I * ξ * (x - z) = Complex.I * ξ * x - Complex.I * ξ * z by ring,
      Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
  calc
    (∫ y : ℝ, lpKernel N (x - y) * Complex.exp (Complex.I * ξ * y)) =
        ∫ z : ℝ, lpKernel N z * Complex.exp (Complex.I * ξ * (x - z)) := hchange
    _ = (∫ z : ℝ, lpKernel N z * Complex.exp (-(Complex.I * ξ * z))) *
          Complex.exp (Complex.I * ξ * x) := by
      rw [show (fun z : ℝ => lpKernel N z * Complex.exp (Complex.I * ξ * (x - z))) =
          (fun z => (lpKernel N z * Complex.exp (-(Complex.I * ξ * z))) *
            Complex.exp (Complex.I * ξ * x)) by
          funext z
          rw [hexp]
          ring]
      exact integral_mul_const _ _
    _ = (lpBump (ξ / N) : ℂ) * Complex.exp (Complex.I * ξ * x) := by
      rw [integral_lpKernel_mul_exp N hN ξ]

theorem lpBlock_exp (j : ℕ) (ξ x : ℝ) :
    lpBlock j (fun y ↦ Complex.exp (Complex.I * ξ * y)) x =
      (lpBlockSymbol j ξ : ℂ) * Complex.exp (Complex.I * ξ * x) := by
  cases j with
  | zero =>
      simpa [lpBlock, lpBlockSymbol] using lowPass_exp 1 (by norm_num) ξ x
  | succ j =>
      simp only [lpBlock, lpBlockSymbol]
      rw [lowPass_exp (2 ^ (j + 1)) (by positivity), lowPass_exp (2 ^ j) (by positivity)]
      push_cast
      ring

private lemma lowPass_eq_integral_kernelOne (N : ℝ) (hN : 0 < N)
    (f : ℝ → ℂ) (x : ℝ) :
    lowPass N f x = ∫ z : ℝ, lpKernelOne z * f (x - z / N) := by
  unfold lowPass
  let g : ℝ → ℂ := fun z => lpKernel N z * f (x - z)
  have hshift :
      (∫ y : ℝ, lpKernel N (x - y) * f y) = ∫ z : ℝ, lpKernel N z * f (x - z) := by
    simpa [g, Homeomorph.toMeasurableEquiv, Homeomorph.coe_subLeft, sub_sub_cancel] using
      (volume.measurePreserving_sub_left x).integral_comp'
        (f := (Homeomorph.subLeft x).toMeasurableEquiv) g
  rw [hshift]
  let h : ℝ → ℂ := fun z => lpKernelOne z * f (x - z / N)
  calc
    (∫ z : ℝ, lpKernel N z * f (x - z)) = ∫ z : ℝ, (N : ℝ) • h (N * z) := by
      apply integral_congr_ae
      filter_upwards with z
      dsimp [h, lpKernel]
      have hz : x - z = x - (N * z) / N := by field_simp [hN.ne']
      rw [hz]
      ring
    _ = (N : ℝ) • ∫ z : ℝ, h (N * z) := by rw [integral_smul]
    _ = (N : ℝ) • ((|N⁻¹| : ℝ) • ∫ z : ℝ, h z) := by
      rw [MeasureTheory.Measure.integral_comp_mul_left]
    _ = ∫ z : ℝ, h z := by
      have hfactor : N * |N⁻¹| = 1 := by
        rw [abs_of_pos (inv_pos.mpr hN)]
        field_simp [hN.ne']
      rw [smul_smul, hfactor, one_smul]

theorem tendsto_lowPass_atTop (f : ℝ → ℂ) (hf : Continuous f)
    (hb : ∃ B, ∀ y, ‖f y‖ ≤ B) (x : ℝ) :
    Tendsto (fun N : ℝ ↦ lowPass N f x) atTop (𝓝 (f x)) := by
  obtain ⟨B, hB⟩ := hb
  have hBnonneg : 0 ≤ B := le_trans (norm_nonneg (f 0)) (hB 0)
  let bound : ℝ → ℝ := fun z => ‖lpKernelOne z‖ * B
  have hbound : Integrable bound := by
    simpa [bound, mul_comm] using lpKernelOne.integrable.norm.const_mul B
  have hFmeas (N : ℝ) : AEStronglyMeasurable
      (fun z : ℝ => lpKernelOne z * f (x - z / N)) := by
    exact (by fun_prop : Continuous fun z : ℝ => lpKernelOne z * f (x - z / N)).aestronglyMeasurable
  have hFbound (N : ℝ) : ∀ᵐ z : ℝ, ‖lpKernelOne z * f (x - z / N)‖ ≤ bound z := by
    filter_upwards [] with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hFlim (z : ℝ) : Tendsto
      (fun N : ℝ => lpKernelOne z * f (x - z / N)) atTop
      (𝓝 (lpKernelOne z * f x)) := by
    have hinv : Tendsto (fun N : ℝ => z / N) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero : Tendsto (fun N : ℝ => N⁻¹) atTop (𝓝 0))
    have harg : Tendsto (fun N : ℝ => x - z / N) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.sub hinv
    have hfarg := hf.continuousAt.tendsto.comp harg
    simpa only [Function.comp_apply] using tendsto_const_nhds.mul hfarg
  have hDCT : Tendsto
      (fun N : ℝ => ∫ z : ℝ, lpKernelOne z * f (x - z / N)) atTop
      (𝓝 (∫ z : ℝ, lpKernelOne z * f x)) :=
    tendsto_integral_filter_of_dominated_convergence bound
      (Filter.Eventually.of_forall hFmeas)
      (Filter.Eventually.of_forall fun N => hFbound N)
      hbound
      (Filter.Eventually.of_forall hFlim)
  have hmass : ∫ z : ℝ, lpKernelOne z = 1 := by
    simpa [lpKernel] using integral_lpKernel 1 (by norm_num)
  have hlimit : ∫ z : ℝ, lpKernelOne z * f x = f x := by
    rw [integral_mul_const, hmass]
    simp
  have hevent' : (fun N : ℝ => ∫ z : ℝ, lpKernelOne z * f (x - z / N)) =ᶠ[atTop]
      fun N => lowPass N f x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    exact (lowPass_eq_integral_kernelOne N hN f x).symm
  have hDCT' := Filter.Tendsto.congr' hevent' hDCT
  simpa [hlimit] using hDCT'

private theorem continuousOn_lowPass_apply (N x T : ℝ) (hT : 0 < T) :
    ContinuousOn (fun φ : C(ℝ, ℂ) => lowPass N φ x)
      {φ | Function.Periodic (⇑φ) T} := by
  let S : Set C(ℝ, ℂ) := {φ | Function.Periodic (⇑φ) T}
  intro φ hφ
  change Tendsto (fun ψ : C(ℝ, ℂ) => lowPass N ψ x) (𝓝[S] φ)
    (𝓝 (lowPass N φ x))
  let l := 𝓝[S] φ
  have hid : Tendsto (fun ψ : C(ℝ, ℂ) => ψ) l (𝓝 φ) := by
    exact tendsto_id'.2 nhdsWithin_le_nhds
  have huniform : TendstoUniformlyOn (fun ψ : C(ℝ, ℂ) => ⇑ψ) (⇑φ) l
      (Set.Icc (0 : ℝ) T) :=
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hid)
      (Set.Icc (0 : ℝ) T) isCompact_Icc
  have hclose : ∀ᶠ ψ : C(ℝ, ℂ) in l,
      ∀ z ∈ Set.Icc (0 : ℝ) T, dist (φ z) (ψ z) < 1 :=
    (Metric.tendstoUniformlyOn_iff.mp huniform) 1 zero_lt_one
  have hbounded : Bornology.IsBounded (Set.range (⇑φ)) := by
    exact (Function.Periodic.isBounded_of_continuous hφ hT.ne' φ.continuous)
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hbounded
  have hφbound (y : ℝ) : ‖φ y‖ ≤ B := by
    have hy : φ y ∈ Set.range (⇑φ) := ⟨y, rfl⟩
    have hy' := hB hy
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy'
  have hBnonneg : 0 ≤ B := le_trans (norm_nonneg (φ 0)) (hφbound 0)
  have hK : Integrable (fun y : ℝ => lpKernel N (x - y)) := by
    exact ((volume.measurePreserving_sub_left x).integrable_comp
      (integrable_lpKernel N).aestronglyMeasurable).mpr (integrable_lpKernel N)
  have hkernel : Continuous (fun z : ℝ => lpKernel N z) := by
    change Continuous (fun z : ℝ => (N : ℂ) * lpKernelOne (N * z))
    exact continuous_const.mul
      ((SchwartzMap.continuous lpKernelOne).comp (continuous_const.mul continuous_id))
  let bound : ℝ → ℝ := fun y => ‖lpKernel N (x - y)‖ * (B + 1)
  have hbound : Integrable bound := by
    simpa [bound, mul_comm] using hK.norm.const_mul (B + 1)
  have hFmeas (ψ : C(ℝ, ℂ)) : AEStronglyMeasurable
      (fun y : ℝ => lpKernel N (x - y) * ψ y) := by
    have harg : Continuous (fun y : ℝ => x - y) := continuous_const.sub continuous_id
    have hKcont := hkernel.comp harg
    exact (hKcont.mul ψ.continuous).aestronglyMeasurable
  have hFbound : ∀ᶠ ψ : C(ℝ, ℂ) in l, ∀ᵐ y : ℝ,
      ‖lpKernel N (x - y) * ψ y‖ ≤ bound y := by
    filter_upwards [hclose, self_mem_nhdsWithin] with ψ hψ hψS
    filter_upwards [] with y
    have hd : ‖ψ y - φ y‖ ≤ 1 := by
      let d : ℝ → ℂ := fun z => ψ z - φ z
      have hdperiodic : Function.Periodic d T := by
        intro z
        dsimp [d]
        rw [hψS z, hφ z]
      have himage : d y ∈ d '' Set.uIcc (0 : ℝ) T := by
        have hrange : d y ∈ Set.range d := ⟨y, rfl⟩
        rw [← hdperiodic.image_uIcc hT.ne' 0] at hrange
        simpa [zero_add] using hrange
      rcases himage with ⟨z, hz, hzy⟩
      have hz' : z ∈ Set.Icc (0 : ℝ) T := by
        simpa only [Set.uIcc_of_le hT.le] using hz
      have hclose' := hψ z hz'
      have hnorm : ‖φ z - ψ z‖ < 1 := by
        simpa [dist_eq_norm] using hclose'
      change ‖d y‖ ≤ 1
      rw [← hzy]
      have hnorm' : ‖d z‖ < 1 := by simpa [d, norm_sub_rev] using hnorm
      exact hnorm'.le
    calc
      ‖lpKernel N (x - y) * ψ y‖ = ‖lpKernel N (x - y)‖ * ‖ψ y‖ := norm_mul _ _
      _ ≤ ‖lpKernel N (x - y)‖ * (B + 1) := by
        gcongr
        calc
          ‖ψ y‖ = ‖(ψ y - φ y) + φ y‖ := by congr 1; abel
          _ ≤ ‖ψ y - φ y‖ + ‖φ y‖ := norm_add_le _ _
          _ ≤ 1 + B := add_le_add hd (hφbound y)
          _ = B + 1 := by ring
  have hFlim (y : ℝ) : Tendsto
      (fun ψ : C(ℝ, ℂ) => lpKernel N (x - y) * ψ y) l
      (𝓝 (lpKernel N (x - y) * φ y)) := by
    have hev := (continuous_eval_const y).continuousAt.tendsto.comp hid
    simpa only [Function.comp_apply] using tendsto_const_nhds.mul hev
  have hDCT : Tendsto
      (fun ψ : C(ℝ, ℂ) => ∫ y : ℝ, lpKernel N (x - y) * ψ y) l
      (𝓝 (∫ y : ℝ, lpKernel N (x - y) * φ y)) :=
    tendsto_integral_filter_of_dominated_convergence bound
      (Filter.Eventually.of_forall hFmeas) hFbound hbound
      (Filter.Eventually.of_forall hFlim)
  simpa only [lowPass] using hDCT

theorem continuousOn_lpBlock_apply (j : ℕ) (x T : ℝ) (hT : 0 < T) :
    ContinuousOn (fun φ : C(ℝ, ℂ) ↦ lpBlock j φ x) {φ | Function.Periodic (⇑φ) T} := by
  cases j with
  | zero => simpa [lpBlock] using continuousOn_lowPass_apply 1 x T hT
  | succ j =>
      change ContinuousOn
        ((fun φ : C(ℝ, ℂ) => lowPass (2 ^ (j + 1)) (⇑φ) x) -
          (fun φ : C(ℝ, ℂ) => lowPass (2 ^ j) (⇑φ) x)) {φ | Function.Periodic (⇑φ) T}
      exact (continuousOn_lowPass_apply (2 ^ (j + 1)) x T hT).sub
        (continuousOn_lowPass_apply (2 ^ j) x T hT)

private theorem measurable_lowPass_apply (N x : ℝ) :
    Measurable (fun φ : C(ℝ, ℂ) => lowPass N φ x) := by
  have hkernel : Continuous (fun y : ℝ => lpKernel N y) := by
    change Continuous (fun y : ℝ => (N : ℂ) * lpKernelOne (N * y))
    exact continuous_const.mul
      ((SchwartzMap.continuous lpKernelOne).comp (continuous_const.mul continuous_id))
  have hcont : Continuous (fun p : C(ℝ, ℂ) × ℝ =>
      lpKernel N (x - p.2) * p.1 p.2) := by
    have hk : Continuous (fun p : C(ℝ, ℂ) × ℝ => lpKernel N (x - p.2)) :=
      hkernel.comp (continuous_const.sub continuous_snd)
    exact hk.mul continuous_eval
  change Measurable (fun φ : C(ℝ, ℂ) => ∫ y : ℝ, lpKernel N (x - y) * φ y)
  exact hcont.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_lpBlock_apply (j : ℕ) (x : ℝ) :
    Measurable (fun φ : C(ℝ, ℂ) ↦ lpBlock j φ x) := by
  cases j with
  | zero => simpa [lpBlock] using measurable_lowPass_apply 1 x
  | succ j =>
      change Measurable
        ((fun φ : C(ℝ, ℂ) => lowPass (2 ^ (j + 1)) (⇑φ) x) -
          (fun φ : C(ℝ, ℂ) => lowPass (2 ^ j) (⇑φ) x))
      exact (measurable_lowPass_apply (2 ^ (j + 1)) x).sub
        (measurable_lowPass_apply (2 ^ j) x)

private lemma lowFreq_step (k : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    lowFreq (k + 1) f x = lowFreq k f x + lpBlock k f x := by
  simp only [lowFreq, Finset.sum_range_succ]

private lemma lowFreq_add_tail (j n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    lowFreq (j + n) f x = lowFreq j f x +
      ∑ i ∈ Finset.range n, lpBlock (j + i) f x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.add_succ, lowFreq_step, ih, Finset.sum_range_succ]
      ring

private lemma tendsto_pow_shifted (j : ℕ) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (j + n)) atTop atTop := by
  apply Filter.tendsto_atTop_mono (f := fun n : ℕ => (2 : ℝ) ^ n)
    (g := fun n => (2 : ℝ) ^ (j + n))
  · intro n
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left n j)
  · exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem holderNorm_highFreq_le_tsum (j : ℕ) (f : ℝ → ℂ) (hf : Continuous f)
    (hb : ∃ B, ∀ y, ‖f y‖ ≤ B) (I : Set ℝ) :
    holderNorm 0 I (highFreq j f) ≤
      ∑' i : ℕ, holderNorm 0 I (lpBlock (j + i) f) := by
  have hpoint (x : ℝ) (hx : x ∈ I) :
      ‖highFreq j f x‖ₑ ≤ ∑' i : ℕ, holderNorm 0 I (lpBlock (j + i) f) := by
    have hpartTendstoX : Tendsto
        (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x) atTop
        (𝓝 (highFreq j f x)) := by
      have hlowX : Tendsto (fun n : ℕ => lowPass (2 ^ (j + n)) f x) atTop (𝓝 (f x)) :=
        (tendsto_lowPass_atTop f hf hb x).comp (tendsto_pow_shifted j)
      have hpartialX (n : ℕ) :
          (∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x) =
            lowPass (2 ^ (j + n)) f x - lowFreq j f x := by
        rw [show (∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x) =
            lowFreq (j + n + 1) f x - lowFreq j f x by
          have htel := lowFreq_add_tail j (n + 1) f x
          calc
            (∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x) =
                (lowFreq j f x + ∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x) -
                  lowFreq j f x := by ring
            _ = lowFreq (j + (n + 1)) f x - lowFreq j f x := by rw [← htel]
            _ = lowFreq (j + n + 1) f x - lowFreq j f x := by rw [Nat.add_assoc]]
        simpa [Nat.add_assoc] using (lowFreq_succ (j + n) f x)
      have hsub := hlowX.sub_const (lowFreq j f x)
      have heq : (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x) =ᶠ[atTop]
          fun n => lowPass (2 ^ (j + n)) f x - lowFreq j f x :=
        Filter.Eventually.of_forall hpartialX
      have h := Filter.Tendsto.congr' heq.symm hsub
      simpa [highFreq] using h
    apply le_of_tendsto' hpartTendstoX.enorm
    intro n
    calc
      ‖∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x‖ₑ ≤
          ∑ i ∈ Finset.range (n + 1), ‖lpBlock (j + i) f x‖ₑ := enorm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1), holderNorm 0 I (lpBlock (j + i) f) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [holderNorm_zero_eq]
        exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
      _ ≤ ∑' i : ℕ, holderNorm 0 I (lpBlock (j + i) f) := sum_le_tsum _
  rw [holderNorm_zero_eq]
  refine iSup_le fun x => iSup_le fun hx => hpoint x hx

end InfiniteVolume
