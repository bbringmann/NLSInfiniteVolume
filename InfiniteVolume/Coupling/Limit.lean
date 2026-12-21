module

public import InfiniteVolume.Coupling.Wasserstein
public import InfiniteVolume.Probability.Coupling
public import InfiniteVolume.Frozen.Defs.GibbsPM
public import InfiniteVolume.Frozen.Defs.HolderNorm
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The infinite-volume limit of the coupling

Glued chains of couplings of the dyadic Gibbs measures and their almost-sure limit: the limit
measure `μ` as the weak limit of `μ_{2^n}` (`.tex` line 81; Deviation 3 in
`docs/ERRATA-AND-DEVIATIONS.md`), the Wasserstein bound of Lemma 3.14 for the limit, and the tail
transfer used for Proposition 3.11 (Deviation 18).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace InfiniteVolume.Coupling

open InfiniteVolume.Stochastic

private theorem increment_bound (θ R : ℝ) (hθ : 0 ≤ θ) (f : C(ℝ, ℂ))
    (hf : ceNorm θ ⇑f ≠ ∞) (x : ℝ) (hx : x ∈ Icc (-R) R) :
    ‖f x‖ ≤ Real.exp (θ * R) * (ceNorm θ ⇑f).toReal := by
  have h := (le_iSup_of_le x (le_iSup_of_le hx le_rfl)).trans
    (iSup_Icc_le_ceNorm θ R hθ ⇑f)
  have ht : ENNReal.ofReal (Real.exp (θ * R)) * ceNorm θ ⇑f ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    toReal_enorm] using ENNReal.toReal_mono ht h

private theorem chain_series_continuous (θ : ℝ) (hθ : 0 ≤ θ) (f : ℕ → C(ℝ, ℂ))
    (hf : (∑' n, ceNorm θ (⇑(f (n + 1)) - ⇑(f n))) ≠ ∞) :
    Continuous (fun x => f 0 x + ∑' n, (f (n + 1) x - f n x)) := by
  have hs := ENNReal.summable_toReal hf
  have hb (R : ℝ) (n : ℕ) (x : ℝ) (hx : x ∈ Icc (-R) R) :
      ‖f (n + 1) x - f n x‖ ≤
        Real.exp (θ * R) * (ceNorm θ (⇑(f (n + 1)) - ⇑(f n))).toReal := by
    exact increment_bound θ R hθ (f (n + 1) - f n)
      (ne_top_of_tsum_ne_top hf n) x hx
  apply (f 0).continuous.add
  rw [continuous_iff_continuousAt]
  intro x
  have hcont := continuousOn_tsum
    (fun n => ((f (n + 1)).continuous.sub (f n).continuous).continuousOn)
    (hs.mul_left (Real.exp (θ * (|x| + 1)))) (hb (|x| + 1))
  exact hcont.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le x])
    (by linarith [le_abs_self x]))

private def chainSeries (θ : ℝ) (hθ : 0 ≤ θ) (f : ℕ → C(ℝ, ℂ))
    (hf : (∑' n, ceNorm θ (⇑(f (n + 1)) - ⇑(f n))) ≠ ∞) : C(ℝ, ℂ) :=
  ⟨fun x => f 0 x + ∑' n, (f (n + 1) x - f n x), chain_series_continuous θ hθ f hf⟩

private theorem chainSeries_tendsto (θ : ℝ) (hθ : 0 ≤ θ) (f : ℕ → C(ℝ, ℂ))
    (hf : (∑' n, ceNorm θ (⇑(f (n + 1)) - ⇑(f n))) ≠ ∞) :
    Tendsto f atTop (𝓝 (chainSeries θ hθ f hf)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_le
  have hbound (n : ℕ) (x : ℝ) (hx : x ∈ K) :
      ‖f (n + 1) x - f n x‖ ≤
        Real.exp (θ * R) * (ceNorm θ (⇑(f (n + 1)) - ⇑(f n))).toReal := by
    apply increment_bound θ R hθ (f (n + 1) - f n)
      (ne_top_of_tsum_ne_top hf n) x
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hRK x hx)
  have hu := tendstoUniformlyOn_tsum_nat
    ((ENNReal.summable_toReal hf).mul_left (Real.exp (θ * R))) hbound
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with n hn x hx
  have heq (n : ℕ) : (∑ k ∈ Finset.range n, (f (k + 1) x - f k x)) =
      f n x - f 0 x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; abel
  simpa only [chainSeries, ContinuousMap.coe_mk, heq, dist_eq_norm,
    show f 0 x + (∑' k, (f (k + 1) x - f k x)) - f n x =
      (∑' k, (f (k + 1) x - f k x)) - (f n x - f 0 x) by abel] using hn x hx

private theorem chain_tail (θ : ℝ) (f : ℕ → C(ℝ, ℂ)) (g : C(ℝ, ℂ))
    (hg : Tendsto f atTop (𝓝 g)) (n : ℕ) :
    ceNorm θ (⇑g - ⇑(f n)) ≤ ∑' k, ceNorm θ (⇑(f (n + k + 1)) - ⇑(f (n + k))) := by
  have hfin (j : ℕ) : ceNorm θ (⇑(f (n + j)) - ⇑(f n)) ≤
      ∑ k ∈ Finset.range j, ceNorm θ (⇑(f (n + k + 1)) - ⇑(f (n + k))) := by
    induction j with
    | zero => simp [ceNorm]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have heq : (⇑(f (n + (j + 1))) - ⇑(f n)) =
          (⇑(f (n + j)) - ⇑(f n)) + (⇑(f (n + j + 1)) - ⇑(f (n + j))) := by
        funext x
        simp only [Pi.sub_apply, Pi.add_apply, Nat.add_assoc]
        abel
      rw [heq]
      exact (ceNorm_add_le θ _ _).trans (add_le_add ih le_rfl)
  have hpoint (x : ℝ) : Tendsto (fun j => f (n + j) x - f n x) atTop (𝓝 (g x - f n x)) :=
    by simpa only [Function.comp_def, Nat.add_comm] using
      (((continuous_eval_const x).tendsto g).comp
        (hg.comp (tendsto_add_atTop_nat n))).sub_const (f n x)
  apply (ceNorm_le_liminf θ _ _ hpoint).trans
  apply liminf_le_of_frequently_le'
  exact Filter.Eventually.frequently (Eventually.of_forall fun j =>
    (hfin j).trans (sum_le_tsum (Finset.range j)))

/-- The chain limit: glued adjacent couplings with summable `CE^θ`-costs converge almost surely in
`C(ℝ, ℂ)`, with the tail rate in `CE^θ`. -/
theorem exists_chain_limit (θ : ℝ) (hθ : 0 ≤ θ) (ν : ℕ → Measure C(ℝ, ℂ))
    [∀ n, IsProbabilityMeasure (ν n)] (γ : ℕ → Measure (C(ℝ, ℂ) × C(ℝ, ℂ)))
    (hγ : ∀ n, IsCoupling (ν (n + 1)) (ν n) (γ n)) (ε : ℕ → ℝ) (hε0 : ∀ n, 0 ≤ ε n)
    (hεs : Summable ε) (hcost : ∀ n, ∫⁻ q, ceNorm θ (⇑q.1 - ⇑q.2) ∂γ n ≤ ENNReal.ofReal (ε n)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (X : ℕ → Ω → C(ℝ, ℂ)) (Y : Ω → C(ℝ, ℂ)), (∀ n, Measurable (X n)) ∧ Measurable Y ∧
        (∀ n, P.map (X n) = ν n) ∧ (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) ∧
        ∀ n, ∫⁻ ω, ceNorm θ (⇑(Y ω) - ⇑(X n ω)) ∂P ≤ ENNReal.ofReal (∑' k, ε (n + k)) := by
  classical
  obtain ⟨Q, hQ, hlaw, hpair⟩ := exists_glued_chain ν γ hγ
  let _ := hQ
  let cost (n : ℕ) (ω : ℕ → C(ℝ, ℂ)) := ceNorm θ (⇑(ω (n + 1)) - ⇑(ω n))
  have hcoord (n : ℕ) : Measurable (fun ω : ℕ → C(ℝ, ℂ) => ω n) :=
    measurable_pi_apply n
  have hm (n : ℕ) : Measurable (cost n) := by
    change Measurable (fun ω : ℕ → C(ℝ, ℂ) => ceNorm θ (⇑(ω (n + 1)) - ⇑(ω n)))
    convert (measurable_ceNorm_sub θ).comp ((hcoord (n + 1)).prodMk (hcoord n)) using 1
    funext ω
    rfl
  have hc (n : ℕ) : ∫⁻ ω, cost n ω ∂Q ≤ ENNReal.ofReal (ε n) := by
    have heq := lintegral_map (measurable_ceNorm_sub θ)
      ((hcoord (n + 1)).prodMk (hcoord n)) (μ := Q)
    rw [hpair n] at heq
    exact heq.symm.le.trans (hcost n)
  have hint : ∫⁻ ω, ∑' n, cost n ω ∂Q ≤ ENNReal.ofReal (∑' n, ε n) := by
    rw [lintegral_tsum (fun n => (hm n).aemeasurable), ENNReal.ofReal_tsum_of_nonneg hε0 hεs]
    exact tsum_le_tsum hc
  let good : Set (ℕ → C(ℝ, ℂ)) := {ω | (∑' n, cost n ω) ≠ ∞}
  have hgood : MeasurableSet good :=
    (measurableSet_eq_fun (Measurable.tsum hm) measurable_const).compl
  have haegood : ∀ᵐ ω ∂Q, ω ∈ good :=
    (ae_lt_top (Measurable.tsum hm) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hint)).mono
      fun _ h => ne_of_lt h
  let Y (ω : ℕ → C(ℝ, ℂ)) : C(ℝ, ℂ) :=
    if h : ω ∈ good then chainSeries θ hθ ω h else 0
  have hY : Measurable Y := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have heq : (fun ω => Y ω x) = fun ω =>
        if ω ∈ good then ω 0 x + ∑' n, (ω (n + 1) x - ω n x) else 0 := by
      funext ω
      dsimp only [Y]
      split_ifs <;> rfl
    rw [heq]
    apply Measurable.ite hgood
    · apply Measurable.add
      · exact (continuous_eval_const x).measurable.comp (measurable_pi_apply 0)
      · apply Measurable.tsum
        intro n
        exact ((continuous_eval_const x).measurable.comp
          (measurable_pi_apply (n + 1))).sub
            ((continuous_eval_const x).measurable.comp (measurable_pi_apply n))
    · exact measurable_const
  have hlim : ∀ᵐ ω ∂Q, Tendsto ω atTop (𝓝 (Y ω)) := by
    filter_upwards [haegood] with ω hω
    dsimp only [Y]
    rw [dite_eq_left hω]
    exact chainSeries_tendsto θ hθ ω hω
  refine ⟨ℕ → C(ℝ, ℂ), inferInstance, Q, hQ, (fun n ω => ω n), Y,
    measurable_pi_apply, hY, hlaw, hlim, ?_⟩
  intro n
  calc
    _ ≤ ∫⁻ ω, ∑' k, cost (n + k) ω ∂Q :=
      lintegral_mono_ae (hlim.mono fun ω hω => chain_tail θ ω (Y ω) hω n)
    _ = ∑' k, ∫⁻ ω, cost (n + k) ω ∂Q := lintegral_tsum (fun k => (hm (n + k)).aemeasurable)
    _ ≤ ∑' k, ENNReal.ofReal (ε (n + k)) := tsum_le_tsum (fun k => hc (n + k))
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun k => hε0 (n + k))
      (hεs.comp_injective (fun _ _ h => Nat.add_left_cancel h))).symm

private theorem dyadic_add_le (n k : ℕ) : (2 : ℝ) ^ n + k ≤ 2 ^ (n + k) := by
  have hp (j : ℕ) : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      push_cast
      nlinarith
  rw [pow_add]
  have hn : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  nlinarith [hp k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private theorem dyadic_rate (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    Summable (fun n : ℕ => 2 * C * Real.exp (-c * 2 ^ n)) ∧
      ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
        (∑' k : ℕ, 2 * C * Real.exp (-c * 2 ^ (n + k))) ≤
          D * Real.exp (-c * 2 ^ n) := by
  have hs : Summable (fun n : ℕ => Real.exp (-c * 2 ^ n)) :=
    Real.summable_exp_nat_mul_of_ge (by linarith) fun n =>
      (by have hh := dyadic_add_le 0 n; simp only [pow_zero, zero_add] at hh; linarith)
  have hg : Summable (fun k : ℕ => Real.exp (-c * k)) := by
    simpa only [mul_comm] using (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc))
  let T := ∑' k : ℕ, Real.exp (-c * k)
  have hT : 0 < T := by
    have hh := hg.le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
    norm_num at hh
    dsimp only [T]
    simpa only [neg_mul] using lt_of_lt_of_le zero_lt_one hh
  refine ⟨hs.mul_left (2 * C), 2 * C * T, by positivity, ?_⟩
  intro n
  calc
    _ ≤ ∑' k : ℕ, (2 * C * Real.exp (-c * 2 ^ n)) * Real.exp (-c * k) := by
      apply ((hs.mul_left (2 * C)).comp_injective (fun _ _ h => Nat.add_left_cancel h)).tsum_le_tsum
        _ (hg.mul_left _)
      intro k
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [dyadic_add_le n k]
    _ = _ := by rw [tsum_mul_left]; dsimp only [T]; ring_nf

private theorem dyadic_chain (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ ∃ (X : ℕ → Ω → C(ℝ, ℂ)) (Y : Ω → C(ℝ, ℂ)),
        (∀ n, Measurable (X n)) ∧ Measurable Y ∧ (∀ n, P.map (X n) = gibbs p (2 ^ n)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) ∧
        ∀ n : ℕ, ∫⁻ ω, ceNorm θ (⇑(Y ω) - ⇑(X n ω)) ∂P ≤
          ENNReal.ofReal (C * Real.exp (-c * 2 ^ n)) := by
  classical
  obtain ⟨C, c, hC, hc, hw⟩ := wasserstein_le p θ hp hθ hθ'
  have hC0 : 0 < C := by linarith
  let ν (n : ℕ) := gibbs p ((2 : ℝ) ^ n)
  have hν (n : ℕ) : IsProbabilityMeasure (ν n) :=
    (gibbs_characterization p _ hp (by positivity)).1
  let _ := hν
  have hcouple (n : ℕ) : ∃ γ, IsCoupling (ν (n + 1)) (ν n) γ ∧
      (∫⁻ q, ceNorm θ (⇑q.1 - ⇑q.2) ∂γ) <
        ENNReal.ofReal (2 * C * Real.exp (-c * 2 ^ n)) := by
    apply exists_coupling_lt_of_wassersteinCE_lt
    have hKL : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := by
      rw [pow_succ]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
    apply (hw ((2 : ℝ) ^ (n + 1)) (2 ^ n) (one_le_pow₀ (by norm_num)) hKL).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    nlinarith [Real.exp_pos (-c * 2 ^ n)]
  choose γ hγ hcost using hcouple
  obtain ⟨hs, D, hD, htail⟩ := dyadic_rate C c hC0 hc
  obtain ⟨Ω, mΩ, P, hP, X, Y, hX, hY, hlaw, hlim, hbound⟩ :=
    exists_chain_limit θ hθ.le ν γ hγ
      (fun n => 2 * C * Real.exp (-c * 2 ^ n)) (fun _ => by positivity) hs
      (fun n => (hcost n).le)
  let _ := mΩ
  let _ := hP
  refine ⟨D, c, hD, hc, Ω, mΩ, P, hP, X, Y, hX, hY, hlaw, hlim, ?_⟩
  intro n
  exact (hbound n).trans (ENNReal.ofReal_le_ofReal (htail n))

private theorem local_tail (θ R a : ℝ) (hθ : 0 ≤ θ) (ha : 0 < a)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (φ ψ : Ω → C(ℝ, ℂ))
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    P {ω | ENNReal.ofReal a < holderNorm 0 (Icc (-R) R) (fun x => φ ω x - ψ ω x)} ≤
      ENNReal.ofReal (Real.exp (θ * R)) *
        (∫⁻ ω, ceNorm θ (⇑(φ ω) - ⇑(ψ ω)) ∂P) / ENNReal.ofReal a := by
  let f (ω : Ω) := ceNorm θ (⇑(φ ω) - ⇑(ψ ω))
  have hf : Measurable f := by
    convert (measurable_ceNorm_sub θ).comp (hφ.prodMk hψ) using 1
    funext ω
    rfl
  have hbound (ω : Ω) : holderNorm 0 (Icc (-R) R) (fun x => φ ω x - ψ ω x) ≤
      ENNReal.ofReal (Real.exp (θ * R)) * f ω := by
    simp only [holderNorm, ite_true, add_zero]
    dsimp only [f]
    convert iSup_Icc_le_ceNorm θ R hθ (fun x => φ ω x - ψ ω x) using 1
  calc
    _ ≤ P {ω | ENNReal.ofReal a ≤ ENNReal.ofReal (Real.exp (θ * R)) * f ω} :=
      measure_mono (by
        intro ω hω
        exact le_trans (le_of_lt hω) (hbound ω))
    _ ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * R)) * f ω ∂P) / ENNReal.ofReal a :=
      meas_ge_le_lintegral_div (measurable_const.mul hf).aemeasurable
        (by positivity) ENNReal.ofReal_ne_top
    _ = _ := by rw [lintegral_const_mul _ hf]

private theorem exponential_tail_bound (C c R : ℝ) (hC : 0 < C) (hc : 0 < c)
    (_hR : 0 ≤ R) :
    Real.exp (R / 4) * (C * Real.exp (-c * R ^ 2)) / R⁻¹ ≤
      (C * Real.exp ((9 / 4 : ℝ) ^ 2 / (4 * c))) * Real.exp (-R) := by
  have hRexp : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
  have hquad : R / 4 - c * R ^ 2 + R ≤ (9 / 4 : ℝ) ^ 2 / (4 * c) - R := by
    have hh : R / 4 - c * R ^ 2 + 2 * R ≤ (9 / 4 : ℝ) ^ 2 / (4 * c) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * c)).mpr
      nlinarith [sq_nonneg (2 * c * R - 9 / 4)]
    linarith
  calc
    _ = C * (R * (Real.exp (R / 4) * Real.exp (-c * R ^ 2))) := by
      rw [div_inv_eq_mul]; ring_nf
    _ ≤ C * (Real.exp R * (Real.exp (R / 4) * Real.exp (-c * R ^ 2))) := by
      gcongr
    _ = C * Real.exp (R / 4 - c * R ^ 2 + R) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring_nf
    _ ≤ C * Real.exp ((9 / 4 : ℝ) ^ 2 / (4 * c) - R) := by gcongr
    _ = _ := by simp only [Real.exp_sub, Real.exp_neg, div_eq_mul_inv, mul_assoc]

/-- `μ` as the weak limit (source line 81; Deviation 3 in `docs/ERRATA-AND-DEVIATIONS.md`):
almost-sure convergence in `C(ℝ, ℂ)` gives the weak convergence `μ_{2^n} → Law(Y)` in
`ProbabilityMeasure C(ℝ, ℂ)`. -/
theorem tendsto_gibbsPM_of_ae_tendsto (p : ℝ) (hp : 1 < p) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → C(ℝ, ℂ)) (Y : Ω → C(ℝ, ℂ))
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y) (hlaw : ∀ n, P.map (X n) = gibbs p (2 ^ n))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n : ℕ ↦ gibbsPM p (2 ^ n) hp (by positivity)) atTop
      (𝓝 ⟨P.map Y, inferInstance⟩) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hlim' := tendsto_integral_of_dominated_convergence (fun _ : Ω => ‖f‖)
    (fun n => (f.continuous.measurable.comp (hX n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm (X n ω))
    (hlim.mono fun ω hω => f.continuous.continuousAt.tendsto.comp hω)
  have heq (n : ℕ) : (∫ z, f z ∂gibbs p (2 ^ n)) = ∫ ω, f (X n ω) ∂P := by
    rw [← hlaw n, integral_map (hX n).aemeasurable f.continuous.aestronglyMeasurable]
  change Tendsto (fun n => ∫ z, f z ∂gibbs p (2 ^ n)) atTop
    (𝓝 (∫ z, f z ∂P.map Y))
  simp_rw [heq, integral_map hY.aemeasurable f.continuous.aestronglyMeasurable]
  exact hlim'

/-- The limit measure of Lemma 3.14 in coupling form ((3.40) for the limit law on `C(ℝ, ℂ)`; glued
chain of couplings, no Wasserstein completeness; Deviation 18). -/
theorem wassersteinCE_limit_le {Ω : Type} [MeasurableSpace Ω] (θ : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → C(ℝ, ℂ)) (Y : Ω → C(ℝ, ℂ)) (hX : Measurable X)
    (hY : Measurable Y) :
    wassersteinCE θ (P.map Y) (P.map X) ≤ ∫⁻ ω, ceNorm θ (⇑(Y ω) - ⇑(X ω)) ∂P := by
  let γ := P.map (fun ω => (Y ω, X ω))
  have hγ : IsCoupling (P.map Y) (P.map X) γ := by
    constructor
    · exact Measure.map_map measurable_fst (hY.prodMk hX)
    · exact Measure.map_map measurable_snd (hY.prodMk hX)
  refine (wassersteinCE_le_lintegral θ _ _ γ hγ).trans_eq ?_
  exact lintegral_map (measurable_ceNorm_sub θ) (hY.prodMk hX)

/-- `measure:lem-Wasserstein`, (eq-Wasserstein-limit): for every `θ ∈ (0, 1/4]` the weak limit `μ`
satisfies `W_θ(μ, μ_{2^n}) ≤ Ce^{-c2^n}` (the chain at `θ` and uniqueness of weak limits). -/
theorem wassersteinCE_le_of_tendsto (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ μ : ProbabilityMeasure C(ℝ, ℂ),
      Tendsto (fun n : ℕ ↦ gibbsPM p (2 ^ n) hp (by positivity)) atTop (𝓝 μ) → ∀ n : ℕ,
        wassersteinCE θ (μ : Measure C(ℝ, ℂ)) (gibbs p (2 ^ n)) ≤
          ENNReal.ofReal (C * Real.exp (-c * 2 ^ n)) := by
  obtain ⟨C, c, hC, hc, Ω, mΩ, P, hP, X, Y, hX, hY, hlaw, hlim, hcost⟩ :=
    dyadic_chain p θ hp hθ hθ'
  let _ := mΩ
  let _ := hP
  refine ⟨C, c, hC, hc, ?_⟩
  intro μ hμ n
  have heq : μ = ⟨P.map Y, inferInstance⟩ :=
    tendsto_nhds_unique hμ (tendsto_gibbsPM_of_ae_tendsto p hp P X Y hX hY hlaw hlim)
  rw [heq, ← hlaw n]
  exact (wassersteinCE_limit_le θ P (X n) Y (hX n) hY).trans (hcost n)

/-- Glued chain of couplings (Deviation 18): a dyadic chain `X n ∼ μ_{2^n}` converging a.s. to `Y`,
with `𝔼‖Y - X n‖_{CE^{1/4}} ≤ Ce^{-c2^n}` (from `wasserstein_le` with `θ = 1/4`,
`exists_coupling_lt_of_wassersteinCE_lt` and `exists_chain_limit`). -/
theorem exists_dyadic_coupling_chain (p : ℝ) (hp : 1 < p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ ∃ (X : ℕ → Ω → C(ℝ, ℂ)) (Y : Ω → C(ℝ, ℂ)),
        (∀ n, Measurable (X n)) ∧ Measurable Y ∧ (∀ n, P.map (X n) = gibbs p (2 ^ n)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) ∧
        ∀ n : ℕ, ∫⁻ ω, ceNorm (1 / 4) (⇑(Y ω) - ⇑(X n ω)) ∂P ≤
          ENNReal.ofReal (C * Real.exp (-c * 2 ^ n)) := by
  exact dyadic_chain p (1 / 4) hp (by norm_num) le_rfl

/-- Tail transfer (Deviation 18): an exponential `CE^{1/4}`-moment bound gives the local estimate of
the frozen statement, `P(‖φ - φ_L‖_{C⁰([-L^η, L^η])} > L^{-η}) ≤ C'e^{-c'L^η}` (`η = 1/2`;
`sup_{[-R,R]}|f| ≤ e^{R/4}‖f‖_{CE^{1/4}}` and Markov). -/
theorem coupling_tail_of_ceNorm (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ C' c' η : ℝ, 1 ≤ C' ∧ 0 < c' ∧ 0 < η ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (φ φL : Ω → C(ℝ, ℂ)) (n : ℕ), Measurable φ → Measurable φL →
      ∫⁻ ω, ceNorm (1 / 4) (⇑(φ ω) - ⇑(φL ω)) ∂P ≤ ENNReal.ofReal (C * Real.exp (-c * 2 ^ n)) →
      P {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η)) <
          holderNorm 0 (Set.Icc (-((2 : ℝ) ^ n) ^ η) (((2 : ℝ) ^ n) ^ η))
            (fun x ↦ φ ω x - φL ω x)} ≤
        ENNReal.ofReal (C' * Real.exp (-c' * ((2 : ℝ) ^ n) ^ η)) := by
  let D := C * Real.exp ((9 / 4 : ℝ) ^ 2 / (4 * c))
  refine ⟨max 1 D, 1, 1 / 2, le_max_left _ _, by norm_num, by norm_num, ?_⟩
  intro Ω mΩ P hP φ φL n hφ hφL hcost
  let L := (2 : ℝ) ^ n
  let R := Real.sqrt L
  have hL : 0 < L := pow_pos (by norm_num) n
  have hR : 0 < R := Real.sqrt_pos.mpr hL
  have hsq : R ^ 2 = L := Real.sq_sqrt hL.le
  have hroot : L ^ (1 / 2 : ℝ) = R := (Real.sqrt_eq_rpow L).symm
  have hinv : L ^ (-(1 / 2 : ℝ)) = R⁻¹ := by rw [Real.rpow_neg hL.le, hroot]
  change P {ω | ENNReal.ofReal (L ^ (-(1 / 2 : ℝ))) <
    holderNorm 0 (Icc (-(L ^ (1 / 2 : ℝ))) (L ^ (1 / 2 : ℝ)))
      (fun x => φ ω x - φL ω x)} ≤ ENNReal.ofReal (max 1 D * Real.exp (-1 * (L ^ (1 / 2 : ℝ))))
  rw [hroot, hinv]
  simp only [neg_one_mul]
  calc
    _ ≤ ENNReal.ofReal (Real.exp ((1 / 4) * R)) *
        (∫⁻ ω, ceNorm (1 / 4) (⇑(φ ω) - ⇑(φL ω)) ∂P) / ENNReal.ofReal R⁻¹ :=
      local_tail (1 / 4) R R⁻¹ (by norm_num) (by positivity) P φ φL hφ hφL
    _ ≤ ENNReal.ofReal (Real.exp ((1 / 4) * R)) *
        ENNReal.ofReal (C * Real.exp (-c * L)) / ENNReal.ofReal R⁻¹ := by gcongr
    _ = ENNReal.ofReal (Real.exp (R / 4) * (C * Real.exp (-c * R ^ 2)) / R⁻¹) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_div_of_pos (by positivity : 0 < R⁻¹), hsq]
      congr 1
      ring_nf
    _ ≤ ENNReal.ofReal (D * Real.exp (-R)) :=
      ENNReal.ofReal_le_ofReal (exponential_tail_bound C c R hC hc hR.le)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_right 1 D) (Real.exp_nonneg _))

end InfiniteVolume.Coupling
