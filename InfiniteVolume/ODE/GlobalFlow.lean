module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Global flows with a conserved coercive quantity

Compact conserved sublevels permit bounded Lipschitz cutoffs and global solutions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume

section ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The flow `Ψ_t(a)` of the autonomous equation `ẋ = X x`: the value at time `t` of the unique
global solution through `a` at time `0`, when there is exactly one such solution. Junk value: `a`
when the global solution through `a` does not exist or is not unique (never the case under the
hypotheses of the theorems below). -/
noncomputable def odeFlow (X : E → E) (t : ℝ) (a : E) : E := by
  classical
  exact if h : ∃! u : ℝ → E, u 0 = a ∧ ∀ s, HasDerivAt u (X (u s)) s then
    h.exists.choose t else a

end ODE

end InfiniteVolume

end

public section

open Filter Topology Metric Set
open scoped ContDiff NNReal

namespace InfiniteVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem conserved_aux (Y : E → E) (H : E → ℝ) (hH : Differentiable ℝ H)
    (hHY : ∀ x, fderiv ℝ H x (Y x) = 0) (u : ℝ → E)
    (hu : ∀ t, HasDerivAt u (Y (u t)) t) (s t : ℝ) : H (u s) = H (u t) := by
  have hd : ∀ t, HasDerivAt (fun s ↦ H (u s)) 0 t := by
    intro t
    simpa only [Function.comp_def, hHY] using (hH (u t)).hasFDerivAt.comp_hasDerivAt t (hu t)
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) s t

private theorem cutoff_aux (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hMX : ∀ x, fderiv ℝ M x (X x) = 0) (hMc : ∀ R, IsCompact {x | M x ≤ R}) (R : ℝ) :
    ∃ (Y : E → E) (K : NNReal) (B : ℝ), LipschitzWith K Y ∧ (∀ x, ‖Y x‖ ≤ B) ∧
      (∀ x, M x ≤ R → Y x = X x) ∧ ∀ x, fderiv ℝ M x (Y x) = 0 := by
  obtain ⟨C, hC⟩ := (hMc R).exists_bound_of_continuousOn continuous_id.continuousOn
  let η : ContDiffBump (0 : E) := ⟨|C| + 1, |C| + 2, by positivity, by linarith⟩
  let Y := fun x ↦ η x • X x
  have hd : ContDiff ℝ 1 Y := η.contDiff.smul hX
  have hc : HasCompactSupport Y := η.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hd.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hd.continuous
  refine ⟨Y, K, B, hK, hB, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hxC := hC x hx
    have hxη : x ∈ closedBall (0 : E) η.rIn := by
      rw [mem_closedBall_zero_iff]
      exact hxC.trans (by dsimp [η]; linarith only [le_abs_self C])
    change η x • X x = X x
    rw [η.one_of_mem_closedBall hxη, one_smul]
  · change fderiv ℝ M x (η x • X x) = 0
    rw [map_smul, hMX, smul_zero]

private theorem bounded_local_aux (Y : E → E) (K : NNReal) (hY : LipschitzWith K Y)
    (B : ℝ) (hB : ∀ x, ‖Y x‖ ≤ B) (a : E) (T : ℝ) (hT : 0 < T) :
    ∃ u : ℝ → E, u 0 = a ∧ ∀ t ∈ Icc (-T) T,
      HasDerivWithinAt u (Y (u t)) (Icc (-T) T) t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : NNReal := ⟨max B 0, le_max_right _ _⟩
  let A : NNReal := ⟨L * T + 1, by positivity⟩
  let t₀ : Icc (-T) T := ⟨0, by constructor <;> linarith⟩
  have hp : IsPicardLindelof (fun _ ↦ Y) t₀ a A 0 L K := by
    apply IsPicardLindelof.of_time_independent
    · intro x _
      exact (hB x).trans (le_max_left _ _)
    · exact hY.lipschitzOnWith
    · change max B 0 * max (T - 0) (0 - -T) ≤ max B 0 * T + 1 - 0
      simp only [sub_zero, zero_sub, neg_neg, max_self]
      linarith
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [FiniteDimensional ℝ E] in
private theorem local_agree_aux (Y : E → E) (K : NNReal) (hY : LipschitzWith K Y)
    (a : E) (T S : ℝ) (hT : 0 < T) (hS : 0 < S) (u v : ℝ → E)
    (hu0 : u 0 = a) (hv0 : v 0 = a)
    (hu : ∀ t ∈ Icc (-T) T, HasDerivWithinAt u (Y (u t)) (Icc (-T) T) t)
    (hv : ∀ t ∈ Icc (-S) S, HasDerivWithinAt v (Y (v t)) (Icc (-S) S) t)
    (t : ℝ) (ht : |t| < T) (hs : |t| < S) : u t = v t := by
  let r := min T S
  have hr : 0 < r := lt_min hT hS
  have hsubT : Icc (-r) r ⊆ Icc (-T) T := Icc_subset_Icc
    (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsubS : Icc (-r) r ⊆ Icc (-S) S := Icc_subset_Icc
    (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  apply ODE_solution_unique_of_mem_Icc (s := fun _ ↦ Set.univ)
    (fun _ _ ↦ hY.lipschitzOnWith) (t₀ := 0) (show 0 ∈ Ioo (-r) r by constructor <;> linarith)
    (fun x hx ↦ (hu x (hsubT hx)).continuousWithinAt.mono hsubT)
    (fun x hx ↦ (hu x (hsubT (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt (neg_le_neg (min_le_left T S)) hx.1)
        (lt_of_lt_of_le hx.2 (min_le_left T S))))
    (fun _ _ ↦ mem_univ _) (fun x hx ↦ (hv x (hsubS hx)).continuousWithinAt.mono hsubS)
    (fun x hx ↦ (hv x (hsubS (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt (neg_le_neg (min_le_right T S)) hx.1)
        (lt_of_lt_of_le hx.2 (min_le_right T S))))
    (fun _ _ ↦ mem_univ _) (hu0.trans hv0.symm)
  exact Ioo_subset_Icc_self (abs_lt.mp (lt_min ht hs))

private theorem bounded_global_aux (Y : E → E) (K : NNReal) (hY : LipschitzWith K Y)
    (B : ℝ) (hB : ∀ x, ‖Y x‖ ≤ B) (a : E) :
    ∃ u : ℝ → E, u 0 = a ∧ ∀ t, HasDerivAt u (Y (u t)) t := by
  choose β hβ₀ hβ using fun s : ℝ ↦ bounded_local_aux Y K hY B hB a (|s| + 1) (by positivity)
  let u := fun t ↦ β t t
  refine ⟨u, hβ₀ 0, fun t ↦ ?_⟩
  have he : u =ᶠ[𝓝 t] β t := by
    have ht : ∀ᶠ s in 𝓝 t, |s| < |t| + 1 :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (show |t| < |t| + 1 by linarith)
    filter_upwards [ht] with s hs
    exact local_agree_aux Y K hY a (|s| + 1) (|t| + 1) (by positivity) (by positivity)
      (β s) (β t) (hβ₀ s) (hβ₀ t) (hβ s) (hβ t) s (by linarith) hs
  have hd := (hβ t t (show t ∈ Icc (- (|t| + 1)) (|t| + 1) by
    constructor <;> linarith [neg_abs_le t, le_abs_self t])).hasDerivAt
      (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))
  exact hd.congr_of_eventuallyEq he

private theorem global_exists_unique_aux (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R, IsCompact {x | M x ≤ R}) (a : E) :
    ∃! u : ℝ → E, u 0 = a ∧ ∀ t, HasDerivAt u (X (u t)) t := by
  obtain ⟨Y, K, B, hY, hB, he, hMY⟩ := cutoff_aux X hX M hMX hMc (M a)
  obtain ⟨u, hu₀, hu⟩ := bounded_global_aux Y K hY B hB a
  have hMu : ∀ t, M (u t) = M a := fun t ↦
    (conserved_aux Y M hM hMY u hu t 0).trans (congrArg M hu₀)
  have huX : ∀ t, HasDerivAt u (X (u t)) t := fun t ↦ by
    simpa only [he (u t) (hMu t).le] using hu t
  refine ⟨u, ⟨hu₀, huX⟩, fun v hv ↦ ?_⟩
  have hMv : ∀ t, M (v t) = M a := fun t ↦
    (conserved_aux X M hM hMX v hv.2 t 0).trans (congrArg M hv.1)
  have hvY : ∀ t, HasDerivAt v (Y (v t)) t := fun t ↦ by
    rw [he (v t) (hMv t).le]
    exact hv.2 t
  exact ODE_solution_unique_univ (s := fun _ ↦ Set.univ)
    (fun _ ↦ hY.lipschitzOnWith) (fun t ↦ ⟨hvY t, mem_univ _⟩)
    (fun t ↦ ⟨hu t, mem_univ _⟩) (hv.1.trans hu₀.symm)

omit [FiniteDimensional ℝ E] in
private theorem trajectory_dist_pos_aux (Y : E → E) (K : NNReal) (hY : LipschitzWith K Y)
    (u v : ℝ → E) (hu : ∀ s, HasDerivAt u (Y (u s)) s)
    (hv : ∀ s, HasDerivAt v (Y (v s)) s) (t : ℝ) (ht : 0 ≤ t) :
    dist (u t) (v t) ≤ dist (u 0) (v 0) * Real.exp (K * t) := by
  have h := dist_le_of_trajectories_ODE (v := fun _ ↦ Y) (a := 0) (b := t)
    (fun _ ↦ hY) (fun s _ ↦ (hu s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hu s).hasDerivWithinAt)
    (fun s _ ↦ (hv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hv s).hasDerivWithinAt) le_rfl t ⟨ht, le_rfl⟩
  simpa only [sub_zero] using h

omit [FiniteDimensional ℝ E] in
private theorem trajectory_dist_aux (Y : E → E) (K : NNReal) (hY : LipschitzWith K Y)
    (u v : ℝ → E) (hu : ∀ s, HasDerivAt u (Y (u s)) s)
    (hv : ∀ s, HasDerivAt v (Y (v s)) s) (t : ℝ) :
    dist (u t) (v t) ≤ dist (u 0) (v 0) * Real.exp (K * |t|) := by
  by_cases ht : 0 ≤ t
  · simpa only [abs_of_nonneg ht] using trajectory_dist_pos_aux Y K hY u v hu hv t ht
  · have hu' : ∀ s, HasDerivAt (fun r ↦ u (-r)) (-Y (u (-s))) s := by
      intro s
      simpa only [Function.comp_def, neg_one_smul, mul_neg_one, Pi.neg_apply] using
        ((show IsIntegralCurve u (fun _ ↦ Y) from hu).comp_mul (-1)) s
    have hv' : ∀ s, HasDerivAt (fun r ↦ v (-r)) (-Y (v (-s))) s := by
      intro s
      simpa only [Function.comp_def, neg_one_smul, mul_neg_one, Pi.neg_apply] using
        ((show IsIntegralCurve v (fun _ ↦ Y) from hv).comp_mul (-1)) s
    have h := trajectory_dist_pos_aux (fun x ↦ -Y x) K hY.neg
      (fun r ↦ u (-r)) (fun r ↦ v (-r)) hu' hv' (-t) (by linarith only [ht])
    simpa only [neg_neg, neg_zero, abs_of_neg (lt_of_not_ge ht)] using h

/-- The selected curve is the unique global solution. -/
theorem odeFlow_spec (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ) (hM : Differentiable ℝ M)
    (hMX : ∀ x, fderiv ℝ M x (X x) = 0) (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (a : E) :
    odeFlow X 0 a = a ∧ ∀ t, HasDerivAt (fun s ↦ odeFlow X s a) (X (odeFlow X t a)) t := by
  have he := global_exists_unique_aux X hX M hM hMX hMc a
  have hfun : (fun t ↦ odeFlow X t a) = he.exists.choose := by
    funext t
    rw [odeFlow, dite_eq_left he]
  change (fun t ↦ odeFlow X t a) 0 = a ∧
    ∀ t, HasDerivAt (fun s ↦ odeFlow X s a) (X ((fun s ↦ odeFlow X s a) t)) t
  rw [hfun]
  exact he.exists.choose_spec

/-- Every global solution with the same datum is the selected flow. -/
theorem odeFlow_unique (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ) (hM : Differentiable ℝ M)
    (hMX : ∀ x, fderiv ℝ M x (X x) = 0) (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (a : E)
    (u : ℝ → E) (hu0 : u 0 = a) (hu : ∀ s, HasDerivAt u (X (u s)) s) :
    u = fun s ↦ odeFlow X s a := by
  exact (global_exists_unique_aux X hX M hM hMX hMc a).unique ⟨hu0, hu⟩
    (odeFlow_spec X hX M hM hMX hMc a)

/-- The flow is jointly continuous in time and initial datum. -/
theorem continuous_odeFlow (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) :
    Continuous fun q : ℝ × E ↦ odeFlow X q.1 q.2 := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, a⟩
  obtain ⟨Y, K, B, hY, _, he, _⟩ := cutoff_aux X hX M hMX hMc (M a + 1)
  have hs (b : E) := odeFlow_spec X hX M hM hMX hMc b
  have hMY : ∀ b, M b ≤ M a + 1 → ∀ s,
      HasDerivAt (fun r ↦ odeFlow X r b) (Y (odeFlow X s b)) s := by
    intro b hb s
    have hm : M (odeFlow X s b) = M b :=
      (conserved_aux X M hM hMX _ (hs b).2 s 0).trans (congrArg M (hs b).1)
    rw [he _ (hm ▸ hb)]
    exact (hs b).2 s
  have hd (s : ℝ) (b : E) (hb : M b ≤ M a + 1) :
      dist (odeFlow X s b) (odeFlow X s a) ≤ dist b a * Real.exp (K * |s|) := by
    simpa only [(hs b).1, (hs a).1] using trajectory_dist_aux Y K hY
      (fun r ↦ odeFlow X r b) (fun r ↦ odeFlow X r a) (hMY b hb)
      (hMY a (by linarith)) s
  have h₁ : Tendsto (fun q : ℝ × E ↦ dist q.2 a * Real.exp (K * |q.1|))
      (𝓝 (t, a)) (𝓝 0) := by
    have hc : Continuous (fun q : ℝ × E ↦ dist q.2 a * Real.exp (K * |q.1|)) := by fun_prop
    simpa only [dist_self, zero_mul] using hc.tendsto (t, a)
  have h₂ : Tendsto (fun q : ℝ × E ↦ dist (odeFlow X q.1 a) (odeFlow X t a))
      (𝓝 (t, a)) (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.mp ((hs a).2 t).continuousAt.tendsto).comp
      continuous_fst.continuousAt.tendsto
  have hn : ∀ᶠ q : ℝ × E in 𝓝 (t, a), M q.2 < M a + 1 :=
    (isOpen_lt (hM.continuous.comp continuous_snd) continuous_const).mem_nhds
      (show M a < M a + 1 by linarith)
  have hb : ∀ᶠ q : ℝ × E in 𝓝 (t, a),
      dist (odeFlow X q.1 q.2) (odeFlow X t a) ≤
        dist q.2 a * Real.exp (K * |q.1|) + dist (odeFlow X q.1 a) (odeFlow X t a) := by
    filter_upwards [hn] with q hq
    exact (dist_triangle _ (odeFlow X q.1 a) _).trans (add_le_add (hd q.1 q.2 hq.le) le_rfl)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) hb
    (by simpa only [zero_add] using h₁.add h₂)

/-- Time translation and uniqueness give the group law. -/
theorem odeFlow_add (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ) (hM : Differentiable ℝ M)
    (hMX : ∀ x, fderiv ℝ M x (X x) = 0) (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (s t : ℝ)
    (a : E) : odeFlow X (s + t) a = odeFlow X s (odeFlow X t a) := by
  have hs := odeFlow_spec X hX M hM hMX hMc a
  have hc : IsIntegralCurve (fun r ↦ odeFlow X r a) (fun _ ↦ X) := hs.2
  have hu : ∀ r, HasDerivAt (fun q ↦ odeFlow X (q + t) a) (X (odeFlow X (r + t) a)) r := by
    intro r
    exact hc.comp_add t r
  have he := odeFlow_unique X hX M hM hMX hMc (odeFlow X t a)
    (fun r ↦ odeFlow X (r + t) a) (by rw [zero_add]) hu
  exact congrFun he s

/-- Any differentiable first integral is conserved by the flow. -/
theorem odeFlow_conserved (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R}) (H : E → ℝ) (hH : Differentiable ℝ H)
    (hHX : ∀ x, fderiv ℝ H x (X x) = 0) (t : ℝ) (a : E) : H (odeFlow X t a) = H a := by
  have hs := odeFlow_spec X hX M hM hMX hMc a
  exact (conserved_aux X H hH hHX _ hs.2 t 0).trans (congrArg H hs.1)

end InfiniteVolume

end
