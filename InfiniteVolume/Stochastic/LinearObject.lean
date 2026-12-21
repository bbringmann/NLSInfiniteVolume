module

public import InfiniteVolume.Stochastic.Noise
public import InfiniteVolume.Stochastic.KernelBounds
public import InfiniteVolume.Stochastic.Chaining
import InfiniteVolume.Probability.PathLaws
import InfiniteVolume.Stochastic.NoiseWindow
import InfiniteVolume.Coupling.Weighted
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# The linear object

Definition S3.5 and Theorem S3.6 of `docs/notes/stochastic-heat-langevin.md`: the dyadic extension
and the continuous version of the linear object `z_M`, its measurability, almost-sure identification
with the noise of the kernels, Gaussianity, law, moments and box bounds (local uniform continuity by
Gaussian chaining on overlapping boxes).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- The dyadic rationals `𝔻`. -/
def dyadicRat : Set ℝ := {x | ∃ (m : ℕ) (i : ℤ), x = i / 2 ^ m}

/-- `D = (𝔻 ∩ [0, ∞)) × 𝔻`, a countable dense subset of `[0, ∞) × ℝ` (§1.1). -/
def dyadicST : Set (ℝ × ℝ) := {d | 0 ≤ d.1 ∧ d.1 ∈ dyadicRat ∧ d.2 ∈ dyadicRat}

/-- Clamping in time, `(t, x) ↦ (max t 0, x)` (§C.1). -/
def clampT (z : ℝ × ℝ) : ℝ × ℝ := (max z.1 0, z.2)

/-- The extension of `c : D → ℂ` by limits along `D` (SF11), clamped in time. Junk: an arbitrary
fixed value (`limUnder` without a limit) where `c` has no limit;
masked by `linGood … ∧ Continuous …`
in `linExt`. -/
def dyadicExtend (c : dyadicST → ℂ) (z : ℝ × ℝ) : ℂ :=
  limUnder (Filter.comap (Subtype.val : dyadicST → ℝ × ℝ) (𝓝 (clampT z))) c

/-- The Borel set `U_M` of Def. S3.5: uniform continuity of `c` on every bounded part of `D`
(countable form), periodicity of the extension, and vanishing at `t = 0`. -/
def linGood (M : ℝ) (c : dyadicST → ℂ) : Prop :=
  (∀ n k : ℕ, ∃ m : ℕ, ∀ d d' : dyadicST, ‖(d : ℝ × ℝ)‖ ≤ n → ‖(d' : ℝ × ℝ)‖ ≤ n →
      dist (d : ℝ × ℝ) d' ≤ ((m : ℝ) + 1)⁻¹ → ‖c d - c d'‖ ≤ ((k : ℝ) + 1)⁻¹) ∧
    (∀ z : ℝ × ℝ, dyadicExtend c (z.1, z.2 + 2 * Real.pi * M) = dyadicExtend c z) ∧
    ∀ x, dyadicExtend c (0, x) = 0

/-- The extension map `Ext_M` (Def. S3.5): the continuous extension on `U_M`, `0` otherwise. -/
def linExt (M : ℝ) (c : dyadicST → ℂ) : C(ℝ × ℝ, ℂ) := by
  classical
  exact if h : linGood M c ∧ Continuous (dyadicExtend c) then ⟨dyadicExtend c, h.2⟩ else 0

/-- The dyadic values `(√2 ζ'(k^M_d))_{d ∈ D}` of an isonormal pair (Def. S3.5). -/
def linCoords {Ω : Type*} (M : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (ω : Ω) : dyadicST → ℂ :=
  fun d ↦ (Real.sqrt 2 : ℂ) * rnoise W (heatKerM M d.1.1 d.1.2) ω

/-- The linear object `z_M[W'] = Ext_M((√2 ζ'(k^M_d))_d)` (Def. S3.5): the zero-initialized
stochastic convolution of (eq-linear-L), as a clamped continuous field. -/
def linearObject {Ω : Type*} (M : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (ω : Ω) :
    C(ℝ × ℝ, ℂ) :=
  linExt M (linCoords M W ω)

/-- `𝒵_M`: clamped continuous fields, `2πM`-periodic in `x`, vanishing at `t = 0` (§1.1, §C.1). -/
def linSpace (M : ℝ) : Set C(ℝ × ℝ, ℂ) :=
  {z | (∀ t x, z (t, x) = z (max t 0, x)) ∧ (∀ t x, z (t, x + 2 * Real.pi * M) = z (t, x)) ∧
    ∀ x, z (0, x) = 0}

/-- `𝒫_M`: clamped continuous fields, `2πM`-periodic in `x` (§1.1, §C.1). -/
def pathSpace (M : ℝ) : Set C(ℝ × ℝ, ℂ) :=
  {ψ | (∀ t x, ψ (t, x) = ψ (max t 0, x)) ∧ ∀ t x, ψ (t, x + 2 * Real.pi * M) = ψ (t, x)}

/-- `C_{per,M}`: the continuous `2πM`-periodic functions (§1.1). -/
def perSet (M : ℝ) : Set C(ℝ, ℂ) := {φ | Function.Periodic φ (2 * Real.pi * M)}

/-- `A_M = 16 max(1, M⁻¹)` (Thm. S3.6). -/
def linA (M : ℝ) : ℝ := 16 * max 1 M⁻¹

/-- The law `𝔷_M` of the linear object (Thm. S3.6(c)), realized on the canonical noise space. -/
def linLaw (M : ℝ) : Measure C(ℝ × ℝ, ℂ) := noiseP.map (linearObject M stdNoise)

/-- The time slice `ψ ↦ ψ(t, ·)`. -/
def timeSlice (t : ℝ) (ψ : C(ℝ × ℝ, ℂ)) : C(ℝ, ℂ) := ψ.comp ⟨fun x ↦ (t, x), by fun_prop⟩

/-- The space-time shift `Θ_{s,a}ψ = ψ(s + ·, a + ·)`, clamped (Prop. S6.4). -/
def stShift (s a : ℝ) (ψ : C(ℝ × ℝ, ℂ)) : C(ℝ × ℝ, ℂ) :=
  ψ.comp ⟨fun q ↦ (s + max q.1 0, a + q.2), by fun_prop⟩

/-- Stopping at time `s`, `ψ ↦ ψ(· ∧ s, ·)` (the map `ι_s` of §C.5). -/
def timeStop (s : ℝ) (ψ : C(ℝ × ℝ, ℂ)) : C(ℝ × ℝ, ℂ) :=
  ψ.comp ⟨fun q ↦ (min q.1 s, q.2), by fun_prop⟩

/-- The constant path `(t, x) ↦ φ(x)` (the extension convention of [R5]). -/
def constPath (φ : C(ℝ, ℂ)) : C(ℝ × ℝ, ℂ) := φ.comp ⟨Prod.snd, continuous_snd⟩

private def dyadicApprox (z : ℝ × ℝ) (n : ℕ) : dyadicST :=
  ⟨(((⌊max z.1 0 * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n,
     ((⌊z.2 * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n), by
    refine ⟨?_, ⟨n, ⌊max z.1 0 * (2 : ℝ) ^ n⌋, rfl⟩,
      ⟨n, ⌊z.2 * (2 : ℝ) ^ n⌋, rfl⟩⟩
    have hfloor : 0 ≤ ⌊max z.1 0 * (2 : ℝ) ^ n⌋ := Int.floor_nonneg.mpr (by positivity)
    exact div_nonneg (by exact_mod_cast hfloor) (by positivity)⟩

private theorem floor_dyadic_error (x : ℝ) (n : ℕ) :
    |((⌊x * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n - x| ≤ (1 / 2 : ℝ) ^ n := by
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  have hlo := Int.floor_le (x * (2 : ℝ) ^ n)
  have hhi := Int.lt_floor_add_one (x * (2 : ℝ) ^ n)
  have hlo' : ((⌊x * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n ≤ x :=
    (div_le_iff₀ hp).mpr hlo
  have hhi' : x < (((⌊x * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) + 1) / (2 : ℝ) ^ n :=
    (lt_div_iff₀ hp).mpr hhi
  rw [add_div] at hhi'
  rw [abs_of_nonpos (by linarith)]
  have heq : 1 / (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by simp
  linarith

private theorem dyadicApprox_tendsto (z : ℝ × ℝ) :
    Tendsto (fun n => (dyadicApprox z n : ℝ × ℝ)) atTop (𝓝 (clampT z)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  simp only [Prod.dist_eq, Real.dist_eq, dyadicApprox, clampT]
  exact max_le (floor_dyadic_error (max z.1 0) n) (floor_dyadic_error z.2 n)

private theorem dyadic_comap_neBot (z : ℝ × ℝ) :
    NeBot (Filter.comap (Subtype.val : dyadicST → ℝ × ℝ) (𝓝 (clampT z))) := by
  have ht : Tendsto (dyadicApprox z) atTop
      (Filter.comap (Subtype.val : dyadicST → ℝ × ℝ) (𝓝 (clampT z))) :=
    tendsto_comap_iff.mpr (dyadicApprox_tendsto z)
  exact ht.neBot

private theorem dyadicST_countable : dyadicST.Countable := by
  apply (Set.countable_range (fun q : (ℕ × ℤ) × (ℕ × ℤ) =>
    ((q.1.2 : ℝ) / (2 : ℝ) ^ q.1.1, (q.2.2 : ℝ) / (2 : ℝ) ^ q.2.1))).mono
  intro d hd
  obtain ⟨_, ⟨m, i, hi⟩, ⟨n, j, hj⟩⟩ := hd
  exact ⟨((m, i), (n, j)), Prod.ext hi.symm hj.symm⟩

private def locallyGood (c : dyadicST → ℂ) : Prop :=
  ∀ n k : ℕ, ∃ m : ℕ, ∀ d d' : dyadicST, ‖(d : ℝ × ℝ)‖ ≤ n → ‖(d' : ℝ × ℝ)‖ ≤ n →
    dist (d : ℝ × ℝ) d' ≤ ((m : ℝ) + 1)⁻¹ → ‖c d - c d'‖ ≤ ((k : ℝ) + 1)⁻¹

private theorem measurableSet_locallyGood : MeasurableSet {c : dyadicST → ℂ | locallyGood c} := by
  let : Countable dyadicST := dyadicST_countable.to_subtype
  simp only [locallyGood, ofPred_forall, ofPred_exists]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro m
  apply MeasurableSet.iInter
  intro d
  apply MeasurableSet.iInter
  intro d'
  by_cases hd : ‖(d : ℝ × ℝ)‖ ≤ n
  · by_cases hd' : ‖(d' : ℝ × ℝ)‖ ≤ n
    · by_cases hdist : dist (d : ℝ × ℝ) d' ≤ ((m : ℝ) + 1)⁻¹
      · simp only [hd, hd', hdist, iInter_true]
        exact measurableSet_le ((measurable_pi_apply d).sub (measurable_pi_apply d')).norm
          measurable_const
      · simp [hdist]
    · simp [hd']
  · simp [hd]

private theorem cauchy_dyadic_values (c : dyadicST → ℂ) (hc : locallyGood c)
    (q : ℝ × ℝ) (hq : 0 ≤ q.1) :
    Cauchy (Filter.map c (Filter.comap (Subtype.val : dyadicST → ℝ × ℝ) (𝓝 q))) := by
  have hclamp : clampT q = q := by
    apply Prod.ext
    · exact max_eq_left hq
    · rfl
  let F := Filter.comap (Subtype.val : dyadicST → ℝ × ℝ) (𝓝 q)
  have hF : NeBot F := by
    simpa only [hclamp] using dyadic_comap_neBot q
  let : NeBot F := hF
  apply Metric.cauchy_iff.mpr
  refine ⟨Filter.map_neBot, ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (‖q‖ + 1)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := hc n k
  let δ := min 1 (((m : ℝ) + 1)⁻¹ / 3)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let S : Set dyadicST := {d | dist (d : ℝ × ℝ) q < δ}
  have hS : S ∈ F := by
    exact Filter.preimage_mem_comap (Metric.ball_mem_nhds q hδ)
  refine ⟨c '' S, ?_, ?_⟩
  · change {d | c d ∈ c '' S} ∈ F
    exact Filter.mem_of_superset hS (fun d hd => ⟨d, hd, rfl⟩)
  · rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩
    have hd' : dist (d : ℝ × ℝ) q < δ := hd
    have he' : dist (e : ℝ × ℝ) q < δ := he
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδm : δ ≤ ((m : ℝ) + 1)⁻¹ / 3 := min_le_right _ _
    have hdn : ‖(d : ℝ × ℝ)‖ ≤ n := by
      have h := dist_triangle (d : ℝ × ℝ) q 0
      simp only [dist_zero_right] at h
      linarith
    have hen : ‖(e : ℝ × ℝ)‖ ≤ n := by
      have h := dist_triangle (e : ℝ × ℝ) q 0
      simp only [dist_zero_right] at h
      linarith
    have hde : dist (d : ℝ × ℝ) e ≤ ((m : ℝ) + 1)⁻¹ := by
      have h := dist_triangle_right (d : ℝ × ℝ) (e : ℝ × ℝ) q
      have hmpos : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hbound := hm d e hdn hen hde
    rw [dist_eq_norm]
    exact hbound.trans_lt (by simpa only [one_div] using hk)

private theorem tendsto_dyadicExtend (c : dyadicST → ℂ) (hc : locallyGood c)
    (q : ℝ × ℝ) :
    Tendsto c (Filter.comap (Subtype.val : dyadicST → ℝ × ℝ) (𝓝 (clampT q)))
      (𝓝 (dyadicExtend c q)) := by
  have he : ∃ z, Tendsto c
      (Filter.comap (Subtype.val : dyadicST → ℝ × ℝ) (𝓝 (clampT q))) (𝓝 z) :=
    CompleteSpace.complete (cauchy_dyadic_values c hc (clampT q) (le_max_right _ _))
  exact tendsto_nhds_limUnder he

private abbrev NonnegST := {q : ℝ × ℝ // 0 ≤ q.1}

private def dyadicEmbed (d : dyadicST) : NonnegST := ⟨d, d.2.1⟩

private theorem dyadicEmbed_denseInducing : IsDenseInducing dyadicEmbed := by
  have hi : Isometry dyadicEmbed := by intro d e; rfl
  refine ⟨hi.isEmbedding.isInducing, ?_⟩
  intro q
  have hclamp : clampT (q : ℝ × ℝ) = q := by
    apply Prod.ext
    · exact max_eq_left q.2
    · rfl
  have hseq : Tendsto (fun n => dyadicEmbed (dyadicApprox q n)) atTop (𝓝 q) := by
    apply tendsto_subtype_rng.mpr
    simpa only [hclamp, dyadicEmbed] using dyadicApprox_tendsto q
  exact mem_closure_of_tendsto hseq (Filter.Eventually.of_forall (fun _ => mem_range_self _))

private theorem continuous_dyadicExtend (c : dyadicST → ℂ) (hc : locallyGood c) :
    Continuous (dyadicExtend c) := by
  have hF (q : NonnegST) : Filter.comap dyadicEmbed (𝓝 q) =
      Filter.comap (Subtype.val : dyadicST → ℝ × ℝ) (𝓝 (q : ℝ × ℝ)) := by
    rw [nhds_subtype_eq_comap, Filter.comap_comap]
    rfl
  have hext : Continuous (dyadicEmbed_denseInducing.extend c) := by
    apply dyadicEmbed_denseInducing.continuous_extend_of_cauchy
    intro q
    rw [hF]
    exact cauchy_dyadic_values c hc q q.2
  have heq (q : NonnegST) : dyadicEmbed_denseInducing.extend c q = dyadicExtend c q := by
    apply dyadicEmbed_denseInducing.extend_eq_of_tendsto
    rw [hF]
    have hclamp : clampT (q : ℝ × ℝ) = q := by
      apply Prod.ext
      · exact max_eq_left q.2
      · rfl
    simpa only [hclamp] using tendsto_dyadicExtend c hc q
  have hclamp : Continuous (fun q : ℝ × ℝ => (⟨clampT q, le_max_right _ _⟩ : NonnegST)) := by
    apply Continuous.subtype_mk
    change Continuous (fun q : ℝ × ℝ => (max q.1 0, q.2))
    fun_prop
  convert hext.comp hclamp using 1
  funext q
  dsimp only [Function.comp_def]
  rw [heq]
  simp only [dyadicExtend, clampT, max_self, max_assoc]

private theorem measurable_dyadicExtend_good (q : ℝ × ℝ) :
    Measurable (fun c : {c : dyadicST → ℂ // locallyGood c} => dyadicExtend c.1 q) := by
  apply measurable_of_tendsto_metrizable
    (f := fun n (c : {c : dyadicST → ℂ // locallyGood c}) => c.1 (dyadicApprox q n))
  · intro n
    exact (measurable_pi_apply (dyadicApprox q n)).comp measurable_subtype_coe
  · rw [tendsto_pi_nhds]
    intro c
    have hseq : Tendsto (dyadicApprox q) atTop
        (Filter.comap (Subtype.val : dyadicST → ℝ × ℝ) (𝓝 (clampT q))) :=
      tendsto_comap_iff.mpr (dyadicApprox_tendsto q)
    exact (tendsto_dyadicExtend c.1 c.2 q).comp hseq

private def goodExtension (c : {c : dyadicST → ℂ // locallyGood c}) : C(ℝ × ℝ, ℂ) :=
  ⟨dyadicExtend c.1, continuous_dyadicExtend c.1 c.2⟩

private theorem measurable_goodExtension : Measurable goodExtension := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  exact measurable_dyadicExtend_good q

private theorem isClosed_linSpace (M : ℝ) : IsClosed (linSpace M) := by
  simp only [linSpace, ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro x
    exact isClosed_eq (continuous_eval_const (t, x)) (continuous_eval_const (max t 0, x))
  · apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro x
    exact isClosed_eq (continuous_eval_const (t, x + 2 * Real.pi * M))
      (continuous_eval_const (t, x))
  · apply isClosed_iInter
    intro x
    exact isClosed_eq (continuous_eval_const (0, x)) continuous_const

private theorem goodExtension_mem_iff (M : ℝ) (c : {c : dyadicST → ℂ // locallyGood c}) :
    goodExtension c ∈ linSpace M ↔ linGood M c.1 := by
  constructor
  · intro h
    refine ⟨c.2, ?_, ?_⟩
    · intro z
      exact h.2.1 z.1 z.2
    · exact h.2.2
  · intro h
    refine ⟨?_, ?_, h.2.2⟩
    · intro t x
      simp only [goodExtension, ContinuousMap.coe_mk, dyadicExtend, clampT, max_self, max_assoc]
    · intro t x
      exact h.2.1 (t, x)

private theorem measurable_linExt (M : ℝ) : Measurable (linExt M) := by
  classical
  apply measurable_of_restrict_of_restrict_compl measurableSet_locallyGood
  · have hm : Measurable (fun c : {c : dyadicST → ℂ // locallyGood c} =>
        if goodExtension c ∈ linSpace M then goodExtension c else 0) :=
      measurable_goodExtension.ite ((isClosed_linSpace M).measurableSet.preimage
        measurable_goodExtension) measurable_const
    convert hm using 1
    funext c
    dsimp only [Set.domRestrict]
    by_cases hp : goodExtension c ∈ linSpace M
    · have hg := (goodExtension_mem_iff M c).mp hp
      simp only [linExt, hg, continuous_dyadicExtend c.1 c.2, and_self, dite_true, hp, ite_true]
      rfl
    · have hg : ¬ linGood M c.1 := fun h => hp ((goodExtension_mem_iff M c).mpr h)
      simp only [linExt, hg, false_and, dite_false, hp, ite_false]
  · have heq : (fun c : {c : dyadicST → ℂ // ¬ locallyGood c} => linExt M c.1) =
        (fun _ => (0 : C(ℝ × ℝ, ℂ))) := by
      funext c
      have hnot : ¬ (linGood M c.1 ∧ Continuous (dyadicExtend c.1)) :=
        fun h => c.2 h.1.1
      simp [linExt, hnot]
    change Measurable (fun c : {c : dyadicST → ℂ // ¬ locallyGood c} => linExt M c.1)
    rw [heq]
    exact measurable_const

private theorem measurable_noise_window {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (I : Set ℝ) (j : Bool) (h : ℝ × ℝ → ℝ)
    (hh : MemLp h 2 stMeasure) (hs : Function.support h ⊆ I ×ˢ univ) :
    Measurable[windowSigma P W I] (W j h) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (W j h) inferInstance ≤ nullSigma P ⊔
    ⨆ (j : Bool) (h : ℝ × ℝ → ℝ) (_ : MemLp h 2 stMeasure ∧ Function.support h ⊆ I ×ˢ univ),
      MeasurableSpace.comap (W j h) inferInstance
  exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le h (le_iSup_of_le ⟨hh, hs⟩ le_rfl)))

private theorem heatKerM_support_time (M t x : ℝ) :
    Function.support (heatKerM M t x) ⊆ Ioi (0 : ℝ) ×ˢ univ := by
  intro z hz
  refine ⟨?_, mem_univ _⟩
  by_contra hzt
  have hnot : z ∉ Ioo 0 t ×ˢ Ico (-(Real.pi * M)) (Real.pi * M) := fun h => hzt h.1.1
  exact hz (by simp [heatKerM, hnot])

private theorem measurable_linearObject_window {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (M : ℝ) (hM : 0 < M) :
    Measurable[windowSigma P W (Ioi 0)] (linearObject M W) := by
  have hcoords : Measurable[windowSigma P W (Ioi 0)] (linCoords M W) := by
    apply (@measurable_pi_iff Ω dyadicST (fun _ => ℂ)
      (windowSigma P W (Ioi 0)) (fun _ => inferInstance) (linCoords M W)).mpr
    intro d
    have h1 := measurable_noise_window P W (Ioi 0) false (heatKerM M d.1.1 d.1.2)
      (memLp_heatKerM M _ _ hM) (heatKerM_support_time M _ _)
    have h2 := measurable_noise_window P W (Ioi 0) true (heatKerM M d.1.1 d.1.2)
      (memLp_heatKerM M _ _ hM) (heatKerM_support_time M _ _)
    have hmk : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
      convert (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const) using 1
      · funext p
        exact Complex.mk_eq_add_mul_I p.1 p.2
    exact measurable_const.mul (hmk.measurable.comp (h1.prodMk h2))
  exact (measurable_linExt M).comp hcoords

private abbrev NoiseIndex := Bool × {h : ℝ × ℝ → ℝ // MemLp h 2 stMeasure}

private def noiseCoordinates {Ω : Type*} (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ)
    (ω : Ω) (i : NoiseIndex) : ℝ := W i.1 i.2.1 ω

private theorem measurable_noiseCoordinates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) :
    Measurable (noiseCoordinates W) := by
  exact measurable_pi_iff.mpr (fun i => hW.measurable i.1 i.2.1 i.2.2)

private theorem map_noiseCoordinates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) :
    P.map (noiseCoordinates W) = noiseP.map (noiseCoordinates stdNoise) := by
  let : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  apply map_eq_of_isGaussianProcess P noiseP
    (fun i : NoiseIndex => W i.1 i.2.1) (fun i : NoiseIndex => stdNoise i.1 i.2.1)
    hW.isGaussianProcess isIsonormalPair_stdNoise.isGaussianProcess
    (fun i => hW.measurable i.1 i.2.1 i.2.2)
    (fun i => isIsonormalPair_stdNoise.measurable i.1 i.2.1 i.2.2)
    (fun i => hW.integral_eq_zero i.1 i.2.1 i.2.2)
    (fun i => isIsonormalPair_stdNoise.integral_eq_zero i.1 i.2.1 i.2.2)
  intro i j
  rw [hW.integral_mul i.1 j.1 i.2.1 j.2.1 i.2.2 j.2.2,
    isIsonormalPair_stdNoise.integral_mul i.1 j.1 i.2.1 j.2.1 i.2.2 j.2.2]

private def coordinatesToLinCoords (M : ℝ) (hM : 0 < M) (f : NoiseIndex → ℝ)
    (d : dyadicST) : ℂ :=
  (Real.sqrt 2 : ℂ) * ⟨f (false, ⟨heatKerM M d.1.1 d.1.2, memLp_heatKerM M _ _ hM⟩),
    f (true, ⟨heatKerM M d.1.1 d.1.2, memLp_heatKerM M _ _ hM⟩)⟩

private theorem measurable_coordinatesToLinCoords (M : ℝ) (hM : 0 < M) :
    Measurable (coordinatesToLinCoords M hM) := by
  apply measurable_pi_iff.mpr
  intro d
  have hmk : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
    convert (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const) using 1
    · funext p
      exact Complex.mk_eq_add_mul_I p.1 p.2
  have h1 : Measurable (fun f : NoiseIndex → ℝ =>
      f (false, ⟨heatKerM M d.1.1 d.1.2, memLp_heatKerM M _ _ hM⟩)) := measurable_pi_apply _
  have h2 : Measurable (fun f : NoiseIndex → ℝ =>
      f (true, ⟨heatKerM M d.1.1 d.1.2, memLp_heatKerM M _ _ hM⟩)) := measurable_pi_apply _
  exact measurable_const.mul (hmk.measurable.comp (h1.prodMk h2))

private theorem integral_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, (f ω - g ω) ^ 2 ∂P) = (∫ ω, f ω * f ω ∂P) +
      (∫ ω, g ω * g ω ∂P) - 2 * ∫ ω, f ω * g ω ∂P := by
  have heq : (fun ω => (f ω - g ω) ^ 2) =
      (fun ω => f ω * f ω + g ω * g ω - 2 * (f ω * g ω)) := by funext ω; ring
  rw [heq]
  calc
    _ = (∫ ω, f ω * f ω + g ω * g ω ∂P) - ∫ ω, 2 * (f ω * g ω) ∂P :=
      integral_sub (f := fun ω => f ω * f ω + g ω * g ω)
        ((hf.integrable_mul hf).add (hg.integrable_mul hg)) ((hf.integrable_mul hg).const_mul 2)
    _ = _ := by
      rw [integral_add (f := fun ω => f ω * f ω) (g := fun ω => g ω * g ω)
        (hf.integrable_mul hf) (hg.integrable_mul hg), integral_const_mul]

private theorem real_noise_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) (h : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) : MemLp (W j h) 2 P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval (j, ⟨h, hh⟩)).memLp_two

private theorem integral_real_noise_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) (h g : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure) :
    (∫ ω, (W j h ω - W j g ω) ^ 2 ∂P) = ∫ z, (h z - g z) ^ 2 ∂stMeasure := by
  rw [integral_sub_sq (real_noise_memLp hW j h hh) (real_noise_memLp hW j g hg),
    integral_sub_sq hh hg, hW.integral_mul j j h h hh hh,
    hW.integral_mul j j g g hg hg, hW.integral_mul j j h g hh hg]
  simp only [ite_true]

private def scaledNoise {Ω : Type*} (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ)
    (h : ℝ × ℝ → ℝ) (ω : Ω) : ℂ := (Real.sqrt 2 : ℂ) * rnoise W h ω

private theorem scaledNoise_parts {Ω : Type*} (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ)
    (h : ℝ × ℝ → ℝ) (ω : Ω) :
    (scaledNoise W h ω).re = Real.sqrt 2 * W false h ω ∧
      (scaledNoise W h ω).im = Real.sqrt 2 * W true h ω := by
  simp [scaledNoise, rnoise, Complex.mul_re, Complex.mul_im]

private theorem scaledNoise_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (h : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) : MemLp (scaledNoise W h) 2 P := by
  apply memLp_re_im_iff.mp
  constructor
  · convert (real_noise_memLp hW false h hh).const_mul (Real.sqrt 2) using 1
    funext ω
    exact (scaledNoise_parts W h ω).1
  · convert (real_noise_memLp hW true h hh).const_mul (Real.sqrt 2) using 1
    funext ω
    exact (scaledNoise_parts W h ω).2

private theorem integral_scaledNoise_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (h g : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure) :
    (∫ ω, ‖scaledNoise W h ω - scaledNoise W g ω‖ ^ 2 ∂P) =
      4 * ∫ z, (h z - g z) ^ 2 ∂stMeasure := by
  have heq (ω : Ω) : ‖scaledNoise W h ω - scaledNoise W g ω‖ ^ 2 =
      2 * (W false h ω - W false g ω) ^ 2 + 2 * (W true h ω - W true g ω) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      (scaledNoise_parts W h ω).1, (scaledNoise_parts W g ω).1,
      (scaledNoise_parts W h ω).2, (scaledNoise_parts W g ω).2]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  simp_rw [heq]
  rw [integral_add (f := fun ω => 2 * (W false h ω - W false g ω) ^ 2)
    (g := fun ω => 2 * (W true h ω - W true g ω) ^ 2)
    (((real_noise_memLp hW false h hh).sub (real_noise_memLp hW false g hg)).integrable_sq.const_mul
      2)
    (((real_noise_memLp hW true h hh).sub (real_noise_memLp hW true g hg)).integrable_sq.const_mul
      2),
    integral_const_mul, integral_const_mul, integral_real_noise_sub_sq hW false h g hh hg,
    integral_real_noise_sub_sq hW true h g hh hg]
  ring

private theorem scaledNoise_gaussian {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (h : ι → ℝ × ℝ → ℝ) (hh : ∀ i, MemLp (h i) 2 stMeasure) :
    IsComplexGaussianFamily P (fun i => scaledNoise W (h i)) := by
  let : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hG := hW.isGaussianProcess.comp_right
    (fun q : ι × Bool => (q.2, (⟨h q.1, hh q.1⟩ : {h // MemLp h 2 stMeasure})))
  refine ⟨?_, ?_, ?_⟩
  · have hs := hG.smul (fun _ => Real.sqrt 2)
    convert hs using 1
    funext q ω
    rcases q with ⟨i, b⟩
    cases b <;> simp [scaledNoise, rnoise, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  · intro i
    have hmk : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
      convert (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const) using 1
      · funext p
        exact Complex.mk_eq_add_mul_I p.1 p.2
    exact measurable_const.mul (hmk.measurable.comp
      ((hW.measurable false (h i) (hh i)).prodMk (hW.measurable true (h i) (hh i))))
  · intro i
    have hi := (scaledNoise_memLp hW (h i) (hh i)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    apply Complex.ext
    · have hre := integral_re hi
      have hz : (∫ ω, (scaledNoise W (h i) ω).re ∂P) = 0 := by
        simp_rw [(scaledNoise_parts W (h i) _).1]
        rw [integral_const_mul, hW.integral_eq_zero false (h i) (hh i), mul_zero]
      exact hre.symm.trans hz
    · have him := integral_im hi
      have hz : (∫ ω, (scaledNoise W (h i) ω).im ∂P) = 0 := by
        simp_rw [(scaledNoise_parts W (h i) _).2]
        rw [integral_const_mul, hW.integral_eq_zero true (h i) (hh i), mul_zero]
      exact him.symm.trans hz

private theorem integral_scaledNoise_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (h : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) :
    (∫ ω, ‖scaledNoise W h ω‖ ^ 2 ∂P) = 4 * ∫ z, h z ^ 2 ∂stMeasure := by
  have heq (ω : Ω) : ‖scaledNoise W h ω‖ ^ 2 =
      2 * (W false h ω) ^ 2 + 2 * (W true h ω) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply,
      (scaledNoise_parts W h ω).1, (scaledNoise_parts W h ω).2]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  simp_rw [heq]
  rw [integral_add (f := fun ω => 2 * W false h ω ^ 2)
    (g := fun ω => 2 * W true h ω ^ 2)
    ((real_noise_memLp hW false h hh).integrable_sq.const_mul
      2)
    ((real_noise_memLp hW true h hh).integrable_sq.const_mul
      2),
    integral_const_mul, integral_const_mul]
  simp only [pow_two]
  rw [hW.integral_mul false false h h hh hh, hW.integral_mul true true h h hh hh]
  simp only [ite_true]
  ring

private def rawLinear {Ω : Type*} (M : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ)
    (q : ℝ × ℝ) (ω : Ω) : ℂ := scaledNoise W (heatKerM M (max q.1 0) q.2) ω

private theorem rawLinear_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M) :
    IsComplexGaussianFamily P (rawLinear M W) :=
  scaledNoise_gaussian hW _ (fun _ => memLp_heatKerM M _ _ hM)

private theorem rawLinear_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M : ℝ) (hM : 0 < M) (q : ℝ × ℝ) :
    (∫ ω, ‖rawLinear M W q ω‖ ^ 2 ∂P) ≤ linA M := by
  change (∫ ω, ‖scaledNoise W (heatKerM M (max q.1 0) q.2) ω‖ ^ 2 ∂P) ≤ linA M
  rw [integral_scaledNoise_sq hW _ (memLp_heatKerM M _ _ hM)]
  calc
    _ ≤ 4 * ((4 * Real.pi)⁻¹ * (M⁻¹ + Real.pi)) :=
      mul_le_mul_of_nonneg_left (integral_heatKerM_sq_le M _ _ hM) (by norm_num)
    _ = M⁻¹ / Real.pi + 1 := by field_simp
    _ ≤ M⁻¹ + 1 := by
      have h := div_le_self (by positivity : 0 ≤ M⁻¹) (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
      linarith
    _ ≤ linA M := by
      have h1 := le_max_left (1 : ℝ) M⁻¹
      have h2 := le_max_right (1 : ℝ) M⁻¹
      dsimp [linA]
      linarith

private theorem rawLinear_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M : ℝ) (hM : 0 < M) (q q' : ℝ × ℝ) (hq : 0 ≤ q.1) (hq' : 0 ≤ q'.1) :
    (∫ ω, ‖rawLinear M W q ω - rawLinear M W q' ω‖ ^ 2 ∂P) ≤
      linA M * (|q.1 - q'.1| ^ (1 / 2 : ℝ) + |q.2 - q'.2|) := by
  simp only [rawLinear, max_eq_left hq, max_eq_left hq']
  rw [integral_scaledNoise_sub_sq hW _ _ (memLp_heatKerM M _ _ hM) (memLp_heatKerM M _ _ hM)]
  apply (mul_le_mul_of_nonneg_left
    (integral_heatKerM_sub_sq_le M _ _ _ _ hM hq hq') (by norm_num : (0 : ℝ) ≤ 4)).trans
  let c := 4 * (2 * Real.pi)⁻¹ * (M⁻¹ + 4)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc : c * 4 ≤ linA M := by
    have h1 := le_max_left (1 : ℝ) M⁻¹
    have h2 := le_max_right (1 : ℝ) M⁻¹
    have hmax : 0 ≤ max (1 : ℝ) M⁻¹ := by positivity
    have heq : c * 4 = 8 * (M⁻¹ + 4) / Real.pi := by
      dsimp [c]
      rw [mul_inv_rev]
      ring
    rw [heq, div_le_iff₀ Real.pi_pos]
    dsimp [linA]
    nlinarith [mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 3) hmax]
  have hc2 : c * 2 ≤ linA M := by linarith
  have hr : 0 ≤ |q.1 - q'.1| ^ (1 / 2 : ℝ) := by positivity
  have hd : 0 ≤ |q.2 - q'.2| := abs_nonneg _
  have ht := mul_le_mul_of_nonneg_right hc2 hr
  have hx := mul_le_mul_of_nonneg_right hc hd
  dsimp [c] at ht hx
  nlinarith

private theorem complexGaussian_comp {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℂ} (hY : IsComplexGaussianFamily P Y) (f : κ → ι) :
    IsComplexGaussianFamily P (fun k => Y (f k)) := by
  refine ⟨?_, fun k => hY.2.1 (f k), fun k => hY.2.2 (f k)⟩
  exact hY.1.comp_right (fun q : κ × Bool => (f q.1, q.2))

private theorem parabolicGrid_time_nonneg (t₀ x₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (d : ℝ × ℝ) (hd : d ∈ parabolicGrid t₀ x₀) : 0 ≤ d.1 := by
  obtain ⟨m, i, j, _, _, rfl⟩ := hd
  dsimp
  positivity

private theorem ae_raw_grid_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M : ℝ) (hM : 0 < M) (t₀ x₀ : ℝ) (ht₀ : 0 ≤ t₀) :
    ∀ᵐ ω ∂P, UniformContinuousOn (fun d => rawLinear M W d ω) (parabolicGrid t₀ x₀) := by
  let : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hA : 0 < linA M := by dsimp [linA]; positivity
  have hG := complexGaussian_comp (rawLinear_gaussian hW M hM)
    (Subtype.val : parabolicGrid t₀ x₀ → ℝ × ℝ)
  exact (gaussian_chaining P t₀ x₀ (linA M) ht₀ hA (rawLinear M W) hG
    (rawLinear_sq_le hW M hM (t₀, x₀))
    (fun d hd e he => rawLinear_sub_sq_le hW M hM d e
      (parabolicGrid_time_nonneg t₀ x₀ ht₀ d hd)
      (parabolicGrid_time_nonneg t₀ x₀ ht₀ e he))).2.2

private theorem dyadic_half_grid_index (k m : ℕ) (i b : ℤ) (hkm : k ≤ m) (hm : 1 ≤ m)
    (hlo : (b : ℝ) / 2 ≤ (i : ℝ) / (2 : ℝ) ^ k)
    (hhi : (i : ℝ) / (2 : ℝ) ^ k ≤ (b : ℝ) / 2 + 1) :
    ∃ j : ℕ, j ≤ 2 ^ m ∧ (i : ℝ) / (2 : ℝ) ^ k = (b : ℝ) / 2 + j / (2 : ℝ) ^ m := by
  let z : ℤ := i * (2 : ℤ) ^ (m - k) - b * (2 : ℤ) ^ (m - 1)
  have hp : (2 : ℝ) ^ m = (2 : ℝ) ^ k * 2 ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  have hp1 : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hleft : (i : ℝ) * (2 : ℝ) ^ (m - k) / (2 : ℝ) ^ m = (i : ℝ) / (2 : ℝ) ^ k := by
    rw [hp]
    field_simp
  have hright : (b : ℝ) * (2 : ℝ) ^ (m - 1) / (2 : ℝ) ^ m = (b : ℝ) / 2 := by
    rw [hp1]
    field_simp
  have hz : (z : ℝ) / (2 : ℝ) ^ m = (i : ℝ) / (2 : ℝ) ^ k - (b : ℝ) / 2 := by
    dsimp [z]
    push_cast
    rw [sub_div, hleft, hright]
  have hz0 : (0 : ℝ) ≤ z := by
    have h : 0 ≤ (z : ℝ) / (2 : ℝ) ^ m := by rw [hz]; linarith
    simpa only [zero_mul] using (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ m)).mp h
  have hzn : (z : ℝ) ≤ (2 : ℝ) ^ m := by
    have h : (z : ℝ) / (2 : ℝ) ^ m ≤ 1 := by rw [hz]; linarith
    exact (div_le_one (by positivity)).mp h
  have hz0I : (0 : ℤ) ≤ z := by exact_mod_cast hz0
  have hcast : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz0I
  refine ⟨z.toNat, ?_, ?_⟩
  · have h : (z.toNat : ℝ) ≤ (2 : ℝ) ^ m := by rw [hcast]; exact hzn
    exact_mod_cast h
  · rw [hcast, hz]
    ring

private theorem dyadic_mem_half_grid (a : ℕ) (b : ℤ) (d : dyadicST)
    (hd : (d : ℝ × ℝ) ∈ Icc ((a : ℝ) / 2) ((a : ℝ) / 2 + 1) ×ˢ
      Icc ((b : ℝ) / 2) ((b : ℝ) / 2 + 1)) :
    (d : ℝ × ℝ) ∈ parabolicGrid ((a : ℝ) / 2) ((b : ℝ) / 2) := by
  obtain ⟨kt, it, ht⟩ := d.2.2.1
  obtain ⟨kx, ix, hx⟩ := d.2.2.2
  let m := max kt kx + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have htm : kt ≤ 2 * m := by dsimp [m]; omega
  have hxm : kx ≤ m := by dsimp [m]; omega
  have hdT : (a : ℝ) / 2 ≤ (it : ℝ) / 2 ^ kt ∧
      (it : ℝ) / 2 ^ kt ≤ (a : ℝ) / 2 + 1 := by simpa only [← ht, mem_Icc] using hd.1
  have hdX : (b : ℝ) / 2 ≤ (ix : ℝ) / 2 ^ kx ∧
      (ix : ℝ) / 2 ^ kx ≤ (b : ℝ) / 2 + 1 := by simpa only [← hx, mem_Icc] using hd.2
  obtain ⟨i, hi, hieq⟩ := dyadic_half_grid_index kt (2 * m) it a htm (by omega)
    (by simpa only [Int.cast_natCast] using hdT.1)
    (by simpa only [Int.cast_natCast] using hdT.2)
  obtain ⟨j, hj, hjeq⟩ := dyadic_half_grid_index kx m ix b hxm hm hdX.1 hdX.2
  have hpow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
  have hipow : (2 : ℕ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  refine ⟨m, i, j, by simpa only [hipow] using hi, hj, ?_⟩
  apply Prod.ext
  · simpa only [ht, hpow, Int.cast_natCast] using hieq
  · exact hx.trans hjeq

private theorem half_box_contains (u v : ℝ) (h : |u - v| ≤ 1 / 2) :
    u ∈ Icc ((⌊2 * min u v⌋ : ℤ) / 2 : ℝ) (((⌊2 * min u v⌋ : ℤ) : ℝ) / 2 + 1) ∧
      v ∈ Icc ((⌊2 * min u v⌋ : ℤ) / 2 : ℝ) (((⌊2 * min u v⌋ : ℤ) : ℝ) / 2 + 1) := by
  have hlo := Int.floor_le (2 * min u v)
  have hhi := Int.lt_floor_add_one (2 * min u v)
  have hab := abs_le.mp h
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv] at hlo hhi ⊢
    constructor <;> constructor <;> linarith
  · rw [min_eq_right hvu] at hlo hhi ⊢
    constructor <;> constructor <;> linarith

private theorem locallyGood_of_half_grids (c : dyadicST → ℂ)
    (X : ℝ × ℝ → ℂ) (hX : ∀ d : dyadicST, X d = c d)
    (hUC : ∀ (a : ℕ) (b : ℤ), UniformContinuousOn X
      (parabolicGrid ((a : ℝ) / 2) ((b : ℝ) / 2))) : locallyGood c := by
  classical
  intro n k
  have hε : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
  choose δ hδ hspec using fun (a : ℕ) (b : ℤ) =>
    Metric.uniformContinuousOn_iff.mp (hUC a b) _ hε
  let S : Finset (ℕ × ℤ) := (Finset.range (2 * n + 1)).product
    (Finset.Icc (-2 * (n : ℤ)) (2 * (n : ℤ)))
  have hS : S.Nonempty := ⟨(0, 0), by simp [S]⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p => δ p.1 p.2) hS
  have hdpos : 0 < min (1 / 2 : ℝ) (δ p.1 p.2) := lt_min (by norm_num) (hδ _ _)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hdpos
  refine ⟨m, ?_⟩
  intro d e hd he hde
  have hclose : dist (d : ℝ × ℝ) e < min (1 / 2 : ℝ) (δ p.1 p.2) := by
    exact hde.trans_lt (by simpa only [one_div] using hm)
  have hdt : |d.1.1 - e.1.1| ≤ 1 / 2 := by
    have hfst := (norm_fst_le ((d : ℝ × ℝ) - (e : ℝ × ℝ)))
    simpa only [Prod.fst_sub, ← dist_eq_norm, Real.dist_eq] using
      hfst.trans (hclose.le.trans (min_le_left _ _))
  have hdx : |d.1.2 - e.1.2| ≤ 1 / 2 := by
    have hsnd := (norm_snd_le ((d : ℝ × ℝ) - (e : ℝ × ℝ)))
    simpa only [Prod.snd_sub, ← dist_eq_norm, Real.dist_eq] using
      hsnd.trans (hclose.le.trans (min_le_left _ _))
  let atime : ℤ := ⌊2 * min d.1.1 e.1.1⌋
  let bx : ℤ := ⌊2 * min d.1.2 e.1.2⌋
  have hat0 : 0 ≤ atime := Int.floor_nonneg.mpr (by
    have hd0 := d.2.1
    have he0 := e.2.1
    positivity)
  have hatcast : (atime.toNat : ℝ) = atime := by exact_mod_cast Int.toNat_of_nonneg hat0
  have htn : min d.1.1 e.1.1 ≤ n := by
    have hnorm := (norm_fst_le (d : ℝ × ℝ)).trans hd
    have hdle := le_abs_self d.1.1
    rw [Real.norm_eq_abs] at hnorm
    exact (min_le_left _ _).trans (hdle.trans hnorm)
  have hatn : atime ≤ 2 * (n : ℤ) := by
    have hfloor := Int.floor_le (2 * min d.1.1 e.1.1)
    have hle : (atime : ℝ) ≤ 2 * (n : ℝ) := by dsimp [atime]; linarith
    exact_mod_cast hle
  have hxn : -(n : ℝ) ≤ min d.1.2 e.1.2 ∧ min d.1.2 e.1.2 ≤ n := by
    have hdn := (norm_snd_le (d : ℝ × ℝ)).trans hd
    have hen := (norm_snd_le (e : ℝ × ℝ)).trans he
    rw [Real.norm_eq_abs] at hdn hen
    have hdabs := abs_le.mp hdn
    have heabs := abs_le.mp hen
    exact ⟨le_min hdabs.1 heabs.1, (min_le_left _ _).trans hdabs.2⟩
  have hbxlo : -2 * (n : ℤ) ≤ bx := by
    apply Int.le_floor.mpr
    push_cast
    linarith [hxn.1]
  have hbxhi : bx ≤ 2 * (n : ℤ) := by
    have hfloor := Int.floor_le (2 * min d.1.2 e.1.2)
    have hle : (bx : ℝ) ≤ 2 * (n : ℝ) := by dsimp [bx]; linarith [hxn.2]
    exact_mod_cast hle
  have hpair : (atime.toNat, bx) ∈ S := by
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr ?_, Finset.mem_Icc.mpr ⟨hbxlo, hbxhi⟩⟩
    have hnat : atime.toNat ≤ 2 * n := by omega
    omega
  have hsmall : dist (d : ℝ × ℝ) e < δ atime.toNat bx :=
    (hclose.trans_le (min_le_right _ _)).trans_le (hmin _ hpair)
  have hT := half_box_contains d.1.1 e.1.1 hdt
  have hB := half_box_contains d.1.2 e.1.2 hdx
  have hdBox : (d : ℝ × ℝ) ∈ Icc ((atime.toNat : ℝ) / 2) ((atime.toNat : ℝ) / 2 + 1) ×ˢ
      Icc ((bx : ℝ) / 2) ((bx : ℝ) / 2 + 1) := by
    rw [hatcast]
    exact ⟨hT.1, hB.1⟩
  have heBox : (e : ℝ × ℝ) ∈ Icc ((atime.toNat : ℝ) / 2) ((atime.toNat : ℝ) / 2 + 1) ×ˢ
      Icc ((bx : ℝ) / 2) ((bx : ℝ) / 2 + 1) := by
    rw [hatcast]
    exact ⟨hT.2, hB.2⟩
  have h := hspec atime.toNat bx d (dyadic_mem_half_grid _ _ d hdBox)
    e (dyadic_mem_half_grid _ _ e heBox) hsmall
  rw [dist_eq_norm, hX d, hX e] at h
  exact h.le

private theorem ae_locallyGood_linCoords {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M) :
    ∀ᵐ ω ∂P, locallyGood (linCoords M W ω) := by
  have hboxes : ∀ᵐ ω ∂P, ∀ (a : ℕ) (b : ℤ), UniformContinuousOn
      (fun d => rawLinear M W d ω) (parabolicGrid ((a : ℝ) / 2) ((b : ℝ) / 2)) :=
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b =>
      ae_raw_grid_uniform hW M hM _ _ (by positivity)))
  filter_upwards [hboxes] with ω hω
  apply locallyGood_of_half_grids _ (fun d => rawLinear M W d ω) _ hω
  intro d
  simp only [rawLinear, linCoords, scaledNoise, max_eq_left d.2.1]

private def preExtension (c : dyadicST → ℂ) : C(ℝ × ℝ, ℂ) := by
  classical
  exact if hc : locallyGood c then goodExtension ⟨c, hc⟩ else 0

private def preLinearObject {Ω : Type*} (M : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ)
    (ω : Ω) : C(ℝ × ℝ, ℂ) := preExtension (linCoords M W ω)

private theorem preExtension_apply (c : dyadicST → ℂ) (hc : locallyGood c) (q : ℝ × ℝ) :
    preExtension c q = dyadicExtend c q := by
  classical
  simp only [preExtension, hc, dite_true, goodExtension, ContinuousMap.coe_mk]

private theorem rawLinear_dyadic {Ω : Type*} (M : ℝ)
    (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (ω : Ω) (d : dyadicST) :
    rawLinear M W d ω = linCoords M W ω d := by
  simp only [rawLinear, scaledNoise, linCoords, max_eq_left d.2.1]

private theorem rawLinear_clamp {Ω : Type*} (M : ℝ)
    (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (q : ℝ × ℝ) :
    rawLinear M W (clampT q) = rawLinear M W q := by
  funext ω
  simp only [rawLinear, clampT, max_self, max_assoc]

private theorem rawLinear_dyadic_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M : ℝ) (hM : 0 < M) (q : ℝ × ℝ) :
    TendstoInMeasure P (fun n => rawLinear M W (dyadicApprox q n)) atTop (rawLinear M W q) := by
  let B (z : ℝ × ℝ) := linA M *
    (|z.1 - (clampT q).1| ^ (1 / 2 : ℝ) + |z.2 - (clampT q).2|)
  have hB : Continuous B := by dsimp [B]; fun_prop (disch := norm_num)
  have hBlim : Tendsto (fun n => B (dyadicApprox q n)) atTop (𝓝 0) := by
    have h0 : B (clampT q) = 0 := by dsimp [B]; norm_num
    simpa only [h0, Function.comp_def] using
      (hB.tendsto (clampT q)).comp (dyadicApprox_tendsto q)
  let J (n : ℕ) := ∫ ω, ‖rawLinear M W (dyadicApprox q n) ω - rawLinear M W q ω‖ ^ 2 ∂P
  have hJ : Tendsto J atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun ω => sq_nonneg _)) (fun n => ?_) hBlim
    have h := rawLinear_sub_sq_le hW M hM (dyadicApprox q n) (clampT q)
      (dyadicApprox q n).2.1 (le_max_right _ _)
    simpa only [rawLinear_clamp] using h
  have heq (n : ℕ) : eLpNorm (rawLinear M W (dyadicApprox q n) - rawLinear M W q) 2 P =
      ENNReal.ofReal (Real.sqrt (J n)) := by
    have hN : MemLp (rawLinear M W (dyadicApprox q n) - rawLinear M W q) 2 P :=
      (scaledNoise_memLp hW _ (memLp_heatKerM M _ _ hM)).sub
        (scaledNoise_memLp hW _ (memLp_heatKerM M _ _ hM))
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hN]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Pi.sub_apply, J]
    rw [Real.sqrt_eq_rpow]
    norm_num
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  have h := (ENNReal.continuous_ofReal.tendsto (Real.sqrt 0)).comp
    ((Real.continuous_sqrt.tendsto 0).comp hJ)
  simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero, heq] using h

private theorem preLinearObject_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M : ℝ) (hM : 0 < M) (q : ℝ × ℝ) :
    (fun ω => preLinearObject M W ω q) =ᵐ[P] rawLinear M W q := by
  obtain ⟨ns, hns, hlim⟩ := (rawLinear_dyadic_tendstoInMeasure hW M hM q).exists_seq_tendsto_ae
  filter_upwards [ae_locallyGood_linCoords hW M hM, hlim] with ω hgood hω
  have hseq : Tendsto (dyadicApprox q) atTop
      (Filter.comap (Subtype.val : dyadicST → ℝ × ℝ) (𝓝 (clampT q))) :=
    tendsto_comap_iff.mpr (dyadicApprox_tendsto q)
  have hext := (tendsto_dyadicExtend (linCoords M W ω) hgood q).comp
    (hseq.comp hns.tendsto_atTop)
  have hraw : Tendsto (fun n => rawLinear M W (dyadicApprox q (ns n)) ω)
      atTop (𝓝 (dyadicExtend (linCoords M W ω) q)) := by
    simpa only [rawLinear_dyadic, Function.comp_def] using hext
  change preExtension (linCoords M W ω) q = rawLinear M W q ω
  rw [preExtension_apply _ hgood]
  exact tendsto_nhds_unique hraw hω

private theorem rawLinear_periodic {Ω : Type*} (M : ℝ) (hM : 0 < M)
    (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (q : ℝ × ℝ) :
    rawLinear M W (q.1, q.2 + 2 * Real.pi * M) = rawLinear M W q := by
  funext ω
  dsimp [rawLinear]
  rw [(heatKerM_periodic M (max q.1 0) 0 q.2 0 0 hM).1]

private theorem rawLinear_zero_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M : ℝ) (hM : 0 < M) (x : ℝ) : rawLinear M W (0, x) =ᵐ[P] 0 := by
  have hk : heatKerM M 0 x = 0 := by
    funext z
    simp [heatKerM]
  have hmem : MemLp (rawLinear M W (0, x)) 2 P :=
    scaledNoise_memLp hW _ (memLp_heatKerM M _ _ hM)
  have hint : (∫ ω, ‖rawLinear M W (0, x) ω‖ ^ 2 ∂P) = 0 := by
    change (∫ ω, ‖scaledNoise W (heatKerM M (max 0 0) x) ω‖ ^ 2 ∂P) = 0
    rw [integral_scaledNoise_sq hW _ (memLp_heatKerM M _ _ hM)]
    simp only [max_self, hk, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, mul_zero]
  have hzero := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
    (hmem.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))).mp hint
  filter_upwards [hzero] with ω hω
  simpa only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] using hω

private theorem ae_linGood_linCoords {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M) :
    ∀ᵐ ω ∂P, linGood M (linCoords M W ω) ∧ Continuous (dyadicExtend (linCoords M W ω)) := by
  have hper : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ,
      preLinearObject M W ω ((q.1 : ℝ), (q.2 : ℝ) + 2 * Real.pi * M) =
        preLinearObject M W ω ((q.1 : ℝ), (q.2 : ℝ)) := by
    apply ae_all_iff.mpr
    intro q
    filter_upwards [preLinearObject_ae_eq hW M hM ((q.1 : ℝ), (q.2 : ℝ) + 2 * Real.pi * M),
      preLinearObject_ae_eq hW M hM ((q.1 : ℝ), (q.2 : ℝ))] with ω h1 h2
    rw [h1, h2, rawLinear_periodic M hM W ((q.1 : ℝ), (q.2 : ℝ))]
  have hzero : ∀ᵐ ω ∂P, ∀ x : ℚ, preLinearObject M W ω (0, (x : ℝ)) = 0 := by
    apply ae_all_iff.mpr
    intro x
    filter_upwards [preLinearObject_ae_eq hW M hM (0, (x : ℝ)), rawLinear_zero_ae hW M hM x]
      with ω h1 h2
    exact h1.trans h2
  filter_upwards [ae_locallyGood_linCoords hW M hM, hper, hzero] with ω hloc hp hz
  have hDR : DenseRange (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hperiodic : (fun q : ℝ × ℝ => preLinearObject M W ω (q.1, q.2 + 2 * Real.pi * M)) =
      (preLinearObject M W ω : ℝ × ℝ → ℂ) := by
    apply hDR.equalizer
      ((preLinearObject M W ω).continuous.comp (by fun_prop))
      (preLinearObject M W ω).continuous
    exact funext hp
  have hzeroAll : (fun x : ℝ => preLinearObject M W ω (0, x)) = (fun _ => (0 : ℂ)) := by
    apply Rat.denseRange_cast.equalizer
      ((preLinearObject M W ω).continuous.comp (by fun_prop)) continuous_const
    exact funext hz
  refine ⟨⟨hloc, ?_, ?_⟩, continuous_dyadicExtend _ hloc⟩
  · intro q
    have h := congr_fun hperiodic q
    simpa only [preLinearObject, preExtension_apply _ hloc] using h
  · intro x
    have h := congr_fun hzeroAll x
    simpa only [preLinearObject, preExtension_apply _ hloc] using h

private theorem linearObject_ae_eq_pre {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M) :
    linearObject M W =ᵐ[P] preLinearObject M W := by
  classical
  filter_upwards [ae_linGood_linCoords hW M hM] with ω hω
  have hl : locallyGood (linCoords M W ω) := hω.1.1
  simp only [linearObject, linExt, hω.1, hω.2, and_self, dite_true,
    preLinearObject, preExtension, hl, goodExtension]

private theorem measurable_linearObject_ambient {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M) :
    Measurable (linearObject M W) :=
  (measurable_linExt M).comp
    ((measurable_coordinatesToLinCoords M hM).comp (measurable_noiseCoordinates hW))

private theorem complexGaussian_congr {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z : ι → Ω → ℂ} (hY : IsComplexGaussianFamily P Y)
    (hYZ : ∀ i, Y i =ᵐ[P] Z i) (hZ : ∀ i, Measurable (Z i)) : IsComplexGaussianFamily P Z := by
  refine ⟨hY.1.congr ?_, hZ, ?_⟩
  · intro q
    filter_upwards [hYZ q.1] with ω hω
    rw [hω]
  · intro i
    rw [← integral_congr_ae (hYZ i)]
    exact hY.2.2 i

private theorem integral_scaledNoise_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (h g : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure) :
    (∫ ω, scaledNoise W h ω * starRingEnd ℂ (scaledNoise W g ω) ∂P) =
        4 * ∫ z, h z * g z ∂stMeasure ∧
      (∫ ω, scaledNoise W h ω * scaledNoise W g ω ∂P) = 0 := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    rfl
  have hprod (ω : Ω) : scaledNoise W h ω * starRingEnd ℂ (scaledNoise W g ω) =
      2 * (rnoise W h ω * starRingEnd ℂ (rnoise W g ω)) := by
    simp only [scaledNoise, map_mul, Complex.conj_ofReal]
    calc
      _ = (Real.sqrt 2 : ℂ) ^ 2 * (rnoise W h ω * starRingEnd ℂ (rnoise W g ω)) := by ring
      _ = _ := by rw [hs]
  have hprod' (ω : Ω) : scaledNoise W h ω * scaledNoise W g ω =
      2 * (rnoise W h ω * rnoise W g ω) := by
    dsimp [scaledNoise]
    calc
      _ = (Real.sqrt 2 : ℂ) ^ 2 * (rnoise W h ω * rnoise W g ω) := by ring
      _ = _ := by rw [hs]
  constructor
  · simp_rw [hprod]
    rw [integral_const_mul, (hW.integral_rnoise_mul h g hh hg).1]
    ring
  · simp_rw [hprod']
    rw [integral_const_mul, (hW.integral_rnoise_mul h g hh hg).2, mul_zero]

private theorem unit_grid_sup (t₀ x₀ : ℝ) (f : C(ℝ × ℝ, ℂ)) :
    (⨆ q ∈ Icc t₀ (t₀ + 1) ×ˢ Icc x₀ (x₀ + 1), ‖f q‖ₑ) =
      ⨆ q ∈ parabolicGrid t₀ x₀, ‖f q‖ₑ := by
  apply le_antisymm
  · refine iSup₂_le fun q hq => ?_
    let r : ℝ × ℝ := (q.1 - t₀, q.2 - x₀)
    have hrT : 0 ≤ r.1 ∧ r.1 ≤ 1 := by dsimp [r]; constructor <;> linarith [hq.1.1, hq.1.2]
    have hrX : 0 ≤ r.2 ∧ r.2 ≤ 1 := by dsimp [r]; constructor <;> linarith [hq.2.1, hq.2.2]
    have hcoord (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
        0 ≤ ((⌊x * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n ∧
          ((⌊x * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
      constructor
      · have h0 : (0 : ℤ) ≤ ⌊x * (2 : ℝ) ^ n⌋ := Int.floor_nonneg.mpr (by positivity)
        exact div_nonneg (by exact_mod_cast h0) (by positivity)
      · apply (div_le_one (by positivity)).mpr
        have hfl := Int.floor_le (x * (2 : ℝ) ^ n)
        have hp : 0 ≤ (2 : ℝ) ^ n := by positivity
        nlinarith
    have hmem (n : ℕ) : (t₀ + (dyadicApprox r n).1.1, x₀ + (dyadicApprox r n).1.2) ∈
        parabolicGrid t₀ x₀ := by
      have hb : (dyadicApprox r n : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
        simpa only [dyadicApprox, max_eq_left hrT.1, mem_prod, mem_Icc] using
          And.intro (hcoord r.1 hrT.1 hrT.2 n) (hcoord r.2 hrX.1 hrX.2 n)
      have hg := dyadic_mem_half_grid 0 0 (dyadicApprox r n) (by simpa using hb)
      obtain ⟨m, i, j, hi, hj, heq⟩ := hg
      refine ⟨m, i, j, hi, hj, ?_⟩
      rw [heq]
      simp
    have hcont : Continuous (fun z : ℝ × ℝ => (t₀ + z.1, x₀ + z.2)) := by fun_prop
    have hseq : Tendsto (fun n => (t₀ + (dyadicApprox r n).1.1, x₀ + (dyadicApprox r n).1.2))
        atTop (𝓝 q) := by
      have h := (hcont.tendsto (clampT r)).comp (dyadicApprox_tendsto r)
      have heq : (t₀ + (clampT r).1, x₀ + (clampT r).2) = q := by
        apply Prod.ext <;> simp [clampT, max_eq_left hrT.1, r]
      simpa only [Function.comp_def, heq] using h
    have hnorm := ((continuous_enorm.comp f.continuous).tendsto q).comp hseq
    exact le_of_tendsto hnorm (Filter.Eventually.of_forall (fun n =>
      le_iSup_of_le _ (le_iSup (fun _ => ‖f _‖ₑ) (hmem n))))
  · refine iSup₂_le fun q hq => ?_
    obtain ⟨m, i, j, hi, hj, rfl⟩ := hq
    have hiR : (i : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hi
    have hjR : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hj
    have hT : (i : ℝ) / (4 : ℝ) ^ m ≤ 1 := (div_le_one (by positivity)).mpr hiR
    have hX : (j : ℝ) / (2 : ℝ) ^ m ≤ 1 := (div_le_one (by positivity)).mpr hjR
    have hmemb : (t₀ + i / (4 : ℝ) ^ m, x₀ + j / (2 : ℝ) ^ m) ∈
        Icc t₀ (t₀ + 1) ×ˢ Icc x₀ (x₀ + 1) :=
      ⟨⟨by dsimp; exact le_add_of_nonneg_right (by positivity), by linarith⟩,
        ⟨by dsimp; exact le_add_of_nonneg_right (by positivity), by linarith⟩⟩
    exact le_iSup_of_le _ (le_iSup (fun _ => ‖f _‖ₑ) hmemb)

private theorem exists_unit_index (a : ℕ) (ha : 1 ≤ a) (u : ℝ) (hu0 : 0 ≤ u)
    (hua : u ≤ a) : ∃ i : Fin a, (i : ℝ) ≤ u ∧ u ≤ (i : ℝ) + 1 := by
  by_cases hf : Nat.floor u < a
  · exact ⟨⟨Nat.floor u, hf⟩, Nat.floor_le hu0, (Nat.lt_floor_add_one u).le⟩
  · have hfa : a ≤ Nat.floor u := by omega
    have hfl := Nat.floor_le hu0
    have hfaR : (a : ℝ) ≤ Nat.floor u := by exact_mod_cast hfa
    have huaeq : u = a := by linarith
    refine ⟨⟨a - 1, by omega⟩, ?_, ?_⟩
    · rw [huaeq]
      exact_mod_cast Nat.sub_le a 1
    · rw [huaeq, Nat.cast_sub ha]
      norm_num

section LinearObject

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}

private theorem dyadicExtend_clamp (c : dyadicST → ℂ) (t x : ℝ) :
    dyadicExtend c (t, x) = dyadicExtend c (max t 0, x) := by
  simp only [dyadicExtend, clampT, max_self, max_assoc]

include mΩ

/-- The linear object lies in `𝒵_M` for every `ω` (Def. S3.5). -/
theorem linearObject_mem_linSpace (M : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (ω : Ω) :
    linearObject M W ω ∈ linSpace M := by
  let _ := mΩ
  classical
  unfold linearObject linExt
  split_ifs with h
  · refine ⟨?_, ?_, ?_⟩
    · intro t x
      exact dyadicExtend_clamp _ t x
    · intro t x
      exact h.1.2.1 (t, x)
    · intro x
      exact h.1.2.2 x
  · exact ⟨by intros; rfl, by intros; rfl, by intros; rfl⟩

/-- Thm. S3.6(a): measurability for the noise σ-algebra, and the extension succeeds almost
surely. -/
theorem IsIsonormalPair.measurable_linearObject (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M) :
    Measurable[windowSigma P W (Set.Ioi 0)] (linearObject M W) ∧
      ∀ᵐ ω ∂P, linGood M (linCoords M W ω) ∧ Continuous (dyadicExtend (linCoords M W ω)) := by
  exact ⟨measurable_linearObject_window P W M hM, ae_linGood_linCoords hW M hM⟩

/-- Thm. S3.6(b): `z(t, x) = √2 ζ'(k^M_{t,x})` almost surely, for every `(t, x)`. -/
theorem IsIsonormalPair.linearObject_ae_eq (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (q : ℝ × ℝ) :
    (fun ω ↦ linearObject M W ω q) =ᵐ[P]
      fun ω ↦ (Real.sqrt 2 : ℂ) * rnoise W (heatKerM M (max q.1 0) q.2) ω := by
  filter_upwards [linearObject_ae_eq_pre hW M hM, preLinearObject_ae_eq hW M hM q]
    with ω h1 h2
  exact (congrArg (fun z : C(ℝ × ℝ, ℂ) => z q) h1).trans h2

/-- Thm. S3.6(b): `z` is a complex Gaussian field with `𝔼[z conj z'] = 4⟨k, k'⟩`,
`𝔼[z z'] = 0`. -/
theorem IsIsonormalPair.linearObject_gaussian (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M) :
    IsComplexGaussianFamily P (fun q : ℝ × ℝ ↦ fun ω ↦ linearObject M W ω q) ∧
      (∀ q q' : ℝ × ℝ, ∫ ω, linearObject M W ω q * starRingEnd ℂ (linearObject M W ω q') ∂P =
        4 * ∫ z, heatKerM M (max q.1 0) q.2 z * heatKerM M (max q'.1 0) q'.2 z ∂stMeasure) ∧
      ∀ q q' : ℝ × ℝ, ∫ ω, linearObject M W ω q * linearObject M W ω q' ∂P = 0 := by
  have hG := complexGaussian_congr (rawLinear_gaussian hW M hM)
    (fun q => (hW.linearObject_ae_eq M hM q).symm)
    (fun q => (ContinuousMap.measurable_eval q).comp (measurable_linearObject_ambient hW M hM))
  refine ⟨hG, ?_, ?_⟩
  · intro q q'
    calc
      _ = ∫ ω, rawLinear M W q ω * starRingEnd ℂ (rawLinear M W q' ω) ∂P := by
        apply integral_congr_ae
        filter_upwards [hW.linearObject_ae_eq M hM q, hW.linearObject_ae_eq M hM q'] with ω h1 h2
        rw [h1, h2]
        rfl
      _ = _ := (integral_scaledNoise_mul hW _ _ (memLp_heatKerM M _ _ hM)
        (memLp_heatKerM M _ _ hM)).1
  · intro q q'
    calc
      _ = ∫ ω, rawLinear M W q ω * rawLinear M W q' ω ∂P := by
        apply integral_congr_ae
        filter_upwards [hW.linearObject_ae_eq M hM q, hW.linearObject_ae_eq M hM q'] with ω h1 h2
        rw [h1, h2]
        rfl
      _ = _ := (integral_scaledNoise_mul hW _ _ (memLp_heatKerM M _ _ hM)
        (memLp_heatKerM M _ _ hM)).2

/-- Thm. S3.6(d): variance and increment bounds, `A_M = 16 max(1, M⁻¹)`. -/
theorem IsIsonormalPair.linearObject_moments (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (t s x y : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∫ ω, ‖linearObject M W ω (t, x)‖ ^ 2 ∂P ≤ linA M ∧
      ∫ ω, ‖linearObject M W ω (t, x) - linearObject M W ω (s, y)‖ ^ 2 ∂P ≤
        linA M * (|t - s| ^ (1 / 2 : ℝ) + |x - y|) := by
  constructor
  · calc
      _ = ∫ ω, ‖rawLinear M W (t, x) ω‖ ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [hW.linearObject_ae_eq M hM (t, x)] with ω hω
        rw [hω]
        rfl
      _ ≤ _ := rawLinear_sq_le hW M hM (t, x)
  · calc
      _ = ∫ ω, ‖rawLinear M W (t, x) ω - rawLinear M W (s, y) ω‖ ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [hW.linearObject_ae_eq M hM (t, x), hW.linearObject_ae_eq M hM (s, y)]
          with ω h1 h2
        rw [h1, h2]
        rfl
      _ ≤ _ := rawLinear_sub_sq_le hW M hM (t, x) (s, y) ht hs

/-- Thm. S3.6(c): the law of `z_M[W']` does not depend on the isonormal pair or the space. -/
theorem IsIsonormalPair.map_linearObject (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M) :
    P.map (linearObject M W) = linLaw M := by
  have hcoords := congrArg (Measure.map (coordinatesToLinCoords M hM)) (map_noiseCoordinates hW)
  rw [Measure.map_map (measurable_coordinatesToLinCoords M hM) (measurable_noiseCoordinates hW),
    Measure.map_map (measurable_coordinatesToLinCoords M hM)
      (measurable_noiseCoordinates isIsonormalPair_stdNoise)] at hcoords
  have h := congrArg (Measure.map (linExt M)) hcoords
  rw [Measure.map_map (measurable_linExt M)
    ((measurable_coordinatesToLinCoords M hM).comp (measurable_noiseCoordinates hW)),
    Measure.map_map (measurable_linExt M)
      ((measurable_coordinatesToLinCoords M hM).comp
        (measurable_noiseCoordinates isIsonormalPair_stdNoise))] at h
  exact h

/-- Thm. S3.6(d): sup moments and Gaussian tails on every box `[t₀, t₀ + a] × [x₀, x₀ + b]`. -/
theorem IsIsonormalPair.linearObject_box (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (t₀ x₀ : ℝ) (ht₀ : 0 ≤ t₀) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ q : ℝ, 1 ≤ q → (∫⁻ ω, (⨆ z ∈ Set.Icc t₀ (t₀ + a) ×ˢ Set.Icc x₀ (x₀ + b),
        ‖linearObject M W ω z‖ₑ) ^ q ∂P) ^ (1 / q) ≤
          ENNReal.ofReal (a * b * chainC0 * Real.sqrt (linA M * q))) ∧
      ∀ lam : ℝ, 1 ≤ lam → P {ω | ENNReal.ofReal (Real.exp 1 * chainC0 * Real.sqrt (linA M * lam)) ≤
        ⨆ z ∈ Set.Icc t₀ (t₀ + a) ×ˢ Set.Icc x₀ (x₀ + b), ‖linearObject M W ω z‖ₑ} ≤
          ENNReal.ofReal (a * b * Real.exp (-lam)) := by
  classical
  let : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let : NeZero a := ⟨by omega⟩
  let : NeZero b := ⟨by omega⟩
  let I := Fin a × Fin b
  let K (i : I) : Set (ℝ × ℝ) :=
    Icc (t₀ + i.1) (t₀ + i.1 + 1) ×ˢ Icc (x₀ + i.2) (x₀ + i.2 + 1)
  let U (i : I) (ω : Ω) : ℝ≥0∞ := ⨆ z ∈ K i, ‖linearObject M W ω z‖ₑ
  let S (ω : Ω) : ℝ≥0∞ := ⨆ z ∈ Icc t₀ (t₀ + a) ×ˢ Icc x₀ (x₀ + b),
    ‖linearObject M W ω z‖ₑ
  have hcover (z : ℝ × ℝ) (hz : z ∈ Icc t₀ (t₀ + a) ×ˢ Icc x₀ (x₀ + b)) :
      ∃ i : I, z ∈ K i := by
    obtain ⟨i, hi0, hi1⟩ := exists_unit_index a ha (z.1 - t₀)
      (by linarith [hz.1.1]) (by linarith [hz.1.2])
    obtain ⟨j, hj0, hj1⟩ := exists_unit_index b hb (z.2 - x₀)
      (by linarith [hz.2.1]) (by linarith [hz.2.2])
    exact ⟨(i, j), ⟨⟨by dsimp [K]; linarith, by dsimp [K]; linarith⟩,
      ⟨by dsimp [K]; linarith, by dsimp [K]; linarith⟩⟩⟩
  have hSle (ω : Ω) : S ω ≤ ⨆ i : I, U i ω := by
    refine iSup₂_le fun z hz => ?_
    obtain ⟨i, hi⟩ := hcover z hz
    exact le_iSup_of_le i (le_iSup_of_le z (le_iSup (fun _ => ‖linearObject M W ω z‖ₑ) hi))
  have hSsum (ω : Ω) : S ω ≤ ∑ i : I, U i ω := by
    apply (hSle ω).trans
    exact iSup_le fun i => Finset.single_le_sum (s := Finset.univ) (f := fun i : I => U i ω)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  have hUmeas (i : I) : Measurable (U i) :=
    (Coupling.measurable_iSup_enorm (K i) (isCompact_Icc.prod isCompact_Icc)).comp
      (measurable_linearObject_ambient hW M hM)
  have hunit (i : I) := gaussian_chaining P (t₀ + i.1) (x₀ + i.2) (linA M)
    (by positivity) (by dsimp [linA]; positivity)
    (fun z ω => linearObject M W ω z)
    (complexGaussian_comp (hW.linearObject_gaussian M hM).1 Subtype.val)
    ((hW.linearObject_moments M hM (t₀ + i.1) (t₀ + i.1) (x₀ + i.2) (x₀ + i.2)
      (by positivity) (by positivity)).1)
    (fun d hd e he => (hW.linearObject_moments M hM d.1 e.1 d.2 e.2
      (parabolicGrid_time_nonneg _ _ (by positivity) d hd)
      (parabolicGrid_time_nonneg _ _ (by positivity) e he)).2)
  have hUmoment (i : I) (q : ℝ) (hq : 1 ≤ q) :
      (∫⁻ ω, U i ω ^ q ∂P) ^ (1 / q) ≤ ENNReal.ofReal (chainC0 * Real.sqrt (linA M * q)) := by
    simpa only [U, K, unit_grid_sup] using (hunit i).1 q hq
  have hUtail (i : I) (lam : ℝ) (hlam : 1 ≤ lam) :
      P {ω | ENNReal.ofReal (Real.exp 1 * chainC0 * Real.sqrt (linA M * lam)) ≤ U i ω} ≤
        ENNReal.ofReal (Real.exp (-lam)) := by
    simpa only [U, K, unit_grid_sup] using (hunit i).2.1 lam hlam
  have hconst (C : ℝ) (hC : 0 ≤ C) :
      (∑ _i : I, ENNReal.ofReal C) = ENNReal.ofReal ((a : ℝ) * b * C) := by
    simp only [Finset.sum_const, Finset.card_univ, I, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    rfl
  constructor
  · intro q hq
    calc
      _ ≤ (∫⁻ ω, (∑ i : I, U i ω) ^ q ∂P) ^ (1 / q) := by
        apply ENNReal.rpow_le_rpow _ (by positivity)
        exact lintegral_mono fun ω => ENNReal.rpow_le_rpow (hSsum ω) (by linarith)
      _ ≤ ∑ i : I, (∫⁻ ω, U i ω ^ q ∂P) ^ (1 / q) := by
        have h := eLpNorm'_sum_le (μ := P) (s := Finset.univ) (f := U)
          (fun i _ => (hUmeas i).aestronglyMeasurable) hq
        simpa [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, Finset.sum_apply] using h
      _ ≤ ∑ i : I, ENNReal.ofReal (chainC0 * Real.sqrt (linA M * q)) :=
        Finset.sum_le_sum (fun i _ => hUmoment i q hq)
      _ = _ := by
        rw [hconst _ (by dsimp [chainC0]; positivity)]
        congr 1
        ring
  · intro lam hlam
    have hsub : {ω | ENNReal.ofReal (Real.exp 1 * chainC0 * Real.sqrt (linA M * lam)) ≤ S ω} ⊆
        ⋃ i : I, {ω |
          ENNReal.ofReal (Real.exp 1 * chainC0 * Real.sqrt (linA M * lam)) ≤ U i ω} := by
      intro ω hω
      obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i : I => U i ω) Finset.univ_nonempty
      exact mem_iUnion.mpr
        ⟨i, hω.trans ((hSle ω).trans (iSup_le (fun j => hi j (Finset.mem_univ j))))⟩
    calc
      _ ≤ P (⋃ i : I, {ω |
          ENNReal.ofReal (Real.exp 1 * chainC0 * Real.sqrt (linA M * lam)) ≤ U i ω}) :=
        measure_mono hsub
      _ ≤ ∑' i : I, P {ω |
          ENNReal.ofReal (Real.exp 1 * chainC0 * Real.sqrt (linA M * lam)) ≤ U i ω} :=
        measure_iUnion_le _
      _ = ∑ i : I, P {ω |
          ENNReal.ofReal (Real.exp 1 * chainC0 * Real.sqrt (linA M * lam)) ≤ U i ω} :=
        tsum_fintype _
      _ ≤ ∑ _i : I, ENNReal.ofReal (Real.exp (-lam)) :=
        Finset.sum_le_sum (fun i _ => hUtail i lam hlam)
      _ = _ := hconst _ (Real.exp_nonneg _)

end LinearObject

end InfiniteVolume.Stochastic
