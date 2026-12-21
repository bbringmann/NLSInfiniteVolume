module

public import InfiniteVolume.Periodic.Fourier
public import InfiniteVolume.Frozen.Defs.GffPartialSum
public import InfiniteVolume.Frozen.Defs.Gff
import InfiniteVolume.Frozen.GFF.SeriesConverges
import InfiniteVolume.GFF.Coefficients
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# FreeField

The measurable realization of the free field: I1, Lemma 1.1 and (G) of
`docs/notes/periodic-flow-strichartz.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `B_cv`: the coefficient sequences whose frozen partial sums converge in `C(ℝ, ℂ)`. -/
def gffConvSet (L : ℝ) : Set (ℤ → ℂ) :=
  {g | ∃ f : C(ℝ, ℂ), Tendsto (fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) atTop (𝓝 f)}

/-- The Borel realization `W` of the free field: the limit on `B_cv`, `0` elsewhere
(Lemma 1.1(b)). -/
noncomputable def gffReal (L : ℝ) (g : ℤ → ℂ) : C(ℝ, ℂ) :=
  (gffConvSet L).indicator (fun g ↦ limUnder atTop fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) g

/-- `Γ(φ) = (⟨k/L⟩ 𝓕_{k/L}(φ))_{k ∈ ℤ}` (Lemma 1.1(d)). -/
noncomputable def scaledCoeffVec (L : ℝ) (φ : C(ℝ, ℂ)) : ℤ → ℂ :=
  fun k ↦ (jp ((k : ℝ) / L) : ℂ) * coeff L k φ

/-- The frozen partial sum is the trigonometric synthesis of its weighted coefficients. -/
theorem gffPartialSum_eq_synthB (L : ℝ) (g : ℤ → ℂ) (M : ℕ) :
    ⇑(gffPartialSum L g M) =
      ⇑(synthB L (Finset.Icc (-(M : ℤ)) M)
        fun k ↦ g k / (jp ((k : ℝ) / L) : ℂ)) := by
  funext x
  simp only [gffPartialSum, ContinuousMap.coe_mk, synthB, FunLike.coe_sum,
    FunLike.coe_smul, modeB, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
    mode, jp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hexp : Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * (x : ℂ) =
      (((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp]
  ring

/-- The frozen partial sums are continuous in their coefficient sequence. -/
theorem continuous_gffPartialSum_coeffs (L : ℝ) (M : ℕ) :
    Continuous fun g : ℤ → ℂ ↦ gffPartialSum L g M := by
  have hEq : (fun g : ℤ → ℂ ↦ gffPartialSum L g M) = fun g ↦
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        (g k / (jp ((k : ℝ) / L) : ℂ)) • mode L k := by
    funext g
    ext x
    rw [gffPartialSum_eq_synthB]
    simp [synthB, modeB, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      sum_apply, smul_apply]
  rw [hEq]
  exact continuous_finsetSum (Finset.Icc (-(M : ℤ)) M) fun k _ =>
    (continuous_apply k).div_const _ |>.smul continuous_const

/-- The realization is measurable and agrees with the limit of the partial sums on `B_cv`. -/
theorem measurable_gffReal (L : ℝ) :
    MeasurableSet (gffConvSet L) ∧ Measurable (gffReal L) ∧
      ∀ g ∈ gffConvSet L,
        Tendsto (fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) atTop (𝓝 (gffReal L g)) := by
  classical
  have hv (m : ℕ) : StronglyMeasurable (fun g : ℤ → ℂ ↦ gffPartialSum L g (2 ^ m)) :=
    (continuous_gffPartialSum_coeffs L (2 ^ m)).stronglyMeasurable
  have hE : MeasurableSet (gffConvSet L) := by
    change MeasurableSet {g : ℤ → ℂ | ∃ f : C(ℝ, ℂ),
      Tendsto (fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) atTop (𝓝 f)}
    exact StronglyMeasurable.measurableSet_exists_tendsto hv
  let modified : ℕ → (ℤ → ℂ) → C(ℝ, ℂ) := fun m g =>
    if g ∈ gffConvSet L then gffPartialSum L g (2 ^ m) else 0
  have hmodified (m : ℕ) : Measurable (modified m) := by
    change Measurable (fun g : ℤ → ℂ =>
      if g ∈ gffConvSet L then gffPartialSum L g (2 ^ m) else 0)
    exact Measurable.ite hE (continuous_gffPartialSum_coeffs L (2 ^ m)).measurable
      measurable_const
  have hpoint (g : ℤ → ℂ) :
      Tendsto (fun m ↦ modified m g) atTop (𝓝 (gffReal L g)) := by
    by_cases hg : g ∈ gffConvSet L
    · have hmem : g ∈ gffConvSet L := hg
      let f := Classical.choose hmem
      have hf : Tendsto (fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) atTop (𝓝 f) :=
        Classical.choose_spec hmem
      have hlim : limUnder atTop (fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) = f :=
        hf.limUnder_eq
      have hreal : gffReal L g = f := by
        simp [gffReal, Set.indicator, hmem, hlim]
      simpa [modified, hmem, hreal] using hf
    · simp [modified, gffReal, Set.indicator, hg]
  have hpointwise : Tendsto modified atTop (𝓝 (gffReal L)) :=
    tendsto_pi_nhds.2 hpoint
  have hconv (g : ℤ → ℂ) (hg : g ∈ gffConvSet L) :
      Tendsto (fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) atTop (𝓝 (gffReal L g)) := by
    simpa [modified, hg] using hpoint g
  exact ⟨hE, measurable_of_tendsto_metrizable hmodified hpointwise, hconv⟩

/-- The realization is periodic with the period of each frozen partial sum. -/
theorem periodic_gffReal (L : ℝ) (hL : 0 < L) (g : ℤ → ℂ) :
    Function.Periodic (gffReal L g) (2 * Real.pi * L) := by
  by_cases hg : g ∈ gffConvSet L
  · obtain ⟨hE, _, hconv⟩ := measurable_gffReal L
    intro x
    have hx' := (continuous_eval_const x).continuousAt.tendsto.comp (hconv g hg)
    have htx' :=
      (continuous_eval_const (x + 2 * Real.pi * L)).continuousAt.tendsto.comp (hconv g hg)
    change Tendsto (fun m : ℕ ↦ gffPartialSum L g (2 ^ m) x) atTop
      (𝓝 (gffReal L g x)) at hx'
    change Tendsto (fun m : ℕ ↦ gffPartialSum L g (2 ^ m) (x + 2 * Real.pi * L)) atTop
      (𝓝 (gffReal L g (x + 2 * Real.pi * L))) at htx'
    have hseq : (fun m : ℕ ↦ gffPartialSum L g (2 ^ m) (x + 2 * Real.pi * L)) =
        fun m ↦ gffPartialSum L g (2 ^ m) x := by
      funext m
      exact InfiniteVolume.periodic_gffPartialSum L hL g (2 ^ m) x
    rw [hseq] at htx'
    exact tendsto_nhds_unique htx' hx'
  · simp [gffReal, hg]

/-- The Fourier coefficients of the realization recover the original sequence. -/
theorem coeff_gffReal (L : ℝ) (hL : 0 < L) (g : ℤ → ℂ) (hg : g ∈ gffConvSet L)
    (k : ℤ) : coeff L k (gffReal L g) = g k / (jp ((k : ℝ) / L) : ℂ) := by
  obtain ⟨_, _, hconv⟩ := measurable_gffReal L
  have hcoeff := (continuous_coeff L k).continuousAt.tendsto.comp (hconv g hg)
  have hlarge : ∀ᶠ m : ℕ in atTop, |(k : ℝ)| < (2 : ℝ) ^ m :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).eventually_gt_atTop _
  have heq : (fun m : ℕ ↦ coeff L k (gffPartialSum L g (2 ^ m))) =ᶠ[atTop]
      fun _ ↦ g k / (jp ((k : ℝ) / L) : ℂ) := by
    filter_upwards [hlarge] with m hm
    have hbound : |k| < ((2 ^ m : ℕ) : ℤ) := by
      exact_mod_cast hm
    have hmem : k ∈ Finset.Icc (-((2 ^ m : ℕ) : ℤ)) ((2 ^ m : ℕ) : ℤ) := by
      simp only [Finset.mem_Icc]
      exact ⟨(abs_lt.mp hbound).1.le, (abs_lt.mp hbound).2.le⟩
    rw [gffPartialSum_eq_synthB, coeff_synthB L hL]
    rw [ite_eq_left hmem]
  have hconst : Tendsto (fun _ : ℕ ↦ g k / (jp ((k : ℝ) / L) : ℂ)) atTop
      (𝓝 (g k / (jp ((k : ℝ) / L) : ℂ))) := tendsto_const_nhds
  have hseq := hconst.congr' heq.symm
  have hval := tendsto_nhds_unique hcoeff hseq
  exact hval

/-- The frozen free-field law is the pushforward of the measurable realization. -/
theorem gff_eq_map_gffReal (L : ℝ) (hL : 0 < L) :
    (Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian) (gffConvSet L)ᶜ = 0 ∧
      gff L = (Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian).map (gffReal L) := by
  let P : Measure (ℤ → ℂ) := Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian
  have hgood : ∀ᵐ g ∂P, g ∈ gffConvSet L := by
    have hseries := InfiniteVolume.gff_series_converges_ae L hL
    exact hseries.mono fun g ⟨f, hf⟩ ↦ ⟨f, hf⟩
  have hnull : P (gffConvSet L)ᶜ = 0 := by
    change P {g | g ∉ gffConvSet L} = 0
    exact ae_iff.mp hgood
  have hlim : (fun g : ℤ → ℂ ↦ limUnder atTop
      (fun m : ℕ ↦ gffPartialSum L g (2 ^ m))) =ᵐ[P] gffReal L := by
    filter_upwards [hgood] with g hg
    have hmem : g ∈ gffConvSet L := hg
    let f := Classical.choose hmem
    have hf : Tendsto (fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) atTop (𝓝 f) :=
      Classical.choose_spec hmem
    have hval : limUnder atTop (fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) = f :=
      hf.limUnder_eq
    simp [gffReal, Set.indicator, hmem, hval]
  refine ⟨hnull, ?_⟩
  rw [InfiniteVolume.gff]
  exact Measure.map_congr hlim

/-- The scaled coefficient vector of the free field has the independent standard Gaussian law. -/
theorem map_scaledCoeffVec_gff (L : ℝ) (hL : 0 < L) :
    (gff L).map (scaledCoeffVec L) = Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian := by
  let P : Measure (ℤ → ℂ) := Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian
  have hW : Measurable (gffReal L) := (measurable_gffReal L).2.1
  have hscaled : Continuous (scaledCoeffVec L) := by
    change Continuous (fun φ : C(ℝ, ℂ) ↦ fun (k : ℤ) ↦
      (jp ((k : ℝ) / L) : ℂ) * coeff L k φ)
    exact continuous_pi fun k ↦ continuous_const.mul (continuous_coeff L k)
  have hgood : ∀ᵐ g ∂P, g ∈ gffConvSet L := by
    have hseries := InfiniteVolume.gff_series_converges_ae L hL
    exact hseries.mono fun g ⟨f, hf⟩ ↦ ⟨f, hf⟩
  have hidentity : (fun g ↦ scaledCoeffVec L (gffReal L g)) =ᵐ[P] fun g ↦ g := by
    filter_upwards [hgood] with g hg
    funext k
    dsimp [scaledCoeffVec]
    rw [coeff_gffReal L hL g hg k]
    have hjpreal : 0 < jp ((k : ℝ) / L) := by
      rw [jp]
      exact Real.sqrt_pos.2 (by positivity)
    have hjp : (jp ((k : ℝ) / L) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hjpreal.ne'
    field_simp
  calc
    (gff L).map (scaledCoeffVec L) = (P.map (gffReal L)).map (scaledCoeffVec L) := by
      rw [(gff_eq_map_gffReal L hL).2]
    _ = P.map (fun g ↦ scaledCoeffVec L (gffReal L g)) := by
      rw [Measure.map_map (hscaled.measurable) hW]
      rfl
    _ = P.map (fun g ↦ g) := Measure.map_congr hidentity
    _ = P := by simp

end InfiniteVolume.Periodic

end
