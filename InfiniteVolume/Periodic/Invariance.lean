module

public import InfiniteVolume.Periodic.Fourier
public import InfiniteVolume.Periodic.Globalization
import InfiniteVolume.Periodic.TruncatedGibbs
import InfiniteVolume.Periodic.Measures
import InfiniteVolume.Probability.FiniteMarginals
import InfiniteVolume.Frozen.Gibbs.Characterization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Invariance

Invariance of the Fourier-coefficient laws: Proposition 9.1 and Corollary 9.2 of
`docs/notes/periodic-flow-strichartz.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `Δ_j U(φ)(t, x) = ∑_{k ∈ B_j} \widehat{U(φ)(t)}(k/L) e_{k/L}(x)` (Corollary 9.2). -/
noncomputable def solBlock (p L : ℝ) (j : ℕ) (t x : ℝ) (φ : C(ℝ, ℂ)) : ℂ :=
  ∑ k ∈ blockModes L j, solCoeff p L t φ k * mode L k x

private theorem galExt_continuous_coord_aux (L N : ℝ) (k : ℤ) :
    Continuous (fun a : GalSpace L N ↦ galExt L N a k) := by
  by_cases hk : k ∈ modes L N
  · simp only [galExt, hk, ↓reduceDIte]
    exact continuous_apply (⟨k, hk⟩ : ↥(modes L N))
  · simp only [galExt, hk, ↓reduceDIte]
    exact continuous_const

private theorem continuous_toGal_coeffVec_aux (L N : ℝ) :
    Continuous (fun φ : C(ℝ, ℂ) ↦ toGal L N (coeffVec L φ)) := by
  apply continuous_pi
  intro k
  exact (continuous_apply k.1).comp (continuous_coeffVec L)

private theorem finite_modes_eventually_aux (L : ℝ) (hL : 0 < L) (J : Finset ℤ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ k ∈ J, k ∈ modes L (2 ^ m) := by
  let R := ∑ k ∈ J, |(k : ℝ) / L|
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hpow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [pow_succ, Nat.cast_succ]
        nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
  refine ⟨n, fun m hm k hk ↦ (mem_modes L (2 ^ m) hL k).2 ?_⟩
  calc
    |(k : ℝ) / L| ≤ R := by
      change |(k : ℝ) / L| ≤ ∑ i ∈ J, |(i : ℝ) / L|
      exact Finset.single_le_sum (s := J) (f := fun i : ℤ ↦ |(i : ℝ) / L|)
        (fun i hi ↦ abs_nonneg ((i : ℝ) / L)) hk
    _ < n := hn
    _ ≤ (2 : ℝ) ^ n := hpow n
    _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm

private theorem cylinder_abs_bound_aux {ι : Type*} [Zero (ι → ℂ)]
    (f : (ι → ℂ) →ᵇ ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a, |f a| ≤ B := by
  obtain ⟨C, hC⟩ := f.map_bounded'
  have hC0 : 0 ≤ C := by
    have := hC (0 : ι → ℂ) 0
    simpa using this
  let B := C + |f 0|
  refine ⟨B, add_nonneg hC0 (abs_nonneg _), fun a ↦ ?_⟩
  have hd : |f a - f 0| ≤ C := by
    change |f.toFun a - f.toFun 0| ≤ C
    simpa only [Real.dist_eq] using hC a 0
  calc
    |f a| = |(f a - f 0) + f 0| := by congr 1; ring
    _ ≤ |f a - f 0| + |f 0| := abs_add_le _ _
    _ ≤ B := add_le_add hd le_rfl

private theorem map_finite_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → β) : IsFiniteMeasure (μ.map f) :=
  Measure.isFiniteMeasure_map μ f

private theorem measurable_solCoeffVec_aux (p : ℝ) (hp3 : 3 ≤ p) (L : ℝ) (hL : 0 < L)
    (t : ℝ) : Measurable (fun φ : C(ℝ, ℂ) ↦ fun k : ℤ ↦ solCoeff p L t φ k) := by
  rw [measurable_pi_iff]
  intro k
  exact measurable_solCoeff p hp3 L hL t k

private theorem map_preimage_eq_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f g : α → β} (hf : Measurable f) (hg : Measurable g)
    (hmap : μ.map f = μ.map g) (s : Set β) (hs : MeasurableSet s) :
    μ (f ⁻¹' s) = μ (g ⁻¹' s) := by
  rw [← Measure.map_apply hf hs, ← Measure.map_apply hg hs, hmap]

/-- Proposition 9.1 (invariance of the Fourier-coefficient laws). -/
theorem map_solCoeff_gibbs (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    (L : ℝ) (hL : 0 < L) (t : ℝ) :
    (gibbs p L).map (fun φ k ↦ solCoeff p L t φ k) = (gibbs p L).map (coeffVec L) := by
  classical
  have hp : 1 < p := by linarith
  have hprob : IsProbabilityMeasure (gibbs p L) := (gibbs_characterization p L hp hL).1
  have hfinite : IsFiniteMeasure (gibbs p L) := ⟨by
    rw [hprob.measure_univ]
    norm_num⟩
  let ρsol := (gibbs p L).map (fun φ k ↦ solCoeff p L t φ k)
  let ρdata := (gibbs p L).map (coeffVec L)
  have hρsol : IsFiniteMeasure ρsol := by
    change IsFiniteMeasure ((gibbs p L).map (fun φ k ↦ solCoeff p L t φ k))
    exact @map_finite_aux _ _ _ _ (gibbs p L) hfinite (fun φ k ↦ solCoeff p L t φ k)
  have hρdata : IsFiniteMeasure ρdata := by
    change IsFiniteMeasure ((gibbs p L).map (coeffVec L))
    exact @map_finite_aux _ _ _ _ (gibbs p L) hfinite (coeffVec L)
  apply InfiniteVolume.measure_eq_of_integral_cylinder_eq
  intro J f
  obtain ⟨B, _hB0, hB⟩ := cylinder_abs_bound_aux f
  obtain ⟨A, _hAmeas, hA0, hA⟩ := exists_globalDomain p hp3 hp5 L hL
  obtain ⟨ε, hε, hTV⟩ := (truncGibbs_tendsto_gibbs p hp L hL).2.2.2
  let Hlim : C(ℝ, ℂ) → ℝ := fun φ ↦ f (fun k : J ↦ solCoeff p L t φ k)
  let Hdata : C(ℝ, ℂ) → ℝ := fun φ ↦ f (fun k : J ↦ coeffVec L φ k)
  let Hgal : ℕ → C(ℝ, ℂ) → ℝ := fun m φ ↦
    f (fun k : J ↦ galCoeff p L (2 ^ m) t φ k)
  have hHdataMeas : Measurable Hdata := by
    apply f.continuous.measurable.comp
    rw [measurable_pi_iff]
    intro k
    exact (continuous_apply k.1).comp (continuous_coeffVec L) |>.measurable
  have hHgalMeas (m : ℕ) : Measurable (Hgal m) := by
    have hflow := (map_galFlow_truncGibbs p hp3 L hL (2 ^ m) t).1
    have htuple : Continuous (fun (φ : C(ℝ, ℂ)) (k : J) ↦
        galCoeff p L (2 ^ m) t φ k) := by
      apply continuous_pi
      intro k
      change Continuous fun φ : C(ℝ, ℂ) ↦
        galExt L (2 ^ m) (galFlow p L (2 ^ m) t (toGal L (2 ^ m) (coeffVec L φ))) k
      exact (galExt_continuous_coord_aux L (2 ^ m) k).comp hflow
    exact f.continuous.measurable.comp htuple.measurable
  have hfull : ∀ᵐ φ ∂gibbs p L, φ ∈ A := by
    apply ae_iff.mpr
    change gibbs p L Aᶜ = 0
    exact hA0
  have hpoint : ∀ᵐ φ ∂gibbs p L,
      Tendsto (fun m ↦ Hgal m φ) atTop (𝓝 (Hlim φ)) := by
    filter_upwards [hfull] with φ hφ
    obtain ⟨_, hSob, u, w, hu⟩ := hA φ hφ
    have hcoord (k : J) :
        Tendsto (fun m ↦ galCoeff p L (2 ^ m) t φ k) atTop
          (𝓝 (solCoeff p L t φ k)) := by
      have hh := hu.tendsto_galCoeff hp3 hp5 hL hSob t k
      rw [hh.2]
      exact hh.1
    have hvec : Tendsto (fun (m : ℕ) (k : J) ↦ galCoeff p L (2 ^ m) t φ k)
        atTop (𝓝 fun k : J ↦ solCoeff p L t φ k) := by
      rw [tendsto_pi_nhds]
      intro k
      exact hcoord k
    exact f.continuous.continuousAt.tendsto.comp hvec
  have hDCT : Tendsto (fun m ↦ ∫ φ, Hgal m φ ∂gibbs p L) atTop
      (𝓝 (∫ φ, Hlim φ ∂gibbs p L)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun m ↦ (hHgalMeas m).aestronglyMeasurable) (integrable_const B)
      (fun m ↦ ae_of_all _ fun φ ↦ by
        rw [Real.norm_eq_abs]
        exact hB _) hpoint
  have hTVlim (m : ℕ) :
      |∫ φ, Hgal m φ ∂truncGibbs p L (2 ^ m) -
        ∫ φ, Hgal m φ ∂gibbs p L| ≤ B * ε m :=
    hTV m (Hgal m) B (hHgalMeas m) (fun φ ↦ hB (fun k : J ↦ galCoeff p L (2 ^ m) t φ k))
  have hTVdata (m : ℕ) :
      |∫ φ, Hdata φ ∂truncGibbs p L (2 ^ m) - ∫ φ, Hdata φ ∂gibbs p L| ≤ B * ε m :=
    hTV m Hdata B hHdataMeas (fun φ ↦ hB (fun k : J ↦ coeffVec L φ k))
  have hBeps : Tendsto (fun m ↦ B * ε m) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hε
  have hlimDiff : Tendsto (fun m ↦
      |(∫ φ, Hgal m φ ∂truncGibbs p L (2 ^ m)) -
        (∫ φ, Hgal m φ ∂gibbs p L)|) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBeps
    · exact fun _ ↦ abs_nonneg _
    · exact hTVlim
  have hlimApprox : Tendsto (fun m ↦ ∫ φ, Hgal m φ ∂truncGibbs p L (2 ^ m))
      atTop (𝓝 (∫ φ, Hlim φ ∂gibbs p L)) := by
    have hdiff : Tendsto (fun m ↦
        (∫ φ, Hgal m φ ∂truncGibbs p L (2 ^ m)) -
          (∫ φ, Hgal m φ ∂gibbs p L)) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa only [Real.norm_eq_abs, sub_zero] using hlimDiff
    have hh := hdiff.add hDCT
    simpa only [sub_add_cancel, zero_add] using hh
  have hdataDiff : Tendsto (fun m ↦
      |(∫ φ, Hdata φ ∂truncGibbs p L (2 ^ m)) - (∫ φ, Hdata φ ∂gibbs p L)|)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBeps
    · exact fun _ ↦ abs_nonneg _
    · exact hTVdata
  have hdataLimit : Tendsto (fun m ↦ ∫ φ, Hdata φ ∂truncGibbs p L (2 ^ m))
      atTop (𝓝 (∫ φ, Hdata φ ∂gibbs p L)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs, sub_zero] using hdataDiff
  obtain ⟨m₀, hmode⟩ := finite_modes_eventually_aux L hL J
  have hstationary (m : ℕ) (hm : m₀ ≤ m) :
      ∫ φ, Hgal m φ ∂truncGibbs p L (2 ^ m) =
        ∫ φ, Hdata φ ∂truncGibbs p L (2 ^ m) := by
    let N := (2 : ℝ) ^ m
    let μN := truncGibbs p L N
    let F := fun φ : C(ℝ, ℂ) ↦ galFlow p L N t (toGal L N (coeffVec L φ))
    let P := fun φ : C(ℝ, ℂ) ↦ toGal L N (coeffVec L φ)
    let evN : C(GalSpace L N, J → ℂ) :=
      ⟨fun a k ↦ galExt L N a k, continuous_pi fun k ↦
        galExt_continuous_coord_aux L N k⟩
    let fN : GalSpace L N →ᵇ ℝ := f.compContinuous evN
    have hF : Continuous F := (map_galFlow_truncGibbs p hp3 L hL N t).1
    have hP : Continuous P := continuous_toGal_coeffVec_aux L N
    have hmapF : μN.map F = galGibbs p L N :=
      (map_galFlow_truncGibbs p hp3 L hL N t).2
    have hmapP : μN.map P = galGibbs p L N := map_toGal_truncGibbs p hp L hL N
    have hmaps : μN.map F = μN.map P := hmapF.trans hmapP.symm
    have hHgal : Hgal m = fun φ ↦ fN (F φ) := by
      funext φ
      rfl
    have hHdata : Hdata = fun φ ↦ fN (P φ) := by
      funext φ
      change f (fun k : J ↦ coeffVec L φ k) =
        f (fun k : J ↦ galExt L N (toGal L N (coeffVec L φ)) k)
      congr 1
      funext k
      change coeff L k φ = galExt L N (toGal L N (coeffVec L φ)) k
      rw [galExt, dite_eq_left (hmode m hm k k.2)]
      rfl
    calc
      _ = ∫ φ, fN (F φ) ∂μN := by rw [hHgal]
      _ = ∫ a, fN a ∂μN.map F :=
        (integral_map hF.measurable.aemeasurable
          fN.continuous.measurable.aestronglyMeasurable).symm
      _ = ∫ a, fN a ∂μN.map P := by rw [hmaps]
      _ = ∫ φ, fN (P φ) ∂μN :=
        integral_map hP.measurable.aemeasurable fN.continuous.measurable.aestronglyMeasurable
      _ = _ := by rw [← hHdata]
  have heventual : (fun m ↦ ∫ φ, Hgal m φ ∂truncGibbs p L (2 ^ m)) =ᶠ[atTop]
      (fun m ↦ ∫ φ, Hdata φ ∂truncGibbs p L (2 ^ m)) := by
    filter_upwards [eventually_ge_atTop m₀] with m hm
    exact hstationary m hm
  have hlimApprox' : Tendsto (fun m ↦ ∫ φ, Hdata φ ∂truncGibbs p L (2 ^ m))
      atTop (𝓝 (∫ φ, Hlim φ ∂gibbs p L)) := hlimApprox.congr' heventual
  have hsolMeas := measurable_solCoeffVec_aux p hp3 L hL t
  have hcyl : Continuous (fun a : ℤ → ℂ ↦ f (fun k : J ↦ a k)) := by
    apply f.continuous.comp
    apply continuous_pi
    intro k
    exact continuous_apply k.1
  calc
    ∫ a, f (fun k : J ↦ a k) ∂ρsol = ∫ φ, Hlim φ ∂gibbs p L := by
      exact integral_map hsolMeas.aemeasurable
        hcyl.measurable.aestronglyMeasurable
    _ = ∫ φ, Hdata φ ∂gibbs p L := tendsto_nhds_unique hlimApprox' hdataLimit
    _ = ∫ a, f (fun k : J ↦ a k) ∂ρdata := by
      exact (integral_map (continuous_coeffVec L).measurable.aemeasurable
        hcyl.measurable.aestronglyMeasurable).symm

/-- Corollary 9.2 (tail bounds for the blocks and for `‖U(φ)(t)‖_{H^σ}`); `C` depends on
`p, L`. -/
theorem gibbs_tail_solBlock (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (j : ℕ) (t x lam : ℝ), 0 < lam →
        gibbs p L {φ | lam < ‖solBlock p L j t x φ‖} ≤
          ENNReal.ofReal (C * Real.exp (-(lam ^ 2 * 2 ^ j / C)))) ∧
      ∀ t K : ℝ, 0 ≤ K → gibbs p L {φ | ENNReal.ofReal K <
          (∑' k : ℤ, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) *
            ‖solCoeff p L t φ k‖ₑ ^ 2) ^ (1 / 2 : ℝ)} ≤
        ENNReal.ofReal (C * Real.exp (-(K ^ 2 / 4))) := by
  classical
  have hp : 1 < p := by linarith
  obtain ⟨Cb, hCb, htailBlock⟩ := gff_tail_blockProj L hL
  obtain ⟨Cs, hCs, _, htailSob⟩ := gibbs_tail_sobolevNorm p hp L hL
  obtain ⟨hZ, _, hdom⟩ := gibbs_le_gff p hp L hL
  let F := 4 * (gibbsZ p L)⁻¹
  let C := max Cb (max F Cs)
  have hF : 0 < F := by dsimp [F]; positivity
  have hC : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le hCb (le_max_left _ _)
  have hCbC : Cb ≤ C := le_max_left _ _
  have hFC : F ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCsC : Cs ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_, ?_⟩
  · intro j t x lam hlam
    let E : Set (ℤ → ℂ) :=
      {a | lam < ‖∑ k ∈ blockModes L j, a k * mode L k x‖}
    have hE : MeasurableSet E := by
      apply measurableSet_lt measurable_const
      fun_prop
    have hsol : {φ : C(ℝ, ℂ) | lam < ‖solBlock p L j t x φ‖} =
        (fun (φ : C(ℝ, ℂ)) (k : ℤ) ↦ solCoeff p L t φ k) ⁻¹' E := by
      ext φ
      change lam < ‖solBlock p L j t x φ‖ ↔
        lam < ‖∑ k ∈ blockModes L j, solCoeff p L t φ k * mode L k x‖
      rw [solBlock]
    have hproj : (fun φ : C(ℝ, ℂ) ↦ blockProj L j φ x) = fun φ : C(ℝ, ℂ) ↦
        ∑ k ∈ blockModes L j, coeffVec L φ k * mode L k x := by
      funext φ
      change synthB L (blockModes L j) (fun k ↦ coeff L k φ) x = _
      simp only [synthB, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, modeB, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        smul_eq_mul, coeffVec]
    have hdata : {φ : C(ℝ, ℂ) | lam < ‖blockProj L j φ x‖} =
        (coeffVec L) ⁻¹' E := by
      ext φ
      change lam < ‖blockProj L j φ x‖ ↔
        lam < ‖∑ k ∈ blockModes L j, coeffVec L φ k * mode L k x‖
      rw [congrFun hproj φ]
    have heq := map_preimage_eq_aux (gibbs p L)
      (measurable_solCoeffVec_aux p hp3 L hL t) (continuous_coeffVec L).measurable
      (map_solCoeff_gibbs p hp3 hp5 L hL t) E hE
    rw [← hsol, ← hdata] at heq
    have hA : 0 ≤ lam ^ 2 * 2 ^ j := by positivity
    have hexp : Real.exp (-(lam ^ 2 * 2 ^ j / Cb)) ≤
        Real.exp (-(lam ^ 2 * 2 ^ j / C)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (div_le_div_of_nonneg_left hA hCb hCbC)
    have hreal : (gibbsZ p L)⁻¹ * (4 * Real.exp (-(lam ^ 2 * 2 ^ j / Cb))) ≤
        C * Real.exp (-(lam ^ 2 * 2 ^ j / C)) := by
      rw [← mul_assoc, show (gibbsZ p L)⁻¹ * 4 = F by dsimp [F]; ring]
      calc
        F * Real.exp (-(lam ^ 2 * 2 ^ j / Cb)) ≤
            F * Real.exp (-(lam ^ 2 * 2 ^ j / C)) :=
          mul_le_mul_of_nonneg_left hexp hF.le
        _ ≤ C * Real.exp (-(lam ^ 2 * 2 ^ j / C)) :=
          mul_le_mul_of_nonneg_right hFC (Real.exp_nonneg _)
    calc
      gibbs p L {φ | lam < ‖solBlock p L j t x φ‖} =
          gibbs p L {φ | lam < ‖blockProj L j φ x‖} := heq
      _ ≤ ENNReal.ofReal (gibbsZ p L)⁻¹ *
          gff L {φ | lam < ‖blockProj L j φ x‖} := hdom _
      _ ≤ ENNReal.ofReal (gibbsZ p L)⁻¹ *
          ENNReal.ofReal (4 * Real.exp (-(lam ^ 2 * 2 ^ j / Cb))) :=
        by gcongr; exact htailBlock j x lam hlam
      _ = ENNReal.ofReal ((gibbsZ p L)⁻¹ *
          (4 * Real.exp (-(lam ^ 2 * 2 ^ j / Cb)))) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
      _ ≤ ENNReal.ofReal (C * Real.exp (-(lam ^ 2 * 2 ^ j / C))) :=
        ENNReal.ofReal_le_ofReal hreal
  · intro t K hK
    let E : Set (ℤ → ℂ) := {a | ENNReal.ofReal K <
      (∑' k : ℤ, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) * ‖a k‖ₑ ^ 2) ^
        (1 / 2 : ℝ)}
    have hE : MeasurableSet E := by
      apply measurableSet_lt measurable_const
      fun_prop
    have hsol : {φ : C(ℝ, ℂ) | ENNReal.ofReal K <
        (∑' k : ℤ, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) *
          ‖solCoeff p L t φ k‖ₑ ^ 2) ^ (1 / 2 : ℝ)} =
        (fun (φ : C(ℝ, ℂ)) (k : ℤ) ↦ solCoeff p L t φ k) ⁻¹' E := by
      ext φ
      rfl
    have hdata : {φ : C(ℝ, ℂ) | ENNReal.ofReal K < sobolevNorm L sigma φ} =
        (coeffVec L) ⁻¹' E := by
      ext φ
      rfl
    have heq := map_preimage_eq_aux (gibbs p L)
      (measurable_solCoeffVec_aux p hp3 L hL t) (continuous_coeffVec L).measurable
      (map_solCoeff_gibbs p hp3 hp5 L hL t) E hE
    rw [← hsol, ← hdata] at heq
    calc
      gibbs p L {φ | ENNReal.ofReal K <
          (∑' k : ℤ, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) *
            ‖solCoeff p L t φ k‖ₑ ^ 2) ^ (1 / 2 : ℝ)} =
          gibbs p L {φ | ENNReal.ofReal K < sobolevNorm L sigma φ} := heq
      _ ≤ ENNReal.ofReal (Cs * Real.exp (-(K ^ 2 / 4))) := htailSob K hK
      _ ≤ ENNReal.ofReal (C * Real.exp (-(K ^ 2 / 4))) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hCsC (Real.exp_nonneg _)

end InfiniteVolume.Periodic

end
