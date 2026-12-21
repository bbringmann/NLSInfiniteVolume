module

public import InfiniteVolume.Stochastic.Noise

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Wiener–Fubini for an isonormal pair

The noise isometry on real L² spaces commutes with Bochner integration.
Testing against indicators of sets of finite measure identifies the integral
with the integral of any jointly measurable choice of representatives.
-/

public noncomputable section

namespace InfiniteVolume.Stochastic

open MeasureTheory Filter
open scoped Topology

private theorem l2_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (hf : MemLp f 2 μ) :
    ∫ x, f x ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  calc
    ∫ x, f x ^ 2 ∂μ = ∫ x, inner ℝ (hf.toLp f x) (hf.toLp f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = inner ℝ (hf.toLp f) (hf.toLp f) := (L2.inner_def _ _).symm
    _ = ‖hf.toLp f‖ ^ 2 := by simp only [real_inner_self_eq_norm_sq]

private theorem l2_setIntegral_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    ∫ x in s, ‖f x‖ ∂μ ≤ ‖indicatorConstLp 2 hs hμs (1 : ℝ)‖ * ‖f‖ := by
  let g := (Lp.memLp f).norm.toLp (fun x => ‖f x‖)
  have hg : ‖g‖ = ‖f‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), Lp.norm_def]
  calc
    ∫ x in s, ‖f x‖ ∂μ = ∫ x in s, g x ∂μ := by
      apply integral_congr_ae
      exact ae_restrict_of_ae (Lp.memLp f).norm.coeFn_toLp.symm
    _ = inner ℝ (indicatorConstLp 2 hs hμs (1 : ℝ)) g :=
      (L2.inner_indicatorConstLp_one hs hμs g).symm
    _ ≤ ‖indicatorConstLp 2 hs hμs (1 : ℝ)‖ * ‖g‖ := real_inner_le_norm _ _
    _ = _ := by rw [hg]

private theorem l2_rep_integrable_prod {E α : Type*} [MeasurableSpace E]
    [MeasurableSpace α] {m : Measure E} {μ : Measure α} [SFinite m] [SFinite μ]
    (F : E → Lp ℝ 2 μ) (hF : Integrable F m) (f : E → α → ℝ)
    (hf : Measurable (Function.uncurry f)) (hrep : ∀ e, F e =ᵐ[μ] f e)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    Integrable (Function.uncurry f) (m.prod (μ.restrict s)) := by
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  constructor
  · exact Eventually.of_forall fun e =>
      (integrableOn_Lp_of_measure_ne_top (F e) (by norm_num) hμs).congr
        (ae_restrict_of_ae (hrep e))
  · apply (hF.norm.const_mul ‖indicatorConstLp 2 hs hμs (1 : ℝ)‖).mono'
      hf.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [] with e
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    calc
      ∫ x in s, ‖f e x‖ ∂μ = ∫ x in s, ‖F e x‖ ∂μ :=
        integral_congr_ae (ae_restrict_of_ae ((hrep e).symm.fun_comp norm))
      _ ≤ _ := l2_setIntegral_norm_le (F e) hs hμs

private theorem l2_integral_rep {E α : Type*} [MeasurableSpace E] [MeasurableSpace α]
    {m : Measure E} {μ : Measure α} [SFinite m] [SigmaFinite μ]
    (F : E → Lp ℝ 2 μ) (hF : Integrable F m) (f : E → α → ℝ)
    (hf : Measurable (Function.uncurry f)) (hrep : ∀ e, F e =ᵐ[μ] f e) :
    (fun x => ∫ e, f e x ∂m) =ᵐ[μ] ⇑(∫ e, F e ∂m) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hμs
    exact (l2_rep_integrable_prod F hF f hf hrep hs hμs.ne).integral_prod_right
  · intro s _ hμs
    exact integrableOn_Lp_of_measure_ne_top (∫ e, F e ∂m) (by norm_num) hμs.ne
  · intro s hs hμs
    calc
      ∫ x in s, ∫ e, f e x ∂m ∂μ = ∫ e, ∫ x in s, f e x ∂μ ∂m :=
        (integral_integral_swap
          (l2_rep_integrable_prod F hF f hf hrep hs hμs.ne)).symm
      _ = ∫ e, inner ℝ (indicatorConstLp 2 hs hμs.ne (1 : ℝ)) (F e) ∂m := by
        apply integral_congr_ae
        filter_upwards [] with e
        rw [L2.inner_indicatorConstLp_one hs hμs.ne]
        exact integral_congr_ae (ae_restrict_of_ae (hrep e).symm)
      _ = inner ℝ (indicatorConstLp 2 hs hμs.ne (1 : ℝ)) (∫ e, F e ∂m) :=
        integral_inner hF _
      _ = ∫ x in s, (∫ e, F e ∂m) x ∂μ :=
        L2.inner_indicatorConstLp_one hs hμs.ne _

private def noiseL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) (f : Lp ℝ 2 stMeasure) : Lp ℝ 2 P :=
  ((hW.isGaussianProcess.hasGaussianLaw_eval (j, ⟨⇑f, Lp.memLp f⟩)).memLp_two).toLp (W j f)

private theorem noiseL2_rep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) (f : Lp ℝ 2 stMeasure) : noiseL2 hW j f =ᵐ[P] W j f :=
  MemLp.coeFn_toLp _

private theorem noiseL2_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) (f : Lp ℝ 2 stMeasure) : ‖noiseL2 hW j f‖ = ‖f‖ := by
  have hsq : ‖noiseL2 hW j f‖ ^ 2 = ‖f‖ ^ 2 := by
    calc
      ‖noiseL2 hW j f‖ ^ 2 = ∫ ω, W j f ω ^ 2 ∂P :=
        (l2_integral_sq _ _).symm
      _ = ∫ z, f z ^ 2 ∂stMeasure := by
        simpa only [pow_two, ite_true] using
          hW.integral_mul j j f f (Lp.memLp f) (Lp.memLp f)
      _ = ‖f‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (noiseL2 hW j f), norm_nonneg f]

private def noiseL2L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) : Lp ℝ 2 stMeasure →L[ℝ] Lp ℝ 2 P := by
  let A : Lp ℝ 2 stMeasure →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := noiseL2 hW j
      map_add' := by
        intro f g
        apply Lp.ext
        have hc := hW.congr_ae j ⇑(f + g) (fun z => f z + g z)
          (Lp.memLp (f + g)) ((Lp.memLp f).add (Lp.memLp g)) (Lp.coeFn_add f g)
        have hl := hW.linear_ae j 1 1 f g (Lp.memLp f) (Lp.memLp g)
        filter_upwards [noiseL2_rep hW j (f + g), noiseL2_rep hW j f,
          noiseL2_rep hW j g, Lp.coeFn_add (noiseL2 hW j f) (noiseL2 hW j g),
          hc, hl] with ω hfg hf hg ha hc hl
        change (noiseL2 hW j (f + g)) ω = (noiseL2 hW j f + noiseL2 hW j g) ω
        change (noiseL2 hW j f + noiseL2 hW j g) ω =
          noiseL2 hW j f ω + noiseL2 hW j g ω at ha
        rw [hfg, ha, hf, hg, hc]
        simpa only [one_mul] using hl
      map_smul' := by
        intro c f
        apply Lp.ext
        have hc := hW.congr_ae j ⇑(c • f) (fun z => c * f z)
          (Lp.memLp (c • f)) ((Lp.memLp f).const_mul c) (Lp.coeFn_smul c f)
        have hl := hW.linear_ae j c 0 f f (Lp.memLp f) (Lp.memLp f)
        filter_upwards [noiseL2_rep hW j (c • f), noiseL2_rep hW j f,
          Lp.coeFn_smul c (noiseL2 hW j f), hc, hl] with ω hcf hf hs hc hl
        change noiseL2 hW j (c • f) ω = (c • noiseL2 hW j f) ω
        change (c • noiseL2 hW j f) ω = c * noiseL2 hW j f ω at hs
        rw [hcf, hs, hf, hc]
        simpa only [zero_mul, add_zero, RingHom.id_apply, smul_eq_mul] using hl }
  exact A.mkContinuous 1 (fun f => by
    change ‖noiseL2 hW j f‖ ≤ 1 * ‖f‖
    rw [noiseL2_norm hW j f, one_mul])

private theorem noiseL2L_toLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) (h : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) :
    ⇑(noiseL2L hW j (hh.toLp h)) =ᵐ[P] W j h := by
  exact (noiseL2_rep hW j (hh.toLp h)).trans
    (hW.congr_ae j _ h (Lp.memLp _) hh hh.coeFn_toLp)

/-- Lemma S1.5 (Wiener–Fubini, real weights; complex weights by linearity). -/
theorem IsIsonormalPair.wienerFubini {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) {E : Type*}
    [TopologicalSpace E] [CompactSpace E] [TopologicalSpace.MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [IsFiniteMeasure m] (h₁ h₂ : E → ℝ × ℝ → ℝ)
    (hm₁ : ∀ e, MemLp (h₁ e) 2 stMeasure) (hm₂ : ∀ e, MemLp (h₂ e) 2 stMeasure)
    (hc₁ : Continuous fun e ↦ (hm₁ e).toLp (h₁ e))
    (hc₂ : Continuous fun e ↦ (hm₂ e).toLp (h₂ e))
    (hj₁ : Measurable (Function.uncurry h₁)) (hj₂ : Measurable (Function.uncurry h₂))
    (Y : E → Ω → ℂ) (hY : Measurable (Function.uncurry Y))
    (hYe : ∀ e, Y e =ᵐ[P] cnoise W (h₁ e) (h₂ e)) (a : E → ℝ) (ha : Measurable a)
    (hab : ∃ C, ∀ e, |a e| ≤ C) :
    (∀ᵐ ω ∂P, Integrable (fun e ↦ Y e ω) m) ∧
      (fun ω ↦ ∫ e, (a e : ℂ) * Y e ω ∂m) =ᵐ[P]
        cnoise W (fun z ↦ ∫ e, a e * h₁ e z ∂m)
          (fun z ↦ ∫ e, a e * h₂ e z ∂m) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have : SigmaFinite stMeasure := by unfold stMeasure; infer_instance
  let H₁ e := (hm₁ e).toLp (h₁ e)
  let H₂ e := (hm₂ e).toLp (h₂ e)
  have hH₁ : Integrable H₁ m :=
    integrableOn_univ.mp (hc₁.continuousOn.integrableOn_compact isCompact_univ)
  have hH₂ : Integrable H₂ m :=
    integrableOn_univ.mp (hc₂.continuousOn.integrableOn_compact isCompact_univ)
  let A := noiseL2L hW
  let R e := A false (H₁ e) - A true (H₂ e)
  let I e := A true (H₁ e) + A false (H₂ e)
  have hR : Integrable R m :=
    ((A false).integrable_comp hH₁).sub ((A true).integrable_comp hH₂)
  have hI : Integrable I m :=
    ((A true).integrable_comp hH₁).add ((A false).integrable_comp hH₂)
  have hr : Measurable (Function.uncurry fun e ω => (Y e ω).re) :=
    Complex.measurable_re.comp hY
  have hi : Measurable (Function.uncurry fun e ω => (Y e ω).im) :=
    Complex.measurable_im.comp hY
  have hrepR (e) : ⇑(R e) =ᵐ[P] fun ω => (Y e ω).re := by
    filter_upwards [Lp.coeFn_sub (A false (H₁ e)) (A true (H₂ e)),
      noiseL2L_toLp hW false (h₁ e) (hm₁ e),
      noiseL2L_toLp hW true (h₂ e) (hm₂ e), hYe e] with ω hs h₁ h₂ hY
    change (R e) ω = A false (H₁ e) ω - A true (H₂ e) ω at hs
    rw [hs, h₁, h₂, hY]
    rfl
  have hrepI (e) : ⇑(I e) =ᵐ[P] fun ω => (Y e ω).im := by
    filter_upwards [Lp.coeFn_add (A true (H₁ e)) (A false (H₂ e)),
      noiseL2L_toLp hW true (h₁ e) (hm₁ e),
      noiseL2L_toLp hW false (h₂ e) (hm₂ e), hYe e] with ω hs h₁ h₂ hY
    change (I e) ω = A true (H₁ e) ω + A false (H₂ e) ω at hs
    rw [hs, h₁, h₂, hY]
    rfl
  have hYR : Integrable (Function.uncurry fun e ω => (Y e ω).re) (m.prod P) := by
    simpa only [Measure.restrict_univ] using
      l2_rep_integrable_prod R hR _ hr hrepR MeasurableSet.univ (measure_ne_top P _)
  have hYI : Integrable (Function.uncurry fun e ω => (Y e ω).im) (m.prod P) := by
    simpa only [Measure.restrict_univ] using
      l2_rep_integrable_prod I hI _ hi hrepI MeasurableSet.univ (measure_ne_top P _)
  have hYint : Integrable (Function.uncurry Y) (m.prod P) := by
    apply memLp_one_iff_integrable.mp
    exact memLp_re_im_iff.mp
      ⟨memLp_one_iff_integrable.mpr hYR, memLp_one_iff_integrable.mpr hYI⟩
  refine ⟨hYint.prod_left_ae, ?_⟩
  obtain ⟨C, hC⟩ := hab
  have haTop : MemLp a ⊤ m := memLp_top_of_bound ha.aestronglyMeasurable C
    (Eventually.of_forall fun e => by simpa only [Real.norm_eq_abs] using hC e)
  have hHa₁ : Integrable (fun e => a e • H₁ e) m := hH₁.smul_of_top_right haTop
  have hHa₂ : Integrable (fun e => a e • H₂ e) m := hH₂.smul_of_top_right haTop
  have hRa : Integrable (fun e => a e • R e) m := hR.smul_of_top_right haTop
  have hIa : Integrable (fun e => a e • I e) m := hI.smul_of_top_right haTop
  let B₁ := ∫ e, a e • H₁ e ∂m
  let B₂ := ∫ e, a e • H₂ e ∂m
  let b₁ z := ∫ e, a e * h₁ e z ∂m
  let b₂ z := ∫ e, a e * h₂ e z ∂m
  have hB₁ : ⇑B₁ =ᵐ[stMeasure] b₁ := by
    apply (l2_integral_rep _ hHa₁ (fun e z => a e * h₁ e z)
      ((ha.comp measurable_fst).mul hj₁) ?_).symm
    intro e
    filter_upwards [Lp.coeFn_smul (a e) (H₁ e), (hm₁ e).coeFn_toLp] with z hs hz
    change (a e • H₁ e) z = a e * H₁ e z at hs
    rw [hs, hz]
  have hB₂ : ⇑B₂ =ᵐ[stMeasure] b₂ := by
    apply (l2_integral_rep _ hHa₂ (fun e z => a e * h₂ e z)
      ((ha.comp measurable_fst).mul hj₂) ?_).symm
    intro e
    filter_upwards [Lp.coeFn_smul (a e) (H₂ e), (hm₂ e).coeFn_toLp] with z hs hz
    change (a e • H₂ e) z = a e * H₂ e z at hs
    rw [hs, hz]
  have hbm₁ : MemLp b₁ 2 stMeasure := memLp_congr_ae hB₁ |>.mp (Lp.memLp B₁)
  have hbm₂ : MemLp b₂ 2 stMeasure := memLp_congr_ae hB₂ |>.mp (Lp.memLp B₂)
  have hAB₁ (j) : ⇑(A j B₁) =ᵐ[P] W j b₁ :=
    (noiseL2_rep hW j B₁).trans (hW.congr_ae j _ _ (Lp.memLp B₁) hbm₁ hB₁)
  have hAB₂ (j) : ⇑(A j B₂) =ᵐ[P] W j b₂ :=
    (noiseL2_rep hW j B₂).trans (hW.congr_ae j _ _ (Lp.memLp B₂) hbm₂ hB₂)
  have hAR : (∫ e, a e • R e ∂m) = A false B₁ - A true B₂ := by
    change (∫ e, a e • (A false (H₁ e) - A true (H₂ e)) ∂m) = _
    simp_rw [smul_sub, ← map_smul]
    rw [integral_sub ((A false).integrable_comp hHa₁)
      ((A true).integrable_comp hHa₂), (A false).integral_comp_comm hHa₁,
      (A true).integral_comp_comm hHa₂]
  have hAI : (∫ e, a e • I e ∂m) = A true B₁ + A false B₂ := by
    change (∫ e, a e • (A true (H₁ e) + A false (H₂ e)) ∂m) = _
    simp_rw [smul_add, ← map_smul]
    rw [integral_add ((A true).integrable_comp hHa₁)
      ((A false).integrable_comp hHa₂), (A true).integral_comp_comm hHa₁,
      (A false).integral_comp_comm hHa₂]
  have hrepRa (e) : ⇑(a e • R e) =ᵐ[P] fun ω => a e * (Y e ω).re := by
    filter_upwards [Lp.coeFn_smul (a e) (R e), hrepR e] with ω hs hω
    change (a e • R e) ω = a e * R e ω at hs
    rw [hs, hω]
  have hrepIa (e) : ⇑(a e • I e) =ᵐ[P] fun ω => a e * (Y e ω).im := by
    filter_upwards [Lp.coeFn_smul (a e) (I e), hrepI e] with ω hs hω
    change (a e • I e) ω = a e * I e ω at hs
    rw [hs, hω]
  have hUR := l2_integral_rep _ hRa (fun e ω => a e * (Y e ω).re)
    ((ha.comp measurable_fst).mul hr) hrepRa
  have hUI := l2_integral_rep _ hIa (fun e ω => a e * (Y e ω).im)
    ((ha.comp measurable_fst).mul hi) hrepIa
  rw [hAR] at hUR
  rw [hAI] at hUI
  have hbound : ∀ e, ‖(a e : ℂ)‖ ≤ C := by
    intro e
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hC e
  have hYa : ∀ᵐ ω ∂P, Integrable (fun e => (a e : ℂ) * Y e ω) m := by
    filter_upwards [hYint.prod_left_ae] with ω hω
    exact hω.bdd_mul (Complex.measurable_ofReal.comp ha).aestronglyMeasurable
      (Eventually.of_forall hbound)
  filter_upwards [hUR, hUI, hYa, hAB₁ false, hAB₁ true, hAB₂ false, hAB₂ true,
    Lp.coeFn_sub (A false B₁) (A true B₂),
    Lp.coeFn_add (A true B₁) (A false B₂)] with ω hr hi hω h00 h01 h10 h11 hs ht
  apply Complex.ext
  · have hre := Complex.reCLM.integral_comp_comm hω
    change (∫ e, ((a e : ℂ) * Y e ω).re ∂m) =
      (∫ e, (a e : ℂ) * Y e ω ∂m).re at hre
    rw [← hre]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (∫ e, a e * (Y e ω).re ∂m) = W false b₁ ω - W true b₂ ω
    rw [hr]
    change (A false B₁ - A true B₂) ω = A false B₁ ω - A true B₂ ω at hs
    rw [hs, h00, h11]
  · have him := Complex.imCLM.integral_comp_comm hω
    change (∫ e, ((a e : ℂ) * Y e ω).im ∂m) =
      (∫ e, (a e : ℂ) * Y e ω ∂m).im at him
    rw [← him]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change (∫ e, a e * (Y e ω).im ∂m) = W true b₁ ω + W false b₂ ω
    rw [hi]
    change (A true B₁ + A false B₂) ω = A true B₁ ω + A false B₂ ω at ht
    rw [ht, h01, h10]

end InfiniteVolume.Stochastic
