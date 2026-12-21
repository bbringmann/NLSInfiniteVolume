module

public import InfiniteVolume.Frozen.Defs.Gff
public import Mathlib.Probability.Independence.Basic

import InfiniteVolume.Frozen.GFF.SeriesConverges
import InfiniteVolume.GFF.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Proof of the frozen statement `InfiniteVolume.gff_characterization`

Implementation module for `InfiniteVolume/Frozen/GFF/Characterization.lean`. It exports
`InfiniteVolume.GFF.gff_characterization` with exactly the type of the frozen statement. It must
never import the frozen file.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace InfiniteVolume.GFF

private lemma measurable_gffPartialSum (L : ℝ) (M : ℕ) :
    Measurable (fun g : ℤ → ℂ ↦ InfiniteVolume.gffPartialSum L g M) := by
  classical
  apply ContinuousMap.measurable_iff_eval.2
  intro x
  dsimp [InfiniteVolume.gffPartialSum]
  fun_prop

private lemma ae_tendsto_gffLimit (L : ℝ) (hL : 0 < L) :
    ∀ᵐ g ∂(Measure.infinitePi fun _ : ℤ ↦ InfiniteVolume.stdComplexGaussian),
      Tendsto (fun m : ℕ ↦ InfiniteVolume.gffPartialSum L g (2 ^ m)) atTop
        (𝓝 (limUnder atTop fun m : ℕ ↦ InfiniteVolume.gffPartialSum L g (2 ^ m))) := by
  filter_upwards [InfiniteVolume.gff_series_converges_ae L hL] with g hg
  obtain ⟨f, hf⟩ := hg
  exact tendsto_nhds_limUnder ⟨f, hf⟩

/-- The Gaussian free field law is the law of the almost-sure limit of its partial sums. -/
theorem gff_characterization (L : ℝ) (hL : 0 < L) :
    (∃ F : (ℤ → ℂ) → C(ℝ, ℂ),
        AEMeasurable F (Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian) ∧
        (∀ᵐ g ∂(Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian),
          Tendsto (fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) atTop (𝓝 (F g))) ∧
        (Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian).map F = gff L) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : ℤ → Ω → ℂ), (∀ k, Measurable (g k)) → (∀ k, P.map (g k) = stdComplexGaussian) →
      iIndepFun g P →
      ∀ F : Ω → C(ℝ, ℂ),
        (∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ gffPartialSum L (fun k ↦ g k ω) (2 ^ m)) atTop
          (𝓝 (F ω))) →
        P.map F = gff L := by
  classical
  let μ : Measure (ℤ → ℂ) :=
    Measure.infinitePi fun _ : ℤ ↦ InfiniteVolume.stdComplexGaussian
  let H : (ℤ → ℂ) → C(ℝ, ℂ) :=
    fun g ↦ limUnder atTop fun m : ℕ ↦ InfiniteVolume.gffPartialSum L g (2 ^ m)
  have hHlim :
      ∀ᵐ g ∂μ, Tendsto (fun m : ℕ ↦ InfiniteVolume.gffPartialSum L g (2 ^ m)) atTop
        (𝓝 (H g)) := by
    simpa [H, μ] using ae_tendsto_gffLimit L hL
  have hHmeas : AEMeasurable H μ :=
    aemeasurable_of_tendsto_metrizable_ae' (μ := μ)
      (fun m ↦ (measurable_gffPartialSum L (2 ^ m)).aemeasurable) hHlim
  constructor
  · refine ⟨H, ?_, ?_, ?_⟩
    · simpa [μ] using hHmeas
    · simpa [μ] using hHlim
    · change μ.map H = InfiniteVolume.gff L
      rfl
  · intro Ω mΩ P hP g hg hLaw hIndep F hF
    let G : Ω → ℤ → ℂ := fun ω k ↦ g k ω
    have hGmeas : Measurable G := measurable_pi_iff.2 fun k ↦ hg k
    have hGlaw : P.map G = μ := by
      have h := iIndepFun.map_fun_eq_infinitePi_map (X := g) hg hIndep
      simpa [G, μ, hLaw] using h
    have hHmap : AEMeasurable H (P.map G) := by
      rwa [hGlaw]
    have hEq : (fun ω ↦ F ω) =ᵐ[P] fun ω ↦ H (G ω) := by
      filter_upwards [hF] with ω hω
      simpa [H, G] using hω.limUnder_eq.symm
    calc
      P.map F = P.map (fun ω ↦ H (G ω)) := Measure.map_congr hEq
      _ = (P.map G).map H :=
        (hHmap.map_map_of_aemeasurable hGmeas.aemeasurable).symm
      _ = μ.map H := by rw [hGlaw]
      _ = InfiniteVolume.gff L := by rfl

end InfiniteVolume.GFF

end
