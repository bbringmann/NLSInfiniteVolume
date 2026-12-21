# RegularityStructures: copied and adapted code (Apache-2.0)

Source: https://github.com/scottnarmstrong/RegularityStructures (Scott Armstrong), commit
`280380b2cd1323a557c76c2b7483bd234ff4b651` (2026-10-27). License: Apache License 2.0, copied unchanged as
[LICENSE](LICENSE) in this folder. RegularityStructures is not a Lake dependency of this project; the adapted
code is part of this library.

Each Lean file that contains copied or adapted RegularityStructures code keeps the upstream copyright notice
("Copyright (c) 2026 Scott Armstrong. All rights reserved. Released under Apache 2.0 license as described in the file
LICENSE. Authors: Scott Armstrong") together with this project's notice and a statement that the file was modified
(Apache-2.0 §4(b)): which upstream files and declarations it adapts and how (renamed, generalized from the unit
3-torus to the whole line and 2πL-periodic restrictions, real to complex values, adapted to Lean/Mathlib v4.36.0-rc2).

The upstream revision:

```bash
git clone https://github.com/scottnarmstrong/RegularityStructures && git -C RegularityStructures checkout 280380b
```

## Adapted files

| Project file | Upstream files and declarations | Changes |
|---|---|---|
| `InfiniteVolume/Probability/ConditionalMarkov.lean` | `GlobalPhi43/Markov/Independence.lean` (`ae_representative_adjoin_null`, `indep_adjoin_null`), `IndependentIntegral.lean` (`integral_independent_pair`), `IndependentParameter.lean` (`condExp_of_indep_param`), `WindowIndependentParameter.lean` (`condExp_of_indep_param_window`), `ConditionalMarkov.lean` (`conditional_markov_from_restart`) | renamed into namespace `InfiniteVolume`, generic σ-algebras (null sets via `nullSigma`), restated for this project's statements, adapted to Lean/Mathlib v4.36.0-rc2 |
| `InfiniteVolume/Probability/GaussianFamily.lean` | `RegularityStructures/Probability/GaussianMoments.lean` (`HasGaussianLaw.integral_pow_eq`), `GaussianVector.lean` (centred Gaussian vectors) | renamed into namespace `InfiniteVolume`, restated for this project's statements (complex families via real and imaginary parts), adapted to Lean/Mathlib v4.36.0-rc2 |
| `InfiniteVolume/Probability/Isonormal.lean` | `RegularityStructures/Probability/GaussianSequence.lean`, `Isonormal.lean`, `WhiteNoiseExists.lean` (the generic part, `isonormalL2` … `isCentredGaussianVector_isonormal`; not the `SpaceTime` basis and wrapper) | renamed into namespace `InfiniteVolume`, private helpers, stated for every separable real Hilbert space with a countable infinite index type, adapted to Lean/Mathlib v4.36.0-rc2 |
| `InfiniteVolume/Stochastic/Noise.lean` | `Phi43/Stochastic/WhiteNoiseLinearity.lean`, `WhiteNoiseL2.lean`, `WhiteNoiseCovariance.lean`, `GlobalPhi43/Markov/WhiteNoiseIndependence.lean` (`ae_eq_of_integral_sq_eq_zero`, `integral_linear_sq_eq_covariance_sum`, `whiteNoise_add_ae_fun`, `whiteNoise_pairing_sub_ae`, `whiteNoise_pairing_mul_integral`, `whiteNoise_isGaussianProcess`, `whiteNoise_indep_processes`) | renamed into namespace `InfiniteVolume.Stochastic`, restated for the isonormal pair on `H ⊕ H` (complex noise `cnoise`, periodic noises), private helpers, adapted to Lean/Mathlib v4.36.0-rc2 |
| `InfiniteVolume/Stochastic/NoiseWindow.lean` | `GlobalPhi43/Markov/NoiseWindows.lean`, `WhiteNoiseIndependence.lean` (`noiseWindowSigma_le`, `noiseWindowSigma_mono`, `indep_noiseWindowSigma`) | window σ-algebras for the half-plane noise with the null sets (`indep_nullSigma_sup`), time shift by translation invariance, adapted to Lean/Mathlib v4.36.0-rc2 |
| `InfiniteVolume/Stochastic/RandomPDE.lean` | `RegularityStructures/PDE/Gronwall.lean` (`le_mul_exp_of_le_add_integral`) | private `gronwall_integral`, adapted to Lean/Mathlib v4.36.0-rc2 |
| `InfiniteVolume/Stochastic/Markov.lean` | `GlobalPhi43/Markov/Samples.lean` (`sampleKernel` measurability, `sampleKernel_isMarkovKernel`), `Feller.lean` (`continuous_sample_expectation`) | specialized to the solution map of the stochastic heat equation (`sheKernel`), private helpers, adapted to Lean/Mathlib v4.36.0-rc2 |
