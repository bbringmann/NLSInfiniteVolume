module

public import InfiniteVolume.Frozen.Defs.Gff
public import InfiniteVolume.Frozen.Defs.GffPartialSum
public import InfiniteVolume.Frozen.Defs.Gibbs
public import InfiniteVolume.Frozen.Defs.GibbsPM
public import InfiniteVolume.Frozen.Defs.GibbsPotential
public import InfiniteVolume.Frozen.Defs.HolderNorm
public import InfiniteVolume.Frozen.Defs.IsDistributionalNLSSolution
public import InfiniteVolume.Frozen.Defs.IsPeriodicNLSSolution
public import InfiniteVolume.Frozen.Defs.SpaceTimeHolderNorm
public import InfiniteVolume.Frozen.Defs.StdComplexGaussian
public import InfiniteVolume.Frozen.GFF.Characterization
public import InfiniteVolume.Frozen.GFF.SeriesConverges
public import InfiniteVolume.Frozen.Gibbs.Characterization
public import InfiniteVolume.Frozen.Main.Coupling
public import InfiniteVolume.Frozen.Main.Dynamics
public import InfiniteVolume.Frozen.Main.Measures
public import InfiniteVolume.Frozen.Main.PeriodicFlow
public import InfiniteVolume.Frozen.Prelim.Kolmogorov
public import InfiniteVolume.Frozen.Prelim.MaximumTail
public import InfiniteVolume.GFF.Basic

/-!
# InfiniteVolume

Root of the Lean formalization of Bringmann–Staffilani, *Invariant Gibbs measures for the
one-dimensional quintic nonlinear Schrödinger equation in infinite volume*.

This root imports the frozen statements in `InfiniteVolume/Frozen/`, all of them proved, among them
Theorem 1.1 (`InfiniteVolume.invariant_gibbs_dynamics`), Theorem 1.3
(`InfiniteVolume.gibbs_tail_estimate`) and Proposition 3.11
(`InfiniteVolume.exists_gibbs_coupling`); all modules are also compiled through the
`InfiniteVolume.*` glob in `lakefile.toml`.
-/
