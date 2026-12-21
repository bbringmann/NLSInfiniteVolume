module

public import InfiniteVolume.Frozen.Gibbs.Characterization
public import InfiniteVolume.Frozen.Main.Coupling
public import InfiniteVolume.Frozen.Main.Dynamics
public import InfiniteVolume.Frozen.Main.Measures
public import InfiniteVolume.Frozen.Main.PeriodicFlow

/-!
# Comparator Solution

Re-exports the frozen anchor files, whose declarations `lake comparator` judges against
`Comparator.Challenge` (`comparator.json`).
The theorems cannot be restated here: the implementation imports the frozen theorems (for
example `InfiniteVolume.Main.Dynamics` imports `InfiniteVolume.Frozen.Main.PeriodicFlow`), and
the frozen definition `gibbsPM` imports `gibbs_characterization`.
-/
