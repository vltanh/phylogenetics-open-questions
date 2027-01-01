module

public import CasterGTR.Bridges
public import CasterGTR.ClassSpectrum
public import CasterGTR.Concrete
public import CasterGTR.Global
public import CasterGTR.KnownSpeed
public import CasterGTR.SamplerBridge
public import CasterGTR.TN93

/-! # Scoring species trees under reversible substitution

The scores in `PairEstimate`, `RepeatedTree` and `Reference` act on all
induced quartets of a species tree. The obstruction in `Classification`
and `Blocks` uses binary resolutions of a three-way radiation. `Reversal`
gives a limitation of the fitted score under correlated rates. The shared
speed laws of `Concrete` prevent recovery from single columns by any rule.
-/
