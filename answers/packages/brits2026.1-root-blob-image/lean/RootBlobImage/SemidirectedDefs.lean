module

public import RootBlobImage.ContinuousDefs

@[expose] public section
noncomputable section

namespace RootBlobImage

/- In the source's semidirected Fourier model the edge UV is one arbitrary
channel. In these coordinates it is represented by rootU * rootV; neither
factor individually is constrained. Every channel is represented by itself
times (1,1,1). This avoids assuming that stochastic boundary channels split. -/
structure SemiValid (b : Blob) : Prop where
  center_adm : Admissible (mul b.rootU b.rootV)
  uL_adm : Admissible b.uL
  vL_adm : Admissible b.vL
  uR_adm : Admissible b.uR
  vR_adm : Admissible b.vR
  outL_adm : Admissible b.outL
  outR_adm : Admissible b.outR
  left_pos : 0 < b.leftWeight
  left_lt : b.leftWeight < 1
  right_pos : 0 < b.rightWeight
  right_lt : b.rightWeight < 1

def SemiFamily (f : Family) (b : Blob) : Prop :=
  InFamily f (mul b.rootU b.rootV) ∧
  InFamily f b.uL ∧ InFamily f b.vL ∧
  InFamily f b.uR ∧ InFamily f b.vR ∧
  InFamily f b.outL ∧ InFamily f b.outR

def SemiRateBlob (b : Blob) : Prop :=
  RateCompatible (mul b.rootU b.rootV) ∧
  RateCompatible b.uL ∧ RateCompatible b.vL ∧
  RateCompatible b.uR ∧ RateCompatible b.vR ∧
  RateCompatible b.outL ∧ RateCompatible b.outR

end RootBlobImage
