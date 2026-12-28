module

public import MultiParent.MetricDefs

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {C : Finset I}

/-- Sampled tips at the calibrated attachment points, in addition to the private anchors. -/
@[ext]
structure WitnessData (I : Type*) (C : Finset I) where
  basic : AttachmentData I
  rootWitness : {i // i ∈ C} → ℝ
  hybridWitness : {i // i ∈ C} → ℝ
  anchorWitness : I → {i // i ∈ C} → ℝ
  witnessPair : {i // i ∈ C} → {i // i ∈ C} → ℝ

def witnessData (p : I → ℝ) (M : AttachmentParameters I)
    (d : {i // i ∈ C} → ℝ) : WitnessData I C :=
  ⟨attachmentData p M,
    (fun i => M.depth i + d i),
    (fun i => M.child + d i + ∑ j, p j * M.cross i j),
    (fun j i => M.pendant j + M.cross j i + d i),
    (fun i j => if i = j then 0 else d i + M.cross i j + d j)⟩

/-- Distances among the bases of the terminal arms, and from the root to each base. -/
@[ext]
structure Core (I : Type*) where
  height : I → ℝ
  cross : I → I → ℝ

def ground (K : Core I) : AttachmentParameters I :=
  ⟨K.height, K.cross, (fun _ => 0), 0⟩

def graft (K : Core I) (a b : I → ℝ) (c : ℝ) : AttachmentParameters I :=
  ⟨(fun i => K.height i + a i),
    (fun i j => if i = j then 0 else a i + K.cross i j + a j), b, c⟩

/-- Each arm base lies on a shortest root path to some other arm base. -/
def Forked (K : Core I) : Prop :=
  ∀ i, ∃ j, i ≠ j ∧ K.height j = K.height i + K.cross i j

def armLength (D : AttachmentData I) (u q : I → ℝ) (i : I) : ℝ :=
  u i - recoverPendant q D i

/-- The affine equalities for normalized real weights with the calibrated pendants. -/
structure Calibration (D : AttachmentData I) (C : Finset I) (b q : I → ℝ) : Prop where
  sum : ∑ i, q i = 1
  marked : ∀ i ∈ C, weightedPendant D q i = q i * b i

/-- Strict inequalities select positive arm, pendant, child and probability coordinates. -/
structure Interior (D : AttachmentData I) (C : Finset I) (b u q : I → ℝ) : Prop where
  calibration : Calibration D C b q
  pos : ∀ i, 0 < q i
  child : 0 < affineChild D q
  pendant : ∀ i, 0 < weightedPendant D q i
  arm : ∀ i, weightedPendant D q i < q i * u i

structure PositiveGraft (C : Finset I) (b q a z : I → ℝ) (c : ℝ) : Prop where
  law : Law q
  arm : ∀ i, 0 < a i
  pendant : ∀ i, 0 < z i
  child : 0 < c
  marked : ∀ i ∈ C, z i = b i

end

end MultiParent
