module

public import GallConsensus.Defs
public import GallConsensus.ForestDefs

@[expose] public noncomputable section

namespace GallConsensus
open Finset

structure Slice (m : ℕ) where
  block : Fin m → ℕ
  faces : ℕ → Bool
  anchor : ℕ → ℕ
  port : Fin m → ℕ
  width : ℕ
  bound : ∀ i, port i ≤ width
  boundAnchor : ∀ i, anchor i ≤ width

def sliceCode {m : ℕ} (s : Slice m) (a b : Fin m) : Fin 3 :=
  let i := s.block a
  if i = s.block b ∧ s.faces i ∧ s.port a ≠ s.anchor i ∧
      s.port b ≠ s.anchor i ∧ s.port a ≠ s.port b
    then anchorCode (s.anchor i) (s.port a) (s.port b) else 0

def sliceLoss {m : ℕ} (s : Slice m) (r : Ranking m) :=
  ∑ p ∈ pairs m, loss (sliceCode s p.1 p.2) (pairCode r p.1 p.2)

def sliceScore {m : ℕ} (s : Slice m) (profile : List (Ranking m)) :=
  (profile.map (sliceLoss s)).sum

def sliceSum {m K : ℕ} (s : Fin K → Fin K → Slice m) (profile : List (Ranking m)) :=
  ∑ i, ∑ j, sliceScore (s i j) profile

end GallConsensus
