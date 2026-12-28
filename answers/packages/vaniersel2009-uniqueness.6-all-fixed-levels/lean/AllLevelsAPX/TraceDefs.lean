module

public import AllLevelsAPX.Defs

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

def segments (k : ℕ) (seg : ℕ → List ℕ) : List (ℕ × ℕ) :=
  (List.range (generator k).arcs.length).flatMap fun i => walks (seg i)

def subdivisionCount (k : ℕ) (seg : ℕ → List ℕ) :=
  ((List.range (generator k).arcs.length).map fun i => (seg i).length - 2).sum

/-- A marked subdivision with internal paths on the biconnected vertex set C. -/
structure Subdivision (k : ℕ) (N : Network) (inc : ℕ → ℕ) where
  C : Finset ℕ
  embed : ℕ → ℕ
  seg : ℕ → List ℕ
  p : ℕ → ℕ
  q : ℕ → ℕ
  ix : ℕ → ℕ
  connected : block N.toGraph C
  count : C.card = 3*k - 1 + subdivisionCount k seg
  inject : Function.Injective embed
  paths : ∀ i < (generator k).arcs.length, ∃ u v, (generator k).arcs[i]? = some (u,v) ∧
    (seg i).Nodup ∧ (seg i).head? = some (embed u) ∧ (seg i).getLast? = some (embed v)
  lengths : ∀ i < (generator k).arcs.length, 2 ≤ (seg i).length
  disjoint : (segments k seg).Nodup
  edges : ∀ e ∈ segments k seg, e ∈ N.arcs ∧ e.1 ∈ C ∧ e.2 ∈ C
  markers : Set.InjOn (fun i => (p i,q i)) (↑(range (markerSides k).length) : Set ℕ)
  attach : ∀ i < (markerSides k).length, ExitTo N C (p i) (q i) (inc i) ∧
    ∀ a, (markerSides k)[i]? = some a →
      (if a < (generator k).arcs.length then
         0 < ix i ∧ ix i+1 < (seg a).length ∧ (seg a)[ix i]? = some (p i)
       else ∃ r, (generator k).sinks[a-(generator k).arcs.length]? = some r ∧ p i = embed r)
  ordered : ∀ i < (markerSides k).length, ∀ j < (markerSides k).length,
    i < j → (markerSides k)[i]? = (markerSides k)[j]? → ix i < ix j

end AllLevelsAPX
