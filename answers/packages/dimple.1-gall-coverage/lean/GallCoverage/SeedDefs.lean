module

public import GallCoverage.TableDefs

set_option autoImplicit false

@[expose] public section

namespace GallCoverageDraft

open Finset

/-- Topology of the cleaned one-arm seed. The final ordinary letter p
is the original non-root parent attachment of the hybrid h. -/
def seedClusters {X : Type*} [DecidableEq X]
    (initial : List X) (p h : X) (Y : Finset X) : Finset (Finset X) :=
  if h ∈ Y ∧ p ∉ Y then suffixClusters (h :: chosen Y initial)
  else suffixClusters (chosen Y (initial ++ [p,h]))

end GallCoverageDraft
