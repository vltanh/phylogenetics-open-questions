module

public import StarMoments.CFNDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators
namespace StarMoments

variable {n : ℕ}

def monochromatic (z : Site n) (S : Subsets n) : Prop := ∃ b, ∀ i ∈ S, z i = b

def nonconstantSite (z : Site n) : Prop := ∃ i j, z i ≠ z j

def siteRow (z : Site n) (S : Subsets n) : ℝ :=
  starTable (endpoint S) z / ∑ U, starTable (endpoint U) z

def positiveRows (n : ℕ) : Finset (Profile n) :=
  (fullRows n).filter (fun r => ∀ z, ∃ S, r S = 0 ∧ monochromatic z S)

def automaticRows (n : ℕ) := fullRows n \ positiveRows n

def siteNormal (r : Profile n) (z : Site n) : ℝ :=
  ∑ A, character A z * pair r (column A)

def tightTests {T : Type} [Fintype T] (c : T → Table n) (b : T → ℝ) : Finset T :=
  Finset.univ.filter (fun j => ∀ S, pair (c j) (starTable (endpoint S)) = b j)

end StarMoments
