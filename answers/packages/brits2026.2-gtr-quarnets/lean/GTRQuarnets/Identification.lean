module

public import GTRQuarnets.Skeleton

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

variable {I J : Type}

namespace View

variable {v w : View Y}

theorem Matches.symm (g : v.Matches w) : w.Matches v :=
  ⟨fun x y => (g.1 x y).symm,g.2.1.symm,fun a b c z => (g.2.2 a b c z).symm⟩

theorem Matches.neighbors (g : v.Matches w) (x y : Y) :
    v.adjacent x y ↔ w.adjacent x y := by
  simp only [adjacent, oppositeOnCycle, g.1, g.2.1, g.2.2]

theorem Matches.directions (g : v.Matches w) (x y : Y) :
    v.directed x y ↔ w.directed x y := by
  simp only [directed, g.neighbors, g.2.2]

end View

namespace Skeleton

def fits (G : Skeleton Y I) (pi : X → ℝ) (phi : Mode d → X → ℝ) (S : Population X Y Ω) :
    Prop := ∀ i, (G.view i).Fits pi phi S

variable {G : Skeleton Y I} {H : Skeleton Y J} {S : Population X Y Ω}

theorem iso_of_views
    (forward : ∀ i, ∃ j, (G.view i).Matches (H.view j))
    (backward : ∀ j, ∃ i, (H.view j).Matches (G.view i)) :
    G.Isomorphic H := by
  choose f hf using forward
  choose g hg using backward
  have left : Function.LeftInverse g f := by
    intro i
    apply G.unique
    intro x y
    exact ((hg (f i)).1 x y).symm.trans ((hf i).1 x y).symm
  have right : Function.RightInverse g f := by
    intro j
    apply H.unique
    intro x y
    exact ((hf (g j)).1 x y).symm.trans ((hg j).1 x y).symm
  refine ⟨⟨f,g,left,right⟩,fun i => (hf i).1,fun i => (hf i).2.1,?_,?_,
    fun i => (hf i).neighbors,fun i => (hf i).directions⟩
  · intro i x
    change G.leaf i x ↔ H.leaf (f i) x
    simp only [leaf, (hf i).1]
  · intro i j x y
    change G.bridge i j x y ↔ H.bridge (f i) (f j) x y
    simp only [bridge, (hf i).1, (hf j).1]

theorem match_exists [Finite Y] (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (g : G.fits pi phi S) (f : H.fits pi phi S) (i : I) :
    ∃ j, (G.view i).Matches (H.view j) := by
  obtain ⟨a,b,c,ab,ac,bc⟩ := (G.view i).branching
  obtain ⟨j,centre⟩ := H.median ((G.view i).neq ab) ((G.view i).neq ac) ((G.view i).neq bc)
  exact ⟨j, View.common_median hd h (g i) (f j) ⟨ab,ac,bc⟩ centre⟩

end Skeleton

theorem level_one_identification [Finite Y] (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (G : Skeleton Y I) (H : Skeleton Y J) (S : Population X Y Ω)
    (g : G.fits pi phi S) (f : H.fits pi phi S) :
    G.Isomorphic H :=
  Skeleton.iso_of_views (Skeleton.match_exists hd h g f) (Skeleton.match_exists hd h f g)

end GTRQuarnets
