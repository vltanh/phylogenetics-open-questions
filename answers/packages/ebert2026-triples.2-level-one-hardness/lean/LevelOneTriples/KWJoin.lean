module

public import LevelOneTriples.KWTriples

@[expose] public noncomputable section

namespace LevelOneTriples.KW.Frame
open Finset Witness N

variable (F : Frame)

def onSide (b : Bool) (i : ℕ) : N → Prop
  | tip d _ => b = d ∧ i = 0
  | mark d j => b = d ∧ i = j
  | _ => False

lemma on_cases {b i X} (h : onSide b i X) : X = mark b i ∨ i = 0 ∧ ∃ r, X = tip b r := by
  cases X <;> simp [onSide] at h ⊢ <;> grind

lemma on_mark {O : Finset Taxon} {c : Taxon → Bool} (h : Auxiliary O c)
    (a : Arranged F.toOrderData O c) (b : Bool) (i : ℕ) (hi : i < F.k) :
    ∃ X, F.valid X ∧ onSide b i X ∧ F.code X = .leaf (kMark b i) := by
  by_cases e : i = 0
  · subst i
    obtain ⟨⟨j,hj,ex⟩,⟨l,hl,ey⟩⟩ := anchor_indices h a
    cases b
    · exact ⟨tip false j,hj,⟨rfl,rfl⟩,congrArg Vertex.leaf ex⟩
    · exact ⟨tip true l,hl,⟨rfl,rfl⟩,congrArg Vertex.leaf ey⟩
  exact ⟨mark b i,⟨by omega,hi⟩,⟨rfl,rfl⟩,rfl⟩

variable {F} (hs : F.Sound)
include hs

lemma branch {b i j X Y} (hx : F.valid X) (hy : F.valid Y) (sx : onSide b i X)
    (sy : onSide b j Y) (hi : i < F.k) (hj : j < F.k) (ne : i ≠ j) :
    Lca F.graph (F.code X) (F.code Y) (F.code (lane b (max i j))) := by
  refine lca hs hx hy (by simp [valid]; omega) ?_ ?_ ?_
  · rcases on_cases sx with rfl|⟨rfl,r,rfl⟩ <;> simp [above,fromLane]
  · rcases on_cases sy with rfl|⟨rfl,r,rfl⟩ <;> simp [above,fromLane]
  intro z _
  rcases on_cases sx with rfl|⟨rfl,r,rfl⟩ <;>
    rcases on_cases sy with rfl|⟨rfl,t,rfl⟩ <;>
    cases z <;> simp [above,fromLane,fromFork,below] <;> grind

lemma across {b d i j X Y} (hx : F.valid X) (hy : F.valid Y) (sx : onSide b i X)
    (sy : onSide d j Y) (ne : b ≠ d) :
    Lca F.graph (F.code X) (F.code Y) (F.code bridge) := by
  refine lca hs hx hy trivial ?_ ?_ ?_
  · rcases on_cases sx with rfl|⟨rfl,r,rfl⟩ <;> simp [above]
  · rcases on_cases sy with rfl|⟨rfl,r,rfl⟩ <;> simp [above]
  intro z _
  rcases on_cases sx with rfl|⟨rfl,r,rfl⟩ <;>
    rcases on_cases sy with rfl|⟨rfl,t,rfl⟩ <;>
    cases z <;> simp [above,fromLane,fromFork,below] <;> grind

lemma meeting {b i X} (hx : F.valid X) (sx : onSide b i X) (hi : i < F.k) :
    Lca F.graph (F.code X) (F.code (bot i)) (F.code (fork b i)) := by
  refine lca hs hx hi hi ?_ rfl ?_
  · rcases on_cases sx with rfl|⟨rfl,r,rfl⟩ <;> simp [above,fromFork]
  intro z _
  rcases on_cases sx with rfl|⟨rfl,r,rfl⟩ <;>
    cases z <;> simp [above,fromLane,fromFork,below] <;> grind

lemma crossing {b i j Y} (hy : F.valid Y) (sy : onSide b j Y)
    (hi : i < F.k) (hj : j < F.k) (ne : i ≠ j) :
    Lca F.graph (F.code (bot i)) (F.code Y) (F.code (lane b (max i j))) := by
  refine lca hs hi hy (by simp [valid]; omega) (le_max_left _ _) ?_ ?_
  · rcases on_cases sy with rfl|⟨rfl,r,rfl⟩ <;> simp [above,fromLane]
  intro z _
  rcases on_cases sy with rfl|⟨rfl,t,rfl⟩ <;>
    cases z <;> simp [above,fromLane,fromFork,below] <;> grind

lemma tips {b : Bool} {i j : ℕ} (hi : i ≤ F.last b) (hj : j ≤ F.last b) (ne : i ≠ j) :
    Lca F.graph (F.code (tip b i)) (F.code (tip b j)) (F.code (stem b (min i j))) := by
  refine lca hs hi hj (by simp [valid]; omega)
    ⟨rfl,min_le_left _ _⟩ ⟨rfl,min_le_right _ _⟩ ?_
  intro z _
  cases z <;> simp [above,fromLane,fromFork,below] <;> grind

end LevelOneTriples.KW.Frame
