module

public import LevelOneTriples.KWDisplay

@[expose] public noncomputable section

namespace LevelOneTriples.KW.Frame
open Finset Witness N

variable (F : Frame)

variable {F} (hs : F.Sound)
include hs

lemma tip_pair {x y : Taxon} {b d : Bool} {i j : ℕ} (hi : i ≤ F.last b) (hj : j ≤ F.last d)
    (ex : F.name b i = x) (ey : F.name d j = y) (ne : x ≠ y) :
    Displays F.graph ⟨x,y,.sentinel⟩ := by
  have xy : tip b i ≠ tip d j := by
    intro eq
    obtain ⟨rfl,rfl⟩ := N.tip.inj eq
    exact ne (ex.symm.trans ey)
  have xs := congrArg Vertex.leaf ex
  have ys := congrArg Vertex.leaf ey
  by_cases bd : b = d
  · subst d
    have ij : i ≠ j := fun h => xy (by rw [h])
    exact with_sentinel hs (X := tip b i) (Y := tip b j) hi hj xs ys xy
      (u := stem b (min i j)) (by simp [valid]; omega) (by simp) (by simp) (by simp)
      (tips hs hi hj ij)
  exact with_sentinel hs (X := tip b i) (Y := tip d j) hi hj xs ys xy
    (u := bridge) trivial (by simp) (by simp) (by simp)
    (across hs hi hj (b := b) (d := d) (i := 0) (j := 0) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ bd)

lemma side_pair {x : Taxon} {b : Bool} {i j : ℕ} (hi : i < F.k) (hp : 0 < i)
    (hj : j ≤ F.last b) (ex : F.name b j = x) :
    Displays F.graph ⟨kMark false i,x,.sentinel⟩ := by
  have hx : F.valid (mark false i) := ⟨hp,hi⟩
  have sx : onSide false i (mark false i) := ⟨rfl,rfl⟩
  have sy : onSide b 0 (tip b j) := ⟨rfl,rfl⟩
  cases b
  · exact with_sentinel hs hx (Y := tip false j) hj rfl (congrArg Vertex.leaf ex) (by simp)
      (u := lane false (max i 0)) (by simp [valid]; omega) (by simp) (by simp) (by simp)
      (branch hs hx hj sx sy hi (by omega) hp.ne')
  exact with_sentinel hs hx (Y := tip true j) hj rfl (congrArg Vertex.leaf ex) (by simp)
    (u := bridge) trivial (by simp) (by simp) (by simp)
    (across hs hx hj sx sy (by decide))

lemma drop_pair {x : Taxon} {b : Bool} {i j : ℕ} (hi : i < F.k)
    (hj : j ≤ F.last b) (ex : F.name b j = x) :
    Displays F.graph ⟨kDrop i,x,.sentinel⟩ := by
  have hx : F.valid (bot i) := hi
  have sy : onSide b 0 (tip b j) := ⟨rfl,rfl⟩
  by_cases hp : i = 0
  · subst i
    have l := meeting hs (X := tip b j) hj sy hi
    exact with_sentinel hs hx (Y := tip b j) hj rfl (congrArg Vertex.leaf ex) (by simp)
      (u := fork b 0) hi (by simp) (by simp) (by simp)
      ⟨l.1,l.2.2.1,l.2.1,fun t ht h g => l.2.2.2 t ht g h⟩
  exact with_sentinel hs hx (Y := tip b j) hj rfl (congrArg Vertex.leaf ex) (by simp)
    (u := lane b (max i 0)) (by simp [valid]; omega) (by simp) (by simp) (by simp)
    (crossing hs hj sy hi (by omega) hp)

lemma apart {x : Taxon} {b : Bool} {i j : ℕ} (hi : i < F.k) (hp : 0 < i)
    (hj : j ≤ F.last b) (ex : F.name b j = x) :
    ¬ Displays F.graph ⟨kDrop i,x,kMark false i⟩ := by
  intro h
  have eq := (witness hs (X := bot i) (Y := tip b j) (Z := mark false i)
    hi hj ⟨hp,hi⟩ rfl (congrArg Vertex.leaf ex) rfl h).2
  have he := (eq (fork false i) hi ⟨rfl,rfl⟩).mp rfl
  exact hp.ne' he.2

end LevelOneTriples.KW.Frame
