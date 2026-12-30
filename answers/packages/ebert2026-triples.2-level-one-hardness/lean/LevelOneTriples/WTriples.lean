module

public import LevelOneTriples.WAbove

@[expose] public noncomputable section

namespace LevelOneTriples.Witness.Frame
open Finset N

variable (F : Frame)

variable {F} (hs : F.Sound)
include hs

lemma witness {x y z : Taxon} {X Y Z : N} (hx : F.valid X) (hy : F.valid Y) (hz : F.valid Z)
    (ex : F.code X = .leaf x) (ey : F.code Y = .leaf y) (ez : F.code Z = .leaf z)
    (h : Displays F.graph ⟨x,y,z⟩) :
    (∃ w, F.valid w ∧ above w X ∧ above w Y ∧ ¬ above w Z) ∧
    ∀ t, F.valid t → above t Z → (above t X ↔ above t Y) := by
  obtain ⟨_,_,_,u,v,hu,hv,hw,ne,hr⟩ := h
  change Lca F.graph (.leaf x) (.leaf y) u at hu
  change Lca F.graph (.leaf x) (.leaf z) v at hv
  change Lca F.graph (.leaf y) (.leaf z) v at hw
  rw [← ex,← ey] at hu
  rw [← ex,← ez] at hv
  rw [← ey,← ez] at hw
  obtain ⟨p,hp,rfl⟩ := F.unpack hu.1
  obtain ⟨q,hq,rfl⟩ := F.unpack hv.1
  constructor
  · refine ⟨p,hp,(reach_iff hs hp hx).mp hu.2.1,(reach_iff hs hp hy).mp hu.2.2.1,?_⟩
    intro hh
    have back := hv.2.2.2 _ hu.1 hu.2.1 ((reach_iff hs hp hz).mpr hh)
    have npq : p ≠ q := fun e => ne (congrArg F.code e)
    exact ((compare hs hp hq back).resolve_left npq.symm).not_ge
      ((compare hs hq hp hr).resolve_left npq).le
  intro t ht htz
  have rz := (reach_iff hs ht hz).mpr htz
  rw [← reach_iff hs ht hx,← reach_iff hs ht hy]
  exact ⟨fun he => (hv.2.2.2 _ (F.code_mem ht) he rz).trans hw.2.1,
    fun he => (hw.2.2.2 _ (F.code_mem ht) he rz).trans hv.2.1⟩

omit hs in
lemma locate {O : Finset Taxon} {c : Taxon → Bool} (h : Arranged F.toOrderData O c)
    {x : Taxon} (hx : x ∈ ({Taxon.a,Taxon.b} ∪ O)) :
    ∃ i, i ≤ F.last (c x) ∧ F.name (c x) i = x := by
  obtain ⟨b,i,hi,rfl⟩ := (h.exactSet x).mp hx
  rw [h.colour b i hi]
  exact ⟨i,hi,rfl⟩

omit hs in
lemma ordered {O : Finset Taxon} {c : Taxon → Bool} (a : Arranged F.toOrderData O c) :
    Ordered F.graph O c := by
  have hs : F.Sound := ⟨O,c,a⟩
  intro x hx y hy z hz h
  obtain ⟨i,hi,ex⟩ := locate a hx
  obtain ⟨j,hj,ey⟩ := locate a hy
  obtain ⟨l,hl,ez⟩ := locate a hz
  obtain ⟨w,_,wx,wy,wz⟩ := (witness hs (X := tip (c x) i) (Y := tip (c y) j)
    (Z := tip (c z) l) hi hj hl (congrArg Vertex.leaf ex) (congrArg Vertex.leaf ey)
    (congrArg Vertex.leaf ez) h).1
  have neq : tip (c x) i ≠ tip (c y) j := by
    intro he
    have he' := congrArg F.code he
    simp only [code,Vertex.leaf.injEq] at he'
    exact h.1 (ex.symm.trans (he'.trans ey))
  have pos : c x = c y ∧ (c x = c z → l < i ∧ l < j) := by
    cases w <;> simp [above,side,below] at wx wy wz neq <;> grind
  refine ⟨pos.1,fun eq => ?_⟩
  have left := a.sorted (c x) l i (pos.2 eq).1 hi
  have right := a.sorted (c y) l j (pos.2 eq).2 hj
  rw [ex,eq,ez] at left
  rw [ey,← pos.1,eq,ez] at right
  exact ⟨left,right⟩

lemma opposite {x y z : Taxon} {i j : ℕ} {Z : N}
    (hx : i ≤ F.last false) (hy : j ≤ F.last true) (hz : F.valid Z)
    (ex : F.name false i = x) (ey : F.name true j = y) (ez : F.code Z = .leaf z) :
    ¬ Displays F.graph ⟨x,y,z⟩ := by
  intro h
  obtain ⟨w,_,wx,wy,wz⟩ := (witness hs (X := tip false i) (Y := tip true j)
    hx hy hz (congrArg Vertex.leaf ex) (congrArg Vertex.leaf ey) ez h).1
  cases w <;> simp [above,side,below] at wx wy wz <;> grind

lemma bottom_right (hn : F.net = true) {x y : Taxon} {b d : Bool} {i j : ℕ}
    (hx : i ≤ F.last b) (hy : j ≤ F.last d)
    (ex : F.name b i = x) (ey : F.name d j = y) :
    ¬ Displays F.graph ⟨x,.bottom,y⟩ := by
  intro h
  obtain ⟨⟨w,_,wx,wy,wz⟩,eq⟩ := witness hs (X := tip b i) (Y := bot) (Z := tip d j)
    hx hn hy (congrArg Vertex.leaf ex) rfl (congrArg Vertex.leaf ey) h
  have he := (eq (fork d) hn (by simp [above,side])).mpr (by simp [above])
  simp only [above,side,reduceCtorEq,false_or] at he
  subst d
  cases w <;> simp [above,side,below] at wx wy wz <;> grind

lemma bottom_left (hn : F.net = true) {x y : Taxon} {b d : Bool} {i j : ℕ}
    (hx : i ≤ F.last b) (hy : j ≤ F.last d)
    (ex : F.name b i = x) (ey : F.name d j = y) :
    ¬ Displays F.graph ⟨.bottom,x,y⟩ := by
  rintro ⟨h₁,h₂,h₃,u,v,hu,hv,hw,hd⟩
  exact bottom_right hs hn hx hy ex ey
    ⟨Ne.symm h₁,h₃,h₂,u,v,⟨hu.1,hu.2.2.1,hu.2.1,fun t ht h g => hu.2.2.2 t ht g h⟩,hw,hv,hd⟩

end LevelOneTriples.Witness.Frame
