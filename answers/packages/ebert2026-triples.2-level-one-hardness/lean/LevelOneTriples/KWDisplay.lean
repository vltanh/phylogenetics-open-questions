module

public import LevelOneTriples.KWJoin

@[expose] public noncomputable section

namespace LevelOneTriples.KW.Frame
open Finset Witness N

variable (F : Frame)

variable {F} (hs : F.Sound)
include hs

lemma present {x y z : Taxon} {X Y Z u v : N}
    (hx : F.valid X) (hy : F.valid Y) (hz : F.valid Z)
    (ex : F.code X = .leaf x) (ey : F.code Y = .leaf y) (ez : F.code Z = .leaf z)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z)
    (hu : F.valid u) (hv : F.valid v)
    (huv : u ≠ v) (hvu : above v u)
    (lp : Lca F.graph (F.code X) (F.code Y) (F.code u))
    (lq : Lca F.graph (F.code X) (F.code Z) (F.code v))
    (lr : Lca F.graph (F.code Y) (F.code Z) (F.code v)) :
    Displays F.graph ⟨x,y,z⟩ := by
  rw [ex,ey] at lp
  rw [ex,ez] at lq
  rw [ey,ez] at lr
  exact ⟨fun e => xy (F.inj hs hx hy (ex.trans ((congrArg Vertex.leaf e).trans ey.symm))),
    fun e => xz (F.inj hs hx hz (ex.trans ((congrArg Vertex.leaf e).trans ez.symm))),
    fun e => yz (F.inj hs hy hz (ey.trans ((congrArg Vertex.leaf e).trans ez.symm))),
    F.code u,F.code v,lp,lq,lr,fun e => huv (F.inj hs hu hv e),(reach_iff hs hv hu).mpr hvu⟩

lemma with_sentinel {x y : Taxon} {X Y u : N} (hx : F.valid X) (hy : F.valid Y)
    (ex : F.code X = .leaf x) (ey : F.code Y = .leaf y) (xy : X ≠ Y)
    (hu : F.valid u) (hne : u ≠ root) (hxs : X ≠ sent) (hys : Y ≠ sent)
    (lp : Lca F.graph (F.code X) (F.code Y) (F.code u)) :
    Displays F.graph ⟨x,y,.sentinel⟩ := by
  refine present hs hx hy (Z := sent) trivial ex ey rfl xy hxs hys hu (v := root) trivial
    hne trivial lp ?_ ?_
  · refine lca hs hx trivial trivial trivial trivial ?_
    intro z _
    cases z <;> simp [above,fromLane,fromFork,below]
    grind
  · refine lca hs hy trivial trivial trivial trivial ?_
    intro z _
    cases z <;> simp [above,fromLane,fromFork,below]
    grind

omit hs in
lemma distinct {b d i j X Y} (sx : onSide b i X) (sy : onSide d j Y)
    (hd : b ≠ d ∨ i ≠ j) : X ≠ Y := by
  rintro rfl
  cases X <;> simp [onSide] at sx sy <;> grind

lemma lanes {O : Finset Taxon} {c : Taxon → Bool} (h : Auxiliary O c)
    (a : Arranged F.toOrderData O c) (b : Bool) (i : ℕ) (hi : i < F.k)
    (j : ℕ) (hj : j < F.k) (ne : i ≠ j) (l : ℕ) (hl : l < F.k) :
    Displays F.graph ⟨kMark b i,kMark b j,kMark (!b) l⟩ := by
  obtain ⟨X,hx,sx,ex⟩ := F.on_mark h a b i hi
  obtain ⟨Y,hy,sy,ey⟩ := F.on_mark h a b j hj
  obtain ⟨Z,hz,sz,ez⟩ := F.on_mark h a (!b) l hl
  have hb : b ≠ !b := by cases b <;> decide
  exact present hs hx hy hz ex ey ez (distinct sx sy (.inr ne)) (distinct sx sz (.inl hb))
    (distinct sy sz (.inl hb)) (u := lane b (max i j)) (by simp [valid];omega)
    (v := bridge) trivial (by simp) (by simp [above])
    (branch hs hx hy sx sy hi hj ne) (across hs hx hz sx sz hb) (across hs hy hz sy sz hb)

lemma links {O : Finset Taxon} {c : Taxon → Bool} (h : Auxiliary O c)
    (a : Arranged F.toOrderData O c) (b : Bool) (i : ℕ) (hi : i < F.k)
    (j : ℕ) (hj : j < F.k) (ne : i ≠ j) :
    Displays F.graph ⟨kMark b i,kDrop i,kMark b j⟩ := by
  obtain ⟨X,hx,sx,ex⟩ := F.on_mark h a b i hi
  obtain ⟨Y,hy,sy,ey⟩ := F.on_mark h a b j hj
  refine present hs hx (Y := bot i) hi hy ex rfl ey ?_ (distinct sx sy (.inr ne))
    ?_ (u := fork b i) hi (v := lane b (max i j)) (by simp [valid];omega) (by simp)
    (by simp [above,fromLane]) (meeting hs hx sx hi)
    (branch hs hx hy sx sy hi hj ne) (crossing hs hy sy hi hj ne)
  · rintro rfl
    contradiction
  · rintro rfl
    contradiction

end LevelOneTriples.KW.Frame
