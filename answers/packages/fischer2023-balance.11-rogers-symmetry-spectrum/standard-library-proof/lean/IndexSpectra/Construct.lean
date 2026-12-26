module

public import IndexSpectra.Bounds

@[expose] public section

namespace IndexSpectra
/-- Replace every leaf by a cherry. -/
def inflate : Tree → Tree
  | .leaf => .fork .leaf .leaf
  | .fork a b => .fork (inflate a) (inflate b)

@[simp] theorem shape_leaf_inflate (t : Tree) : ¬ ShapeEq .leaf (inflate t) := by
  cases t <;> simp [inflate,ShapeEq]

@[simp] theorem shape_inflate_leaf (t : Tree) : ¬ ShapeEq (inflate t) .leaf := by
  cases t <;> simp [inflate,ShapeEq]

theorem shape_inflate (a b : Tree) : ShapeEq (inflate a) (inflate b) ↔ ShapeEq a b := by
  induction a generalizing b with
  | leaf => cases b <;> simp [inflate,ShapeEq]
  | fork a c ha hc =>
    cases b with
    | leaf => simp [inflate,ShapeEq]
    | fork b d => simp only [inflate,ShapeEq,ha,hc]

theorem leaves_inflate (t : Tree) : leaves (inflate t)=2*leaves t := by
  induction t <;> simp_all [inflate,leaves]; omega

theorem rogers_inflate (t : Tree) : rogers (inflate t)=rogers t := by
  induction t with
  | leaf => simp [inflate,rogers,leaves]
  | fork a b ha hb =>
    simp only [inflate,rogers,ha,hb,leaves_inflate]
    have eq : (2*leaves a=2*leaves b) ↔ leaves a=leaves b := by omega
    simp only [eq]

theorem symmetry_inflate (t : Tree) : symmetry (inflate t)=symmetry t := by
  classical
  induction t with
  | leaf => simp [inflate,symmetry,ShapeEq]
  | fork a b ha hb => simp only [inflate,symmetry,ha,hb,shape_inflate]

theorem realizes_leaf : Realizes 1 0 := ⟨.leaf,rfl,rfl,rfl⟩

theorem realizes_cherry : Realizes 2 0 := by
  refine ⟨.fork .leaf .leaf,rfl,?_,?_⟩ <;> simp [rogers,symmetry,leaves,ShapeEq]

theorem realizes_double {n k : Nat} (h : Realizes n k) : Realizes (2*n) k := by
  obtain ⟨t,nt,jt,st⟩ := h
  exact ⟨inflate t,by rw [leaves_inflate,nt],by rw [rogers_inflate,jt],
    by rw [symmetry_inflate,st]⟩

theorem realizes_join {n m k j : Nat} (hn : Realizes n k) (hm : Realizes m j)
    (ne : n≠m) : Realizes (n+m) (k+j+1) := by
  classical
  obtain ⟨a,na,ja,sa⟩ := hn
  obtain ⟨b,nb,jb,sb⟩ := hm
  have nl : leaves a≠leaves b := by simpa [na,nb] using ne
  have ns : ¬ShapeEq a b := fun h => nl (shape_leaves h)
  exact ⟨.fork a b,by simp [leaves,na,nb],by simp [rogers,ja,jb,nl],
    by simp [symmetry,sa,sb,ns]⟩

theorem realizes_extend {n k : Nat} (hn : 2≤n) (h : Realizes n k) :
    Realizes (n+1) (k+1) := by
  simpa [Nat.add_comm] using realizes_join realizes_leaf h (by omega : 1≠n)

end IndexSpectra
