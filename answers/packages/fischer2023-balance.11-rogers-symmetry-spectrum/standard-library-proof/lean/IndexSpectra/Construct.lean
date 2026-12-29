module

public import IndexSpectra.Bounds
public import IndexSpectra.AlgorithmDefs

@[expose] public section

namespace IndexSpectra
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

theorem double_fits {t : Tree} {n k : Nat} (h : Fits t n k) :
    Fits (inflate t) (2*n) k := by
  simp only [Fits, leaves_inflate, rogers_inflate, symmetry_inflate, h.1, h.2.1, h.2.2, and_self]

theorem join_fits {a b : Tree} {n m k j : Nat}
    (ha : Fits a n k) (hb : Fits b m j) (ne : n ≠ m) :
    Fits (.fork a b) (n+m) (k+j+1) := by
  have nl : leaves a ≠ leaves b := by simpa [ha.1,hb.1] using ne
  have ns : ¬ShapeEq a b := fun h => nl (shape_leaves h)
  exact ⟨by simp [leaves,ha.1,hb.1],by simp [rogers,ha.2.1,hb.2.1,nl],
    by simp [symmetry,ha.2.2,hb.2.2,ns]⟩

theorem attach_fits {t : Tree} {n k : Nat} (h : Fits t n k) (hn : 2 ≤ n) :
    Fits (.fork .leaf t) (n+1) (k+1) := by
  have hl : Fits .leaf 1 0 := ⟨rfl,rfl,rfl⟩
  simpa [Nat.add_comm] using join_fits hl h (by omega : 1 ≠ n)

end IndexSpectra
