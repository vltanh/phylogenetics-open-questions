module
public import QuartetApprox.MinCutWordAugmentFlow
public import QuartetApprox.MinCutWordAugmentMatrixData
@[expose] public section
namespace QuartetApprox.MinCut.Word.AugmentEdge
open WordProgram
set_option maxRecDepth 4000

def entry {n : Nat} (W : Nat) (f : Flow.Assignment (Fin n)) (x y : Fin n) :=
  List.replicate (Flow.encodedFlow W f x y) true

def forwardEntry {n : Nat} (W : Nat) (f : Flow.Assignment (Fin n)) (x y : Fin n) :=
  AugmentMatrix.replace (entry W f) x y (List.replicate (Flow.encodedFlow W f x y+1) true)

theorem forward_reverse_value {n : Nat} (W : Nat) (f : Flow.Assignment (Fin n))
    (x y : Fin n) (hne : x≠y) : forwardEntry W f x y y x=entry W f y x := by
  simp [forwardEntry,AugmentMatrix.replace,Function.update_of_ne (Ne.symm hne)]

theorem matrixArray_bound {n : Nat} (words : Fin n → Fin n → List Bool) (W S : Nat)
    (size : ∀ x y,(words x y).length≤2*W) (storage : storageBound n W≤S) :
    (matrixArray words).length≤S := by
  have h := matrixArray_length words (2*W) size
  rw [show 2*(2*W)+1=4*W+1 by omega] at h
  apply h.trans
  apply le_trans _ storage
  dsimp [storageBound]
  omega

theorem replace_bound {n : Nat} (words : Fin n → Fin n → List Bool) (B : Nat)
    (size : ∀ x y,(words x y).length≤B) (x y : Fin n) (new : List Bool) (bound : new.length≤B) :
    ∀ u v,(AugmentMatrix.replace words x y new u v).length≤B := by
  intro u v
  by_cases hu : u=x
  · subst u
    by_cases hv : v=y
    · subst v; simpa only [AugmentMatrix.replace,Function.update_self] using bound
    · simpa only [AugmentMatrix.replace,Function.update_self,Function.update_of_ne hv] using size x v
  · simpa only [AugmentMatrix.replace,Function.update_of_ne hu] using size u v

theorem forward_size {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n)) (W S : Nat)
    (capBound : ∀ u v,c u v≤W) (skew : ∀ u v,f u v= -f v u) (bound : ∀ u v,f u v≤(c u v : Int))
    (x y : Fin n) (hne : x≠y) (positive : 0<Flow.residual c f x y) (storage : storageBound n W≤S) :
    Flow.encodedFlow W f x y+1≤S ∧ (matrixArray (forwardEntry W f x y)).length≤S := by
  have old : ∀ u v,(entry W f u v).length≤2*W := by
    intro u v
    simpa only [entry,List.length_replicate] using (Flow.flow_encoding c f W capBound skew bound u v).2.1
  have next := (Flow.flow_encoding c (Flow.edgeUpdate f x y) W capBound (Flow.edgeUpdate_skew f x y skew)
    (Flow.edgeUpdate_bound c f x y hne bound positive) x y).2.1
  rw [Flow.encoded_edge_forward c f W capBound skew bound x y hne positive] at next
  refine ⟨next.trans ((storageBound_basics n W).2.1.trans storage),?_⟩
  exact matrixArray_bound _ W S (replace_bound _ (2*W) old x y _ (by simpa using next)) storage

theorem reverse_size {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n)) (W S : Nat)
    (capBound : ∀ u v,c u v≤W) (skew : ∀ u v,f u v= -f v u) (bound : ∀ u v,f u v≤(c u v : Int))
    (x y : Fin n) (hne : x≠y) (positive : 0<Flow.residual c f x y) (storage : storageBound n W≤S) :
    Flow.encodedFlow W f y x-1≤S ∧
      AugmentMatrix.replace (forwardEntry W f x y) y x (List.replicate (Flow.encodedFlow W f y x-1) true)=
        entry W (Flow.edgeUpdate f x y) := by
  have hforward := Flow.encoded_edge_forward c f W capBound skew bound x y hne positive
  have hreverse := (Flow.encoded_edge_reverse c f W capBound skew bound x y hne positive).2
  have old := (Flow.flow_encoding c f W capBound skew bound y x).2.1
  refine ⟨(Nat.sub_le _ _).trans (old.trans ((storageBound_basics n W).2.1.trans storage)),?_⟩
  have values (u v : Fin n) : Flow.encodedFlow W (Flow.edgeUpdate f x y) u v=
      if u=x ∧ v=y then Flow.encodedFlow W f x y+1
      else if u=y ∧ v=x then Flow.encodedFlow W f y x-1 else Flow.encodedFlow W f u v := by
    split_ifs with h1 h2
    · obtain ⟨rfl,rfl⟩ := h1
      exact hforward
    · obtain ⟨rfl,rfl⟩ := h2
      exact hreverse
    · simp only [Flow.encodedFlow,Flow.edgeUpdate_away f x y u v h1 h2]
  funext u v
  rw [entry,values]
  clear values hforward hreverse old capBound skew bound positive storage
  by_cases hux : u=x <;> by_cases huy : u=y <;> by_cases hvx : v=x <;> by_cases hvy : v=y <;>
    simp_all [AugmentMatrix.replace,forwardEntry,entry,Function.update]

end QuartetApprox.MinCut.Word.AugmentEdge
