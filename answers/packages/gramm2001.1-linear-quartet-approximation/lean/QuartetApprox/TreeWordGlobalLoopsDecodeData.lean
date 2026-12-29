module
public import QuartetApprox.TreeWordGlobalLoopsData
public import QuartetApprox.TreeWordCandidateSoundnessCorrections
@[expose] public section
namespace QuartetApprox.TreeWordGlobal.Loops
open WordProgram TreeWordEnumerate
open TreeWordRelabel (unary)

def tupleAnchors (b : Nat) (tuple : List Nat) : Fin b → Nat := fun i => tuple.getD i.val 0
def tupleEdits (b r : Nat) (tuple : List Nat) : List (Nat×Nat) :=
  List.ofFn (fun i : Fin r => (tuple.getD (b+i.val) 0,tuple.getD (b+r+i.val) 0))

theorem getD_at (tuple : List Nat) (i : Nat) (hi : i<tuple.length) : tuple.getD i 0=tuple[i] := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]

theorem bounded_tuple_length (b r n E : Nat) (tuple : List Nat) (bounded : Bounded tuple (bounds b r n E)) :
    tuple.length=b+2*r := by simpa only [bounds,List.length_ofFn] using bounded.length_eq

theorem bounded_tuple_at (b r n E : Nat) (tuple : List Nat) (bounded : Bounded tuple (bounds b r n E))
    (i : Fin (b+2*r)) : tuple.getD i.val 0<(if i.val<b+r then n else E) := by
  have len := bounded_tuple_length b r n E tuple bounded
  have hh := bounded.get (i := i.val) (by omega) (by simp only [bounds,List.length_ofFn]; exact i.isLt)
  simpa only [List.get_eq_getElem,bounds,List.getElem_ofFn,getD_at tuple i.val (by omega)] using hh

theorem tupleAnchors_lt (b r n E : Nat) (tuple : List Nat) (bounded : Bounded tuple (bounds b r n E)) :
    ∀ i,tupleAnchors b tuple i<n := by
  intro i
  have hi := i.isLt
  have hh := bounded_tuple_at b r n E tuple bounded ⟨i.val,by omega⟩
  simpa only [tupleAnchors,Fin.val_mk,ite_eq_left (show i.val<b+r by omega)] using hh

@[simp] theorem tupleEdits_length (b r : Nat) (tuple : List Nat) : (tupleEdits b r tuple).length=r := by
  simp only [tupleEdits,List.length_ofFn]

theorem tupleEdits_bounded (b r n E : Nat) (tuple : List Nat) (bounded : Bounded tuple (bounds b r n E)) :
    ∀ edit∈tupleEdits b r tuple,edit.1<n ∧ edit.2<E := by
  intro edit he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  have hi := i.isLt
  have hx := bounded_tuple_at b r n E tuple bounded ⟨b+i.val,by omega⟩
  have hy := bounded_tuple_at b r n E tuple bounded ⟨b+r+i.val,by omega⟩
  exact ⟨by simpa only [Fin.val_mk,ite_eq_left (show b+i.val<b+r by omega)] using hx,
    by simpa only [Fin.val_mk,ite_eq_right (show ¬b+r+i.val<b+r by omega)] using hy⟩

end QuartetApprox.TreeWordGlobal.Loops
