module
public import QuartetApprox.TreeWordGlobalLoopsDecodeSlices
@[expose] public section
namespace QuartetApprox.TreeWordGlobal.Loops
open WordProgram TreeWordEnumerate
open TreeWordRelabel (unary)

theorem indices_at (b R r : Nat) (hr : r≤R) (tuple : List Nat) (len : tuple.length=b+2*r)
    (file : RegisterFile (registers b R)) (indices : Indices (layers b R r hr) tuple file)
    (i : Fin (b+2*r)) : file (layer b R r hr i).index=unary (tuple.getD i.val 0) := by
  have hh := indices.get (i := i.val) (by simp only [layers,List.length_ofFn]; exact i.isLt) (by omega)
  simpa only [layers,List.get_eq_getElem,List.getElem_ofFn,getD_at tuple i.val (by omega),unary] using hh

theorem anchor_index (b R r : Nat) (hr : r≤R) (i : Fin b) :
    (layer b R r hr ⟨i.val,by have hi := i.isLt; omega⟩).index=(layout b R).anchor i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [layer,coordinate,phase,Fin.val_mk,Matrix.cons_val_zero,Matrix.cons_val,
    ite_eq_left (show i.val<b+r by omega),anchor_val]

theorem editX_index (b R r : Nat) (hr : r≤R) (i : Fin r) :
    (layer b R r hr ⟨b+i.val,by have hi := i.isLt; omega⟩).index=(editSource b R r hr i).1 := by
  apply Fin.ext
  have hi := i.isLt
  simp only [layer,coordinate,phase,Fin.val_mk,Matrix.cons_val_zero,Matrix.cons_val,
    ite_eq_left (show b+i.val<b+r by omega),editSource]
  omega

theorem editID_index (b R r : Nat) (hr : r≤R) (i : Fin r) :
    (layer b R r hr ⟨b+r+i.val,by have hi := i.isLt; omega⟩).index=(editSource b R r hr i).2 := by
  apply Fin.ext
  have hi := i.isLt
  simp only [layer,coordinate,phase,Fin.val_mk,Matrix.cons_val_zero,Matrix.cons_val,
    ite_eq_right (show ¬b+r+i.val<b+r by omega),editSource]
  omega

theorem anchor_words (b R r : Nat) (hr : r≤R) (tuple : List Nat) (len : tuple.length=b+2*r)
    (file : RegisterFile (registers b R)) (indices : Indices (layers b R r hr) tuple file) :
    ∀ i,file ((layout b R).anchor i)=unary (tupleAnchors b tuple i) := by
  intro i
  have hh := indices_at b R r hr tuple len file indices ⟨i.val,by have hi := i.isLt; omega⟩
  simpa only [anchor_index,tupleAnchors,Fin.val_mk] using hh

theorem edit_words (b R r : Nat) (hr : r≤R) (tuple : List Nat) (len : tuple.length=b+2*r)
    (file : RegisterFile (registers b R)) (indices : Indices (layers b R r hr) tuple file) :
    TreeWordCorrection.SourceWords (editSources b R r hr) (tupleEdits b r tuple) file := by
  have sourceEq : editSources b R r hr=List.ofFn (editSource b R r hr) := by
    simp only [editSources,List.finRange,List.map_ofFn,Function.comp_def]
  unfold TreeWordCorrection.SourceWords
  rw [sourceEq]
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp only [List.length_ofFn,tupleEdits_length],?_⟩
  intro i hi hj
  have hir : i<r := by simpa only [List.length_ofFn] using hi
  have hx := indices_at b R r hr tuple len file indices ⟨b+i,by omega⟩
  have hy := indices_at b R r hr tuple len file indices ⟨b+r+i,by omega⟩
  rw [editX_index b R r hr ⟨i,hir⟩] at hx
  rw [editID_index b R r hr ⟨i,hir⟩] at hy
  simpa only [List.get_eq_getElem,List.getElem_ofFn,tupleEdits,unary,Fin.val_mk] using And.intro hx hy

end QuartetApprox.TreeWordGlobal.Loops
