module
public import BinaryPad.Slots
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

variable {k : ℕ}

theorem cols_length (k : ℕ) (l : List ℕ) : (cols k l).length = countCols k l := by
  induction l with
  | nil => simp [cols,countCols]
  | cons c l ih =>
    simp only [cols,countCols,List.flatMap_cons,List.length_append,List.length_map,
      List.length_finRange,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

theorem unique_at (c : ℕ) (x : Fin k → Vector) :
    hits ((List.finRange k).map (fun i => (c,i))) (fun a => ∀ i, permits i (x i) a) =
      if ∃ j, x j c then 1 else 0 := by
  let p := fun j => @decide (∀ i, permits i (x i) (c,j)) (Classical.propDecidable _)
  unfold hits
  rw [List.filter_map,List.length_map]
  change ((List.finRange k).filter p).length = _
  let s := univ.filter (fun i => x i c)
  have spec (j : Fin k) :
      j ∈ (List.finRange k).filter p ↔ j ∈ s ∧ ∀ z ∈ s, j ≤ z := by
    have test : p j = true ↔ ∀ i, permits i (x i) (c,j) := iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))
    simp only [List.mem_filter,List.mem_finRange,true_and,test,
      s,mem_filter,mem_univ,permits]
    constructor
    · intro h
      exact ⟨(h j).2 rfl,fun i v => le_of_not_gt fun g => (h i).1 g v⟩
    rintro ⟨v,h⟩ i
    exact ⟨fun g r => (h i r).not_gt g,fun e => by rw [e];exact v⟩
  split
  · rename_i ex
    have g : s.Nonempty := by simpa [Finset.Nonempty,s] using ex
    let a := s.min' g
    have eq (j : Fin k) : j ∈ (List.finRange k).filter p ↔ j = a := by
      rw [spec]
      constructor
      · exact fun h => le_antisymm (h.2 a (min'_mem s g)) (min'_le s _ h.1)
      rintro rfl
      exact ⟨min'_mem s g,fun j h => min'_le s j h⟩
    have n := List.nodup_finRange k |>.filter p
    generalize (List.finRange k).filter p = w at n eq ⊢
    cases w with
    | nil => have := (eq a).mpr rfl;contradiction
    | cons b w =>
      have r := (eq b).mp (by simp)
      cases w with
      | nil => rfl
      | cons d v =>
        have u := (eq d).mp (by simp)
        have := r.trans u.symm
        simp [this] at n
  rename_i h
  have e : (List.finRange k).filter p = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j q
    exact h ⟨j,(mem_filter.mp (spec j |>.mp q).1).2⟩
  rw [e]
  rfl

theorem column_test (l : List ℕ) (x : Fin k → Vector) :
    let H := hits (cols k l) (fun a => ∀ i, permits i (x i) a)
    H ≤ l.length ∧ (l.length ≤ H ↔ covers l x) := by
  induction l with
  | nil => simp [hits,cols,covers]
  | cons c l ih =>
    have e : hits (cols k (c::l)) (fun a => ∀ i, permits i (x i) a) =
        (if ∃ j, x j c then 1 else 0) + hits (cols k l) (fun a => ∀ i, permits i (x i) a) := by
      rw [← unique_at c x]
      simp [hits,cols]
    dsimp only
    dsimp only at ih
    rw [e,List.length_cons]
    have p : covers (c::l) x ↔ (∃ j, x j c) ∧ covers l x := by simp [covers]
    rw [p,← ih.2]
    have hle := ih.1
    by_cases g : ∃ j, x j c
    · simp only [g,ite_true,true_and];omega
    simp only [g,ite_false,false_and,zero_add,iff_false]
    exact ⟨Nat.le_succ_of_le hle, Nat.not_lt.mpr hle⟩

end BinaryPad
