module

public import CassThreeTrees.Defs

@[expose] public section
namespace CassThreeTrees

section

open Finset

theorem choices_included (p : Policy) (k : Nat) (s : State) :
    choices p k s ⊆ flexible k s := by
  intro d hd
  rw [flexible, List.mem_eraseDups, List.mem_append]
  suffices d ∈ choices ⟨p.small,true⟩ k s by
    cases p with
    | mk small skip =>
      cases small
      · exact .inr this
      · exact .inl this
  unfold choices at hd ⊢
  split
  · simpa [*] using hd
  · rename_i h
    rw [ite_eq_right h] at hd
    rw [List.mem_cons] at hd ⊢
    rcases hd with he|hd
    · exact .inl he
    right
    obtain ⟨x,hx,hd⟩ := List.mem_flatMap.mp hd
    refine List.mem_flatMap.mpr ⟨x,hx,?_⟩
    dsimp only at hd ⊢
    split <;> rename_i hkeep
    · simp [hkeep] at hd
    rw [ite_eq_right hkeep] at hd
    split
    · rename_i hzero
      simpa [hzero] using hd
    rename_i hzero
    rw [ite_eq_right hzero] at hd
    cases p with
    | mk small skip =>
      cases skip
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hd
        split <;> simp [hd]
      · exact hd

theorem search_included (p : Policy) (k : Nat) (s : State) :
    search (choices p) k s ⊆ search flexible k s := by
  induction k generalizing s with
  | zero => rw [search, search]
  | succ k ih =>
    rw [search, search]
    intro a ha
    obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨d, choices_included p k s hd,
      List.mem_flatMap.mpr ⟨b,ih d.later hb,he⟩⟩

def afterFirst (d : Deletion) : List Profile :=
  (search flexible 2 d.later).flatMap (restore initial d)

def afterSecond (d e : Deletion) : List Profile :=
  ((search flexible 1 e.later).flatMap (restore d.later e)).flatMap (restore initial d)

theorem first_unfold (d : Deletion) :
    afterFirst d = (flexible 1 d.later).flatMap (afterSecond d) := by
  rw [afterFirst, search, List.flatMap_assoc]
  rfl

lemma discard {xs : List Profile} {f : Profile → List Profile} {k n : Nat}
    (h : ((xs.drop k).take n).flatMap f = []) (ht : (xs.drop (k+n)).flatMap f = []) :
    (xs.drop k).flatMap f = [] := by
  rw [← List.take_append_drop n (xs.drop k), List.flatMap_append, h, List.drop_drop, ht,
    List.append_nil]

lemma cons_nil {d : Deletion} {ds : List Deletion} {f : Deletion → List Profile}
    (h : f d = []) (t : ds.flatMap f = []) :
    (d :: ds).flatMap f = [] := by
  rw [List.flatMap_cons, h, t, List.append_nil]

end

end CassThreeTrees
