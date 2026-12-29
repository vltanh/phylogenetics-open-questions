module

public import FitchEditing.ModelDefs

@[expose] public section

namespace FitchEditing

open Finset
open scoped Classical
variable {V : Type} {R T : Rel V} {w : Weight V}

theorem explained_coded (h : Explained R) : Coded R := by
  obtain ⟨t,he⟩ := h
  have make (x : V) : ∃ u : List ℕ, u <+: t.path x ∧ (u = [] ∨ u ∈ t.marks) ∧
      ∀ p ∈ t.marks, p <+: t.path x → p <+: u := by
    let S := insert [] (t.marks.toFinset.filter (fun p => p <+: t.path x))
    obtain ⟨u,hu,best⟩ := exists_max_image S List.length (by exact ⟨[],mem_insert_self ..⟩)
    have d : u = [] ∨ u ∈ t.marks ∧ u <+: t.path x := by simpa [S] using hu
    have sub : u <+: t.path x := by rcases d with rfl|k; exact List.nil_prefix; exact k.2
    refine ⟨u,sub,d.imp_right And.left,fun p m a => ?_⟩
    exact List.prefix_of_prefix_length_le a sub (best p (mem_insert_of_mem
      (mem_filter.mpr ⟨List.mem_toFinset.mpr m,a⟩)))
  choose q data using make
  have test (x y : V) : R x y = true ↔ ¬ q y <+: q x := by
    rw [he]
    constructor
    · rintro ⟨p,m,a,b⟩ sub
      exact b (((data y).2.2 p m a).trans (sub.trans (data x).1))
    · intro bad
      rcases (data y).2.1 with e|m
      · exact (bad (by rw [e]; exact List.nil_prefix)).elim
      · exact ⟨q y,m,(data y).1,fun a => bad ((data x).2.2 _ m a)⟩
  exact ⟨q,test⟩

theorem reserved_prefix (u v : List ℕ) (i : ℕ) :
    u.map Nat.succ <+: v.map Nat.succ ++ [0,i] ↔ u <+: v := by
  induction u generalizing v with
  | nil => simp
  | cons x xs ih =>
    cases v with
    | nil => simp [List.cons_prefix_cons]
    | cons y ys => simp [List.cons_prefix_cons,ih]

theorem reserved_equal (u v : List ℕ) (i j : ℕ)
    (h : u.map Nat.succ ++ [0,i] <+: v.map Nat.succ ++ [0,j]) : i = j := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp [List.cons_prefix_cons] at h
    exact h
  | cons x xs ih =>
    cases v with
    | nil => simp [List.cons_prefix_cons] at h
    | cons y ys => exact ih _ (List.cons_prefix_cons.mp h).2

/-- `lem:codes` The marked-address relation is equivalent to a prefix test on vertex codes. -/
theorem addresses_iff [Fintype V] (R : Rel V) : Explained R ↔ Coded R := by
  refine ⟨explained_coded,?_⟩
  rintro ⟨q,arc⟩
  let tag (x : V) := (Fintype.equivFin V x).val
  let path (x : V) := (q x).map Nat.succ ++ [0, tag x]
  have sep (x y : V) (p : path x <+: path y) : x = y :=
    (Fintype.equivFin V).injective (Fin.ext (reserved_equal _ _ _ _ p))
  let marks := univ.toList.map (fun x : V => (q x).map Nat.succ)
  refine ⟨⟨path,sep,marks⟩,fun x y => ?_⟩
  rw [arc]
  constructor
  · intro bad
    exact ⟨(q y).map Nat.succ,List.mem_map.mpr ⟨y,by simp,rfl⟩,
      (reserved_prefix ..).mpr (List.prefix_refl _),fun p => bad ((reserved_prefix ..).mp p)⟩
  · rintro ⟨p,m,a,b⟩ pre
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact b ((reserved_prefix ..).mpr (((reserved_prefix ..).mp a).trans pre))

end FitchEditing
