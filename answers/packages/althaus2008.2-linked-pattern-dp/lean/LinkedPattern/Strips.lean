module

public import LinkedPattern.Bound
public import LinkedPattern.Transfer

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X A : Type*} [DecidableEq X] [DecidableEq A] {x y : X} {T S Q : Finset X}
  {E F : List (X × X)} {C : List (X → A)} {d : ℕ}


variable [Fintype A] [Nonempty A] {N : Network X}

omit [DecidableEq X] in
theorem bit_cost (nd : (tips N.backbone).Nodup) (col : X → A) (k : Bool) :
    taggedSite N col k = baseline N col + delta N col k ∧ delta N col k ≤ 1 := by
  let f := augmentedStates col (fitch (fun x => {col x}) N.recombinant).1 k
  let g := freeTag col
  have z : ∀ y ∈ tips N.backbone, y ≠ Sum.inr k → f y = g y := by
    rintro (a|b) _ u
    · rfl
    simp only [ne_eq,Sum.inr.injEq] at u
    simp [f,g,freeTag,augmentedStates,u]
  have le := (bounded nd (.inr k) 0 (fun y m n => (z y m n).symm)
    (by intro p;simp [g,freeTag])).1
  have hi := (bounded nd (.inr k) 1 z (by intro p;split_ifs <;> omega)).1
  change rootValue (freeTag col) N.backbone ≤
    rootValue (augmentedStates col (fitch (fun x => {col x}) N.recombinant).1 k) N.backbone + 0 at le
  unfold f g at hi
  unfold delta baseline taggedSite
  dsimp only
  omega

theorem site_decompose (h : N.admissible T) (col : X → A) (k : Bool) :
    displayCost N col k =
      baseline N col + byParent (delta N col false,delta N col true) k := by
  rw [valid_site h,(bit_cost h.1 col k).1]
  cases k <;> rfl

theorem strip_sum (h : N.admissible T) (p : List Bool) (len : p.length = C.length) :
    (C.zipWith (displayCost N) p).sum = (C.map (baseline N)).sum + mutation (strip N C) p := by
  induction C generalizing p with
  | nil => rfl
  | cons col C ih =>
    cases p with
    | nil => simp at len
    | cons k p =>
      have z := ih p (by simpa using len)
      simp only [List.zipWith_cons_cons,List.sum_cons,List.map_cons,strip,mutation] at *
      rw [site_decompose h col k,z]
      omega

theorem block_score (h : N.admissible T) (B : List Block)
    (e : blocksList B = strip N C) {α : ℚ} (hα : 0 ≤ α) :
    IsLeast (lengthCosts (networkScore α C N) C.length)
      (((C.map (baseline N)).sum : ℚ) + scan α B) := by
  have u := scan_min hα B
  have len : (blocksList B).length = C.length := by simp [e,strip]
  rw [len] at u
  have val (p : List Bool) (d : p.length = C.length) :
      networkScore α C N p =
        ((C.map (baseline N)).sum : ℚ) + linkedScore α (blocksList B) p := by
    rw [networkScore,strip_sum h p d,e,Nat.cast_add,add_assoc]
    rfl
  obtain ⟨p,d,w⟩ := u.1
  refine ⟨⟨p,d,by rw [val p d,w]⟩,?_⟩
  rintro _ ⟨q,m,rfl⟩
  rw [val q m]
  exact add_le_add_right (u.2 ⟨q,m,rfl⟩) _

end
end LinkedPattern
