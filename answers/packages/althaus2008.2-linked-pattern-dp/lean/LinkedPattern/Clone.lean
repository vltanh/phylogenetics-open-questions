module

public import LinkedPattern.Restrict

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X Y A : Type*} {t l r : Tree X} {q : Tree Y} {x : X}

variable {l' r' t' : Tree (X ⊕ Bool)} {c : Bool} {R : Tree X} {N : Network X}


variable [DecidableEq X] {y : X}

def clone (x y : X) : Tree X → Tree X
  | .tip z => if z = x then .fork (.tip z) (.tip y) else .tip z
  | .fork l r => .fork (clone x y l) (clone x y r)

def insertAt (x y : X) (l : List X) := if x ∈ l then y :: l else l

theorem insert_append {a b : List X} (d : (a ++ b).Nodup) :
    (insertAt x y a ++ insertAt x y b).Perm (insertAt x y (a ++ b)) := by
  have n := fun u v => (List.nodup_append.mp d).2.2 x u x v rfl
  by_cases m : x ∈ a
  · simp [insertAt,m,show x ∉ b from n m]
  by_cases z : x ∈ b <;> simp [insertAt,m,z]

theorem clone_perm (d : (tips t).Nodup) (x y : X) :
    (tips (clone x y t)).Perm (insertAt x y (tips t)) := by
  induction t with
  | tip z =>
    by_cases e : z = x
    · subst z;simpa [tips,clone,insertAt] using (List.Perm.swap y x [])
    simp [clone,e,tips,insertAt,Ne.symm e]
  | fork l r ih jh =>
    have ⟨ld,rd,_⟩ := fork_nd d
    rw [clone,tips]
    exact ((ih ld).append (jh rd)).trans (insert_append d)

theorem clone_back (d : (tips t').Nodup) (x y : X) :
    (backboneTips (clone (.inl x) (.inl y) t')).Perm (insertAt x y (backboneTips t')) := by
  change (List.filterMap _ _).Perm _
  apply ((clone_perm d _ _).filterMap _).trans
  by_cases m : Sum.inl x ∈ tips t'
  · have m' := mem_backbone.mpr m
    rw [insertAt,insertAt,ite_eq_left m,ite_eq_left m']
    exact .refl _
  have m' := mt mem_backbone.mp m
  rw [insertAt,insertAt,ite_eq_right m,ite_eq_right m']
  exact .refl _

theorem clone_summary (x y : X) (t : Tree (X ⊕ Bool)) :
    tagSummary (clone (.inl x) (.inl y) t) = tagSummary t := by
  induction t with
  | tip z =>
    cases z with
    | inl u => by_cases e : u = x <;> simp [clone,e]; rfl
    | inr => simp [clone]
  | fork a b ih jh => rw [clone,tagSummary,ih,jh];rfl

theorem clone_pure (d : (tips t').Nodup) (x y : X)
    (h : ∀ v ∈ tips t', ∃ z, v = .inl z) :
    ∀ v ∈ tips (clone (.inl x) (.inl y) t'), ∃ z, v = .inl z := by
  intro v m
  have u := (clone_perm d _ _).mem_iff.mp m
  unfold insertAt at u
  split at u
  · rcases List.mem_cons.mp u with rfl|a
    · exact ⟨_,rfl⟩
    exact h v a
  exact h v u

theorem clone_off (d : (tips t').Nodup) (x y : X) (h : offTagPath t') :
    offTagPath (clone (.inl x) (.inl y) t') := by
  cases t' with
  | tip => contradiction
  | fork l r =>
    have ⟨ld,rd,_⟩ := fork_nd d
    exact Or.imp (clone_pure ld x y) (clone_pure rd x y) h

def copied (N : Network X) (x y : X) : Network X :=
  ⟨clone x y N.recombinant, clone (.inl x) (.inl y) N.backbone⟩

theorem copied_ok {T : Finset X} (h : N.admissible T) (m : x ∈ T) (n : y ∉ T) :
    (copied N x y).admissible (insert y T) := by
  have d := h.1
  have l := h.2.2.2.2.2.2.1
  have e := h.2.2.2.2.2.2.2
  let b := N.backbone
  let R := N.recombinant
  let B := clone (Sum.inl x) (Sum.inl y) b
  rw [←e,List.mem_toFinset] at m n
  have np : Sum.inl y ∉ tips b := fun u =>
    n (List.mem_append.mpr (.inr (mem_backbone.mpr u)))
  have pm := clone_perm d (.inl x) (.inl y)
  have nd : (tips B).Nodup := pm.nodup_iff.mpr (by
    unfold insertAt
    split
    · exact List.nodup_cons.mpr ⟨np,d⟩
    exact d)
  have t : Both B := by
    intro k
    apply pm.mem_iff.mpr
    unfold insertAt
    split <;> simp [h.tags k]
  have z := (tag_facts d h.tags).1
  rw [ite_eq_left h.2.2.2.2.1,←clone_summary x y] at z
  have ge : 4 ≤ tagDistance B := by
    rw [(tag_facts nd t).1] at z
    split at z <;> first | assumption | contradiction
  have off := clone_off d x y h.2.2.2.1
  have p := ((clone_perm (List.nodup_append.mp l).1 x y).append
      (clone_back d x y)).trans (insert_append l)
  rw [insertAt,ite_eq_left m] at p
  refine ⟨nd,t _,t _,off,ge,enough nd t off ge,
    p.nodup_iff.mpr (List.nodup_cons.mpr ⟨n,l⟩),?_⟩
  exact (permFin p).trans (by rw [List.toFinset_cons,e])

variable [Fintype A] [Nonempty A] [DecidableEq A] {col : X → A}

omit [Fintype A] [Nonempty A] in
theorem cloned_mask (f : X → Finset A) (e : f x = f y) (u : (f x).Nonempty) (t : Tree X) :
    fitch f (clone x y t) = fitch f t := by
  induction t with
  | tip z =>
    by_cases b : z = x
    · subst z;simp [clone,fitch,←e,u.ne_empty]
    simp [clone,b]
  | fork a b ih jh => rw [clone,fitch_fork,ih,jh,fitch_fork]

theorem copied_cost {T : Finset X} (h : N.admissible T) (m : x ∈ T) (n : y ∉ T)
    (s : col x = col y) (c : Bool) :
    displayCost (copied N x y) col c = displayCost N col c := by
  rw [valid_site (copied_ok h m n),valid_site h]
  simp only [taggedSite,copied]
  rw [cloned_mask (fun z => {col z}) (x := x) (y := y) (by rw [s]) (singleton_nonempty _) N.recombinant]
  rw [root_minimum (augmented_ok col N.recombinant c _),
    root_minimum (augmented_ok col N.recombinant c _)]
  congr 2
  apply cloned_mask
  · simp [augmentedStates,s]
  exact singleton_nonempty _

end
end LinkedPattern
