module

public import LinkedPattern.Rooting

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X Y A : Type*} {t l r : Tree X} {q : Tree Y} {x : X}

variable {l' r' t' : Tree (X ⊕ Bool)} {c : Bool} {R : Tree X} {N : Network X}


theorem Free.const (h : Free t') (R : Tree X) (c d : Bool) :
    display R c t' = display R d t' := by
  induction t' with
  | tip z =>
    cases z with
    | inl => rfl
    | inr k => exact (h k (by simp [tips])).elim
  | fork a b ih jh =>
    rw [display,display,ih (fun k m => h k (by simp [tips,m])),
      jh (fun k m => h k (by simp [tips,m]))]

variable [DecidableEq X] {z : List Bool}

theorem zero_path (p : tipPath x t = some z) (len : z.length = 0) : t = .tip x := by
  cases t with
  | tip y =>
    rw [tipPath] at p
    split at p
    · subst y;rfl
    contradiction
  | fork l r =>
    rw [tipPath] at p
    cases e : tipPath x l with
    | some => simp [e] at p;subst z;simp at len
    | none =>
      cases e' : tipPath x r with
      | none => simp [e,e'] at p
      | some => simp [e,e'] at p;subst z;simp at len

theorem short_path (p : tipPath x t = some z) (len : z.length ≤ 1) :
    t = .tip x ∨ ∃ s, t = .fork (.tip x) s ∨ t = .fork s (.tip x) := by
  cases t with
  | tip y =>
    rw [tipPath] at p
    split at p
    · subst y;exact .inl rfl
    contradiction
  | fork l r =>
    rw [tipPath] at p
    cases e : tipPath x l with
    | some a =>
      simp [e] at p
      subst z
      exact .inr ⟨r,.inl (by rw [zero_path e (by simpa using len)])⟩
    | none =>
      cases e' : tipPath x r with
      | none => simp [e,e'] at p
      | some a =>
        simp [e,e'] at p
        subst z
        exact .inr ⟨l,.inr (by rw [zero_path e' (by simpa using len)])⟩

variable [Fintype A] [Nonempty A] [DecidableEq A] {a b : Option (Tree X)}

def Seen (R : Tree X) (col : X → A) (t : Tree (X ⊕ Bool)) (c : Bool) :=
  optFitch (fun x => {col x}) (display R c t)

omit [DecidableEq X] [Nonempty A] in
theorem opt_swap (col : X → A) (a b : Option (Tree X)) :
    optFitch (fun x => {col x}) (joined a b) =
      optFitch (fun x => {col x}) (joined b a) := by
  cases a <;> cases b <;> first | rfl | exact fitch_swap _ _ _

omit [DecidableEq X] [Nonempty A] in
theorem seen_swap (R : Tree X) (col : X → A) (l r : Tree (X ⊕ Bool)) (k : Bool) :
    Seen R col (.fork l r) k = Seen R col (.fork r l) k := by
  simp only [Seen,display]
  exact opt_swap _ _ _

omit [DecidableEq X] [Nonempty A] in
theorem opposite (R : Tree X) (col : X → A) (c : Bool) {t : Tree (X ⊕ Bool)}
    (shape : t = .tip (.inr (!c)) ∨
      ∃ s, t = .fork (.tip (.inr (!c))) s ∨ t = .fork s (.tip (.inr (!c))))
    (nd : (tips (.fork (.tip (.inr c)) t)).Nodup) :
    Seen R col (.fork (.tip (.inr c)) t) false =
    Seen R col (.fork (.tip (.inr c)) t) true := by
  rcases shape with rfl | ⟨s,rfl|rfl⟩
  · cases c <;> rfl
  · have h : Free s := by
      intro k
      cases k <;> cases c <;>
        simp [tips] at nd <;> simp_all
    cases c <;> simp [Seen,display,joined,h.const R false true]
  have h : Free s := by
    intro k
    cases k <;> cases c <;>
      simp [tips,List.nodup_append] at nd <;> grind
  cases c <;> cases u : display R true s <;>
    simp [Seen,display,h.const R false true,u,joined,optFitch] <;> exact fitch_swap _ _ _

theorem short_eq (nd : (tips t').Nodup) (h : Both t') (len : tagDistance t' < 4)
    (R : Tree X) (col : X → A) :
    Seen R col t' false = Seen R col t' true := by
  induction t' with
  | tip z => exact (no_pair z h).elim
  | fork l r ih jh =>
    have ⟨dl,dr,sep⟩ := fork_nd nd
    rcases both_split h nd with ⟨a,b⟩|⟨a,b⟩|⟨k,a,b⟩
    · rw [distance_left a] at len
      have f := ih dl a len
      unfold Seen at *
      rw [display,display,opt_join,opt_join,f,b.const R false true]
    · rw [distance_right a b] at len
      have f := jh dr b len
      unfold Seen at *
      rw [display,display,opt_join,opt_join,f,a.const R false true]
    obtain ⟨u,p⟩ := has_path a
    obtain ⟨v,q⟩ := has_path b
    rw [distance_split (fun z => sep _ z b) p q] at len
    by_cases lu : u.length = 0
    · have et := zero_path p lu
      subst l
      exact opposite R col k (short_path q (by omega)) nd
    have et := zero_path q (by omega)
    subst r
    rw [seen_swap,seen_swap R col l]
    apply opposite R col (!k)
    · simpa using short_path p (by omega)
    rw [tips] at *
    exact List.perm_append_comm.nodup_iff.mp nd

omit [DecidableEq X] in
theorem seen_cost (R : Tree X) (c : Bool) (t : Tree (X ⊕ Bool)) (col : X → A) :
    displayCost ⟨R,t⟩ col c = (Seen R col t c).2 := by
  simp only [displayCost,Seen]
  cases display R c t with
  | none => rfl
  | some s => exact root_minimum (singleton_ok col s)

theorem short_cost (nd : (tips t').Nodup) (h : Both t') (len : tagDistance t' < 4)
    (R : Tree X) (col : X → A) (c : Bool) :
    displayCost ⟨R,t'⟩ col false = displayCost ⟨R,t'⟩ col c := by
  cases c
  · rfl
  rw [seen_cost,seen_cost,short_eq nd h len]

variable {s : Finset X}

theorem short_realize (R : Tree X) (b : Tree (X ⊕ Bool)) (nd : (tips b).Nodup)
    (h : Both b) (len : tagDistance b < 4) (labels : (tips R ++ backboneTips b).Nodup)
    (e : (tips R ++ backboneTips b).toFinset = s) (hn : 4 ≤ s.card)
    (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A] :
    ∃ M : Network X, M.admissible s ∧ ∀ (col : X → A) (k : Bool),
      displayCost M col false = displayCost ⟨R,b⟩ col k := by
  obtain ⟨t,d⟩ := has_display (h false) R
  have p := display_perm nd h false R
  rw [d,names] at p
  have m := p.nodup_iff.mpr labels
  have u := (permFin p).trans e
  rw [←u,List.toFinset_card_of_nodup m] at hn
  obtain ⟨M,v,z⟩ := tree_network A hn m
  refine ⟨M,u ▸ v,fun col k => ?_⟩
  rw [z,←short_cost nd h len]
  simp [displayCost,d]

theorem rooted_realize (R : Tree X) (b : Tree (X ⊕ Bool)) (nd : (tips b).Nodup)
    (h : Both b) (off : offTagPath b) (labels : (tips R ++ backboneTips b).Nodup)
    (e : (tips R ++ backboneTips b).toFinset = s) (hn : 4 ≤ s.card)
    (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A] :
    ∃ (M : Network X) (f : Bool → Bool), M.admissible s ∧ (f = id ∨ f = fun _ => false) ∧
      ∀ (col : X → A) (k : Bool), displayCost M col (f k) = displayCost ⟨R,b⟩ col k := by
  by_cases len : 4 ≤ tagDistance b
  · exact ⟨⟨R,b⟩,id,⟨nd,h _,h _,off,len,enough nd h off len,labels,e⟩,Or.inl rfl,fun _ _ => rfl⟩
  obtain ⟨M,v,z⟩ := short_realize R b nd h (by omega) labels e hn A
  exact ⟨M,fun _ => false,v,Or.inr rfl,z⟩

theorem legalize (R : Tree X) (b : Tree (X ⊕ Bool)) (nd : (tips b).Nodup)
    (h : Both b) (labels : (tips R ++ backboneTips b).Nodup)
    (e : (tips R ++ backboneTips b).toFinset = s) (hn : 4 ≤ s.card)
    (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A] :
    ∃ (M : Network X) (f : Bool → Bool), M.admissible s ∧ (f = id ∨ f = fun _ => false) ∧
      ∀ (col : X → A) (k : Bool), displayCost M col (f k) = displayCost ⟨R,b⟩ col k := by
  have len := (tags_perm nd h).length_eq
  simp only [allNames,List.length_cons,List.length_map] at len
  by_cases none : backboneTips b = []
  · have z := (tag_facts nd h).2
    rw [none,List.length_nil] at len
    obtain ⟨M,v,u⟩ := short_realize R b nd h (by omega) labels e hn A
    exact ⟨M,fun _ => false,v,Or.inr rfl,u⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ none
  obtain ⟨w,u⟩ := root_at_tip A (mem_backbone.mp hx) (by omega)
  let B := Tree.fork (.tip (Sum.inl x)) w
  have nb := u.1.nodup_iff.mp nd
  have both : Both B := fun k => u.1.mem_iff.mp (h k)
  have pm : (tips R ++ backboneTips b).Perm (tips R ++ backboneTips B) :=
    (List.Perm.refl _).append (u.1.filterMap _)
  have off : offTagPath B := Or.inl (by simp [tips])
  obtain ⟨M,f,v,g,d⟩ := rooted_realize R B nb both off (pm.nodup_iff.mp labels)
    ((permFin pm.symm).trans e) hn A
  refine ⟨M,f,v,g,fun col k => ?_⟩
  rw [d,display_site _ _ _ _ nb (both k),display_site _ _ _ _ nd (h k)]
  simp only [taggedSite]
  rw [u.2 _ (fun y => augmented_ok col R k (.tip y) y (by simp [tips]))]

end
end LinkedPattern
