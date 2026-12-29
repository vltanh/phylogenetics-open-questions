module

public import LinkedPattern.Fitch

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X Y A : Type*} {t l r : Tree X} {q : Tree Y} {x : X}

variable {l' r' t' : Tree (X ⊕ Bool)} {c : Bool} {R : Tree X} {N : Network X}


def names : Option (Tree X) → List X
  | none => []
  | some t => tips t

def active (R : Tree X) (c : Bool) : X ⊕ Bool → List X
  | .inl x => [x]
  | .inr k => if k = c then tips R else []

@[simp] theorem names_join (a b : Option (Tree X)) :
    names (joined a b) = names a ++ names b := by
  cases a <;> cases b <;> simp [joined,names,tips]

theorem names_display (R : Tree X) (c : Bool) (t : Tree (X ⊕ Bool)) :
    names (display R c t) = (tips t).flatMap (active R c) := by
  induction t with
  | tip z =>
    cases z with
    | inl x => simp [display,names,tips,active]
    | inr d => by_cases dc : d = c <;> simp [display,names,tips,active,dc]
  | fork l r ih jh => simp [display,ih,jh,tips]

theorem tips_ne (t : Tree X) : tips t ≠ [] := by
  induction t with
  | tip => simp [tips]
  | fork l r ih jh => simp [tips,ih]

@[simp] theorem mem_backbone : x ∈ backboneTips t' ↔ .inl x ∈ tips t' := by
  rw [backboneTips,List.mem_filterMap]
  constructor
  · rintro ⟨a,h,e⟩
    cases a <;> simp_all
  exact fun h => ⟨.inl x,h,rfl⟩

@[simp] theorem back_fork (a b : Tree (X ⊕ Bool)) :
    backboneTips (.fork a b) = backboneTips a ++ backboneTips b := by
  simp [backboneTips,tips]

@[simp] theorem mem_display :
    x ∈ names (display R c t') ↔ x ∈ backboneTips t' ∨
      (.inr c ∈ tips t' ∧ x ∈ tips R) := by
  simp only [names_display,List.mem_flatMap,mem_backbone]
  constructor
  · rintro ⟨a,h,ax⟩
    cases a with
    | inl y => simp [active] at ax; exact .inl (ax.symm ▸ h)
    | inr b => unfold active at ax;split at ax <;> simp_all
  rintro (h|⟨h,h'⟩)
  · exact ⟨.inl x,h,by simp [active]⟩
  exact ⟨.inr c,h,by simpa [active]⟩

variable [Fintype A] [Nonempty A] [DecidableEq A] {col : X → A}

def optFitch (f : X → Finset A) : Option (Tree X) → Finset A × ℕ
  | none => (univ,0)
  | some z => fitch f z

def combine (u v : Finset A × ℕ) : Finset A × ℕ :=
  if (u.1 ∩ v.1).Nonempty then (u.1 ∩ v.1, u.2+v.2) else (u.1 ∪ v.1, u.2+v.2+1)

theorem opt_nonempty (col : X → A) (t : Option (Tree X)) :
    (optFitch (fun x => {col x}) t).1.Nonempty := by
  cases t with
  | none => exact univ_nonempty
  | some t => exact masks (singleton_ok col t)

theorem opt_join (col : X → A) (a b : Option (Tree X)) :
    optFitch (fun x => {col x}) (joined a b) =
      combine (optFitch (fun x => {col x}) a) (optFitch (fun x => {col x}) b) := by
  have bne := opt_nonempty col b
  have ane := opt_nonempty col a
  cases a <;> cases b <;> first | rfl | simp [joined,optFitch,combine] at *
  · exact fun h => (bne.ne_empty h).elim
  · exact fun h => (ane.ne_empty h).elim

omit [Fintype A] [Nonempty A] in
theorem fitch_fork (f : X → Finset A) (l r : Tree X) :
    fitch f (.fork l r) = combine (fitch f l) (fitch f r) := by rfl

def plus (p : Finset A × ℕ) (k : ℕ) := (p.1,p.2 + k)

omit [Fintype A] [Nonempty A] in
theorem plus_combine (p q : Finset A × ℕ) (a b : ℕ) :
    combine (plus p a) (plus q b) = plus (combine p q) (a+b) := by
  by_cases h : (p.1 ∩ q.1).Nonempty <;>
    simp [combine,plus,h,add_comm,add_assoc,add_left_comm]

theorem augmented_ok (col : X → A) (R : Tree X) (c : Bool) (t : Tree (X ⊕ Bool)) :
    Allowed (augmentedStates col (fitch (fun x => {col x}) R).1 c) t := by
  intro z _
  cases z with
  | inl => exact singleton_nonempty _
  | inr =>
    rw [augmentedStates]
    split
    · exact masks (singleton_ok col R)
    exact univ_nonempty

variable [DecidableEq X]

theorem display_profile (R : Tree X) (c : Bool) (col : X → A) (t : Tree (X ⊕ Bool))
    (nd : (tips t).Nodup) :
    let p := fitch (fun x => {col x}) R
    optFitch (fun x => {col x}) (display R c t) =
      plus (fitch (augmentedStates col p.1 c) t)
        (if Sum.inr c ∈ tips t then p.2 else 0) := by
  dsimp only
  induction t with
  | tip x =>
    cases x with
    | inl a => simp [display,optFitch,plus,fitch,tips,augmentedStates]
    | inr a =>
      by_cases e : c = a <;>
        simp [display,optFitch,plus,fitch,tips,augmentedStates,e,Ne.symm]
  | fork l r ih jh =>
    rw [tips,List.nodup_append] at nd
    rw [display,opt_join,ih nd.1,jh nd.2.1,plus_combine,fitch_fork,tips]
    have n := fun a b => nd.2.2 (.inr c) a (.inr c) b rfl
    by_cases x : Sum.inr c ∈ tips l
    · simp [x,show Sum.inr c ∉ tips r from n x]
    simp [x]

theorem display_site (R : Tree X) (c : Bool) (col : X → A) (t : Tree (X ⊕ Bool))
    (nd : (tips t).Nodup) (has : .inr c ∈ tips t) :
    displayCost ⟨R,t⟩ col c = taggedSite ⟨R,t⟩ col c := by
  have p := congrArg Prod.snd (display_profile R c col t nd)
  unfold displayCost taggedSite
  simp only [plus,ite_eq_left has,root_minimum (augmented_ok col R c t)] at *
  cases e : display R c t with
  | none =>
    rw [e] at p
    simp only [optFitch] at p
    dsimp only
    omega
  | some s =>
    rw [e] at p
    simp only [optFitch] at p
    simp only [root_minimum (singleton_ok col s)]
    omega

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem Network.admissible.tags {T : Finset X} (h : N.admissible T) (c : Bool) :
    .inr c ∈ tips N.backbone := by
  cases c
  · exact h.2.1
  exact h.2.2.1

theorem valid_site {T : Finset X} (h : N.admissible T) (col : X → A) (c : Bool) :
    displayCost N col c = taggedSite N col c :=
  display_site _ _ _ _ h.1 (h.tags c)

theorem equal_scores (taxa : Finset X) (columns : List (X → A)) (alpha : ℚ) :
    feasibleScores taxa columns alpha = taggedScores taxa columns alpha := by
  ext v
  constructor <;> rintro ⟨n,p,h,e,rfl⟩ <;> refine ⟨n,p,h,e,?_⟩
  · rw [networkScore,show displayCost n = taggedSite n from funext fun c =>
      funext fun k => valid_site h c k]
  · rw [networkScore,show displayCost n = taggedSite n from funext fun c =>
      funext fun k => valid_site h c k]

end
end LinkedPattern
