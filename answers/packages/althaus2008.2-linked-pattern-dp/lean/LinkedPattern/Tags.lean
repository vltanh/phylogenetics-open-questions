module

public import LinkedPattern.Display

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X Y A : Type*} {t l r : Tree X} {q : Tree Y} {x : X}

variable {l' r' t' : Tree (X ⊕ Bool)} {c : Bool} {R : Tree X} {N : Network X}


def Both (t : Tree (X ⊕ Bool)) := ∀ k : Bool, .inr k ∈ tips t

def Free (t : Tree (X ⊕ Bool)) := ∀ k : Bool, .inr k ∉ tips t

theorem Free.pure (h : Free t') : ∀ z ∈ tips t', ∃ x, z = .inl x := by
  rintro (x|k) hx
  · exact ⟨x,rfl⟩
  exact (h k hx).elim

theorem Free.summary (h : Free t') : tagSummary t' = .absent := by
  induction t' with
  | tip z =>
    cases z with
    | inl => rfl
    | inr k => exact (h k (by simp [tips])).elim
  | fork a b ih jh =>
    rw [tagSummary,ih (fun k m => h k (by simp [tips,m])),
      jh (fun k m => h k (by simp [tips,m]))]
    rfl

theorem fork_nd (h : (tips (.fork l r)).Nodup) :
    (tips l).Nodup ∧ (tips r).Nodup ∧ ∀ x ∈ tips l, x ∉ tips r := by
  rw [tips,List.nodup_append] at h
  exact ⟨h.1,h.2.1,fun x a b => h.2.2 x a x b rfl⟩

theorem both_split (h : Both (.fork l' r')) (d : (tips (.fork l' r')).Nodup) :
    (Both l' ∧ Free r') ∨ (Free l' ∧ Both r') ∨
      ∃ k : Bool, .inr k ∈ tips l' ∧ .inr (!k) ∈ tips r' := by
  have F := h false
  have T := h true
  have H := (fork_nd d).2.2
  simp only [tips,List.mem_append] at F T
  rcases F with F|F <;> rcases T with T|T
  · left
    have a : Both l' := by intro k;cases k <;> assumption
    exact ⟨a,fun k => H _ (a k)⟩
  · exact .inr (.inr ⟨false,F,T⟩)
  · exact .inr (.inr ⟨true,T,F⟩)
  right;left
  have b : Both r' := by intro k;cases k <;> assumption
  exact ⟨fun k hk => H _ hk (b k),b⟩

theorem no_pair (z : X ⊕ Bool) (h : Both (.tip z)) : False := by
  have F := h false
  have T := h true
  simp [tips] at F T
  grind

theorem tip_len (t : Tree X) : 0 < (tips t).length :=
  List.length_pos_of_ne_nil (tips_ne _)

variable [DecidableEq X]

@[simp] theorem no_path : tipPath x t = none ↔ x ∉ tips t := by
  induction t with
  | tip z => simp [tipPath,tips]
  | fork a b ih jh =>
    rw [tips,List.mem_append,not_or,tipPath]
    cases e : tipPath x a <;> simp [←ih,←jh,e]

theorem has_path (h : x ∈ tips t) : ∃ a, tipPath x t = some a := by
  cases e : tipPath x t with
  | none => exact ((no_path.mp e) h).elim
  | some p => exact ⟨p,rfl⟩

theorem path_left {a : List Bool} (p : tipPath x l = some a) (r : Tree X) :
    tipPath x (.fork l r) = some (false :: a) := by simp [tipPath,p]

theorem path_right {a : List Bool} (n : x ∉ tips l) (p : tipPath x r = some a) :
    tipPath x (.fork l r) = some (true :: a) := by simp [tipPath,no_path.mpr n,p]

theorem path_bound {a : List Bool} (p : tipPath x t = some a) : a.length < (tips t).length := by
  induction t generalizing a with
  | tip z => rw [tipPath] at p;split at p <;> simp_all [tips]
  | fork l r ih jh =>
    have := tip_len l
    have := tip_len r
    rw [tips,List.length_append]
    rw [tipPath] at p
    cases e : tipPath x l with
    | some b =>
      simp only [e, Option.some.injEq] at p
      subst a
      have := ih e
      simp only [List.length_cons];omega
    | none =>
      simp only [e] at p
      cases f : tipPath x r with
      | none => simp [f] at p
      | some b =>
        simp only [f,Option.map_some,Option.some.injEq] at p
        subst a
        have := jh f
        simp only [List.length_cons];omega

theorem distance_left (h : Both l') (r : Tree (X ⊕ Bool)) :
    tagDistance (.fork l' r) = tagDistance l' := by
  obtain ⟨a,p⟩ := has_path (h false)
  obtain ⟨b,q⟩ := has_path (h true)
  simp [tagDistance,path_left p,path_left q,p,q,commonPrefix]
  omega

theorem distance_right (f : Free l') (h : Both r') :
    tagDistance (.fork l' r') = tagDistance r' := by
  obtain ⟨a,p⟩ := has_path (h false)
  obtain ⟨b,q⟩ := has_path (h true)
  simp [tagDistance,path_right (f _) p,path_right (f _) q,p,q,commonPrefix]
  omega

theorem distance_split {a b : List Bool} (n : .inr (!c) ∉ tips l')
    (p : tipPath (.inr c) l' = some a) (q : tipPath (.inr (!c)) r' = some b) :
    tagDistance (.fork l' r') = a.length + b.length + 2 := by
  have h := path_left p r'
  have h' := path_right n q
  cases c <;> simp only [Bool.not_true,Bool.not_false] at h h' <;>
    simp [tagDistance,h,h',commonPrefix] <;> omega

theorem one_tag {a : List Bool} (n : .inr (!c) ∉ tips t') (d : (tips t').Nodup)
    (p : tipPath (.inr c) t' = some a) :
    tagSummary t' = .single c (min 4 a.length) := by
  induction t' generalizing a with
  | tip z =>
    rw [tipPath] at p
    split at p
    · subst z;simp only [Option.some.injEq] at p;subst a;rfl
    cases p
  | fork l r ih jh =>
    have ⟨lnd,rnd,sep⟩ := fork_nd d
    simp only [tips,List.mem_append,not_or] at n
    by_cases lc : .inr c ∈ tips l
    · obtain ⟨b,q⟩ := has_path lc
      have z : Free r := by
        intro k
        have : k = c ∨ k = !c := by cases k <;> cases c <;> decide
        rcases this with rfl|rfl
        · exact sep _ lc
        exact n.2
      rw [path_left q,Option.some.injEq] at p
      subst a
      rw [tagSummary,ih n.1 lnd q,z.summary]
      simp [mergeTags,raiseTag]
      omega
    have z : Free l := by
      intro k
      have : k = c ∨ k = !c := by cases k <;> cases c <;> decide
      rcases this with rfl|rfl
      · exact lc
      exact n.1
    have rc : .inr c ∈ tips r := by
      by_contra nr
      rw [no_path.mpr (by simp [tips,lc,nr])] at p
      contradiction
    obtain ⟨b,q⟩ := has_path rc
    rw [path_right lc q,Option.some.injEq] at p
    subst a
    rw [tagSummary,z.summary,jh n.2 rnd q]
    simp [mergeTags,raiseTag]
    omega

theorem tag_facts (d : (tips t').Nodup) (h : Both t') :
    (tagSummary t' = if 4 ≤ tagDistance t' then .legalPair else .invalid) ∧
    tagDistance t' ≤ (tips t').length := by
  induction t' with
  | tip z => exact (no_pair z h).elim
  | fork l r ih jh =>
    have ⟨lnd,rnd,sep⟩ := fork_nd d
    rw [tagSummary,tips,List.length_append]
    rcases both_split h d with ⟨a,b⟩|⟨a,b⟩|⟨k,a,b⟩
    · have ⟨s,z⟩ := ih lnd a
      rw [s,b.summary,distance_left a]
      split <;> exact ⟨rfl,by omega⟩
    · have ⟨s,z⟩ := jh rnd b
      rw [a.summary,s,distance_right a b]
      split <;> exact ⟨rfl,by omega⟩
    obtain ⟨u,p⟩ := has_path a
    obtain ⟨v,q⟩ := has_path b
    have n := fun m => sep _ m b
    have n' := sep _ a
    rw [one_tag n lnd p,one_tag (by simpa using n') rnd q,distance_split n p q]
    have ha := path_bound p
    have hb := path_bound q
    refine ⟨?_,by omega⟩
    simp [mergeTags]
    split_ifs <;> grind

omit [DecidableEq X] in
theorem back_nd (nd : (tips t').Nodup) : (backboneTips t').Nodup := by
  unfold backboneTips
  apply List.Nodup.filterMap _ nd
  rintro (x|b) (z|c) u k j <;> simp_all

def allNames (t : Tree (X ⊕ Bool)) :=
  (Sum.inr false :: Sum.inr true :: (backboneTips t).map Sum.inl : List (X ⊕ Bool))

omit [DecidableEq X] in
theorem tags_perm (nd : (tips t').Nodup) (h : Both t') :
    (tips t').Perm (allNames t') := by
  have d := (back_nd nd).map (f := (Sum.inl : X → X ⊕ Bool)) Sum.inl_injective
  apply (List.perm_ext_iff_of_nodup nd (by simp [allNames,d])).mpr
  rintro (x|k)
  · simp [allNames]
  cases k <;> simp [allNames,h _]

omit [DecidableEq X] in
theorem display_perm (nd : (tips t').Nodup) (h : Both t') (c : Bool) (R : Tree X) :
    (names (display R c t')).Perm (tips R ++ backboneTips t') := by
  rw [names_display]
  have a := (tags_perm nd h).flatMap_right (active R c)
  have e (z : List X) : (z.map Sum.inl).flatMap (active R c) = z := by
    induction z <;> simp_all [active]
  simp only [allNames,List.flatMap_cons,e] at a
  cases c <;> simpa [active] using a

omit [DecidableEq X] in
theorem has_display (h : .inr c ∈ tips t') (R : Tree X) : ∃ s, display R c t' = some s := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (tips_ne R)
  have m : x ∈ names (display R c t') := mem_display.mpr (.inr ⟨h,hx⟩)
  cases e : display R c t' with
  | none => simp [e,names] at m
  | some s => exact ⟨_,rfl⟩

theorem enough (nd : (tips t').Nodup) (h : Both t') (off : offTagPath t')
    (len : 4 ≤ tagDistance t') : 3 ≤ (backboneTips t').length := by
  have eql := (tags_perm nd h).length_eq
  simp only [allNames,List.length_cons,List.length_map] at eql
  cases t' with
  | tip => contradiction
  | fork l r =>
    have x := tip_len l
    have y := tip_len r
    simp only [tips,List.length_append] at eql
    have pure {t : Tree (X ⊕ Bool)} (u : ∀ z ∈ tips t, ∃ x, z = .inl x) : Free t := by
      intro k z
      obtain ⟨a,p⟩ := u _ z
      contradiction
    have ⟨lnd,rnd,_⟩ := fork_nd nd
    rcases both_split h nd with ⟨a,b⟩|⟨a,b⟩|⟨k,a,b⟩
    · rw [distance_left a] at len
      have := (tag_facts lnd a).2
      omega
    · rw [distance_right a b] at len
      have := (tag_facts rnd b).2
      omega
    rcases off with i|j
    · exact (pure i k a).elim
    exact (pure j _ b).elim

end
end LinkedPattern
