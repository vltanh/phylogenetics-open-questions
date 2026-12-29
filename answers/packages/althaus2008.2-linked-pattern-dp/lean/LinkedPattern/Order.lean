module

public import LinkedPattern.Scores

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X Y A : Type*} {t l r : Tree X} {q : Tree Y} {x : X}

variable {l' r' t' : Tree (X ⊕ Bool)} {c : Bool} {R : Tree X} {N : Network X}


variable [DecidableEq A]

def Orient (A : Type*) [DecidableEq A] (a b : Tree X) : Prop :=
  (tips a).Perm (tips b) ∧ ∀ f : X → Finset A, fitch f a = fitch f b

theorem Orient.refl (t : Tree X) : Orient A t t := ⟨.refl _,fun _ => rfl⟩

theorem Orient.join {a b : Tree X} (u : Orient A l a) (v : Orient A r b) :
    Orient A (.fork l r) (.fork a b) :=
  ⟨u.1.append v.1,fun f => by rw [fitch_fork,u.2 f,v.2 f];rfl⟩

theorem Orient.flip {a b : Tree X} (u : Orient A (.fork a b) t) :
    Orient A (.fork b a) t :=
  ⟨List.perm_append_comm.trans u.1,fun f => (fitch_swap _ _ _).trans (u.2 f)⟩

theorem extreme (A : Type*) [DecidableEq A] (m : x ∈ tips t) :
    (∃ b tail, Orient A t b ∧ tips b = x :: tail) ∧
    (∃ b rest, Orient A t b ∧ tips b = rest ++ [x]) := by
  induction t with
  | tip z =>
    simp [tips] at m
    subst z
    exact ⟨⟨_,[],Orient.refl _,rfl⟩,⟨_,[],Orient.refl _,rfl⟩⟩
  | fork a b ih jh =>
    rw [tips,List.mem_append] at m
    rcases m with u|v
    · obtain ⟨⟨l,h,o,z⟩,⟨r,k,p,y⟩⟩ := ih u
      exact ⟨⟨_,h ++ tips b,o.join (.refl _),by simp [tips,z]⟩,
        ⟨_,tips b ++ k,((Orient.refl _).join p).flip,by simp [tips,y]⟩⟩
    obtain ⟨⟨l,h,o,z⟩,⟨r,k,p,y⟩⟩ := jh v
    exact ⟨⟨_,h ++ tips a,(o.join (.refl _)).flip,by simp [tips,z]⟩,
      ⟨_,tips a ++ k,(Orient.refl _).join p,by simp [tips,y]⟩⟩

def Adjacent (t : Tree (X ⊕ Bool)) :=
  ∃ l r k, tips t = l ++ .inr k :: .inr (!k) :: r

theorem together (A : Type*) [DecidableEq A] (nd : (tips t').Nodup) (h : Both t') :
    ∃ b, Orient A t' b ∧ Adjacent b := by
  induction t' with
  | tip z => exact (no_pair z h).elim
  | fork a b ih jh =>
    rcases both_split h nd with ⟨u,_⟩|⟨_,v⟩|⟨k,u,v⟩
    · obtain ⟨s,o,l,r,k,z⟩ := ih (fork_nd nd).1 u
      exact ⟨_,o.join (.refl _),l,r ++ tips b,k,by simp [tips,z]⟩
    · obtain ⟨s,o,l,r,k,z⟩ := jh (fork_nd nd).2.1 v
      exact ⟨_,(Orient.refl _).join o,tips a ++ l,r,k,by simp [tips,z]⟩
    obtain ⟨l,e,p,m⟩ := (extreme A u).2
    obtain ⟨r,f,q,n⟩ := (extreme A v).1
    exact ⟨_,p.join q,e,f,k,by simp [tips,m,n]⟩

theorem active_equal {z : List (X ⊕ Bool)} (n : ∀ k, .inr k ∉ z) (R : Tree X) :
    z.flatMap (active R false) = z.flatMap (active R true) := by
  induction z with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl y => simp [active,ih (fun k m => n k (List.mem_cons_of_mem _ m))]
    | inr k => exact (n k List.mem_cons_self).elim

theorem adjacent_same (nd : (tips t').Nodup) (a : Adjacent t') (R : Tree X) :
    names (display R false t') = names (display R true t') := by
  obtain ⟨l,r,k,e⟩ := a
  rw [e,List.nodup_append,List.nodup_cons,List.nodup_cons] at nd
  have nl : ∀ k, .inr k ∉ l := by
    intro c m
    apply nd.2.2 _ m (.inr c) _ rfl
    cases c <;> cases k <;> simp
  have nr : ∀ k, .inr k ∉ r := by
    intro c m
    by_cases h : c = k
    · subst c;exact nd.2.1.1 (List.mem_cons_of_mem _ m)
    have u : c = !k := by cases c <;> cases k <;> trivial
    exact nd.2.1.2.1 (u ▸ m)
  simp only [names_display,e,List.flatMap_append,List.flatMap_cons,active_equal nl R,
    active_equal nr R]
  cases k <;> simp [active]

def walk (col : X → A) (a : A) : List X → A → ℕ
  | [], b => costChange a b
  | x :: xs, b => costChange a (col x) + walk col (col x) xs b

def lap (col : X → A) : List X → ℕ
  | [] => 0
  | x :: xs => walk col (col x) xs (col x)

theorem walk_via (col : X → A) (x y z : A) (s t : List X) :
    walk col x (s ++ t) z ≤ walk col x s y + walk col y t z := by
  induction s generalizing x with
  | nil =>
    have tri (q : A) : costChange x q ≤ costChange x y + costChange y q := by
      unfold costChange
      split_ifs <;> grind
    cases t with
    | nil => exact tri z
    | cons u w => simp only [List.nil_append,walk];have := tri (col u);omega
  | cons u w ih =>
    simp only [List.cons_append,walk]
    have := ih (col u)
    omega

theorem lap_walk (col : X → A) (s : List X) (z : A) :
    lap col s ≤ walk col z s z := by
  cases s with
  | nil => simp [lap]
  | cons x xs =>
    have e := walk_via col (col x) z (col x) xs []
    simp only [List.append_nil,walk] at e
    rw [lap,walk,add_comm]
    exact e

variable [Fintype A] [Nonempty A]

theorem walk_edge (col : X → A) (t : Tree X) (p : A) :
    walk col p (tips t) p ≤ 2 * edgeValue (fun x => {col x}) t p := by
  induction t generalizing p with
  | tip x =>
    simp [tips,walk,costChange,edgeValue,eq_comm]
    split <;> omega
  | fork l r ih jh =>
    obtain ⟨a,e⟩ := edge_choice (fun x => {col x}) l r p
    have c := walk_via col a a a (tips l) (tips r)
    have d := walk_via col p a p [] (tips l ++ tips r)
    have w := walk_via col a a p (tips l ++ tips r) []
    simp only [List.nil_append,List.append_nil,walk] at d w
    rw [show costChange a p = costChange p a by simp [costChange,eq_comm]] at w
    rw [tips]
    have := ih a
    have := jh a
    omega

theorem lap_tree (col : X → A) (t : Tree X) :
    lap col (tips t) ≤ 2 * rootValue (fun x => {col x}) t := by
  obtain ⟨a,e⟩ := free_root (singleton_ok col t)
  rw [e]
  exact (lap_walk col _ a).trans (walk_edge col _ _)

variable [DecidableEq X]

theorem orient_cost (nd : (tips t').Nodup) (h : Both t') (o : Orient A t' l')
    (R : Tree X) (col : X → A) (k : Bool) :
    displayCost ⟨R,t'⟩ col k = displayCost ⟨R,l'⟩ col k := by
  rw [display_site R k col t' nd (h k),display_site R k col l' (o.1.nodup_iff.mp nd)
    (o.1.mem_iff.mp (h k))]
  simp only [taggedSite,root_minimum (augmented_ok col R k _)]
  rw [o.2]

theorem common_order {T : Finset X} (h : N.admissible T)
    (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A] :
    ∃ s : List X, s.Nodup ∧ s.toFinset = T ∧
      ∀ (col : X → A) (k : Bool), lap col s ≤ 2 * displayCost N col k := by
  rcases N with ⟨R,b⟩
  obtain ⟨w,o,a⟩ := together A h.1 h.tags
  have nd := o.1.nodup_iff.mp h.1
  have both : Both w := fun k => o.1.mem_iff.mp (h.tags k)
  have pm : (names (display R false w)).Perm (tips R ++ backboneTips b) :=
    (display_perm nd both false R).trans ((List.Perm.refl _).append (o.1.symm.filterMap _))
  refine ⟨_,pm.nodup_iff.mpr h.2.2.2.2.2.2.1,(permFin pm).trans h.2.2.2.2.2.2.2,
    fun col k => ?_⟩
  have e : names (display R false w) = names (display R k w) := by
    cases k
    · rfl
    exact adjacent_same nd a R
  obtain ⟨t,z⟩ := has_display (both k) R
  rw [e,z,names,orient_cost h.1 h.tags o]
  simp only [displayCost,z]
  exact lap_tree col t

end
end LinkedPattern
