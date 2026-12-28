module

public import LinkedPattern.Tags

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X Y A : Type*} {t l r : Tree X} {q : Tree Y} {x : X}

variable [Fintype A] [Nonempty A] [DecidableEq A] {f g : X → Finset A} {u v p : A}


def Same (A : Type*) [Fintype A] [DecidableEq A] (a b : Tree X) : Prop :=
  (tips a).Perm (tips b) ∧
  ∀ g : X → Finset A, (∀ x, (g x).Nonempty) → rootValue g a = rootValue g b

omit [Nonempty A] in
theorem Same.refl (t : Tree X) : Same A t t := ⟨.refl _,fun _ _ => rfl⟩

omit [Nonempty A] in
theorem Same.trans {a b c : Tree X} (h : Same A a b) (k : Same A b c) : Same A a c :=
  ⟨h.1.trans k.1,fun g e => (h.2 g e).trans (k.2 g e)⟩

theorem swap_top (l r : Tree X) : Same A (.fork l r) (.fork r l) :=
  ⟨List.perm_append_comm,fun f _ => root_swap f l r⟩

theorem rotate (l r t : Tree X) : Same A (.fork (.fork l r) t) (.fork l (.fork r t)) :=
  ⟨by simp [tips], fun _ e => root_shift (fun x _ => e x) (fun x _ => e x) _⟩

theorem pull (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A] (m : x ∈ tips l) (r : Tree X) :
    ∃ b, Same A (.fork l r) (.fork (.tip x) b) := by
  induction l generalizing r with
  | tip y =>
    simp [tips] at m
    subst y
    exact ⟨_,Same.refl _⟩
  | fork a b ih jh =>
    simp only [tips,List.mem_append] at m
    rcases m with u|v
    · obtain ⟨t,p⟩ := ih u (.fork b r)
      exact ⟨_,(rotate a b r).trans p⟩
    obtain ⟨t,p⟩ := jh v (.fork r a)
    exact ⟨_,(rotate a b r).trans ((swap_top _ _).trans ((rotate b r a).trans p))⟩

theorem root_at_tip (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A] (m : x ∈ tips t)
    (size : 2 ≤ (tips t).length) : ∃ b, Same A t (.fork (.tip x) b) := by
  cases t with
  | tip => simp [tips] at size
  | fork l r =>
    simp only [tips,List.mem_append] at m
    rcases m with u|v
    · exact pull A u _
    obtain ⟨b,k⟩ := pull A v l
    exact ⟨_,(swap_top _ _).trans k⟩

theorem nice_shape (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A]
    (size : 4 ≤ (tips t).length) :
    ∃ (x : X) (u v w : Tree X), Same A t (.fork (.tip x) (.fork u (.fork v w))) := by
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ (tips_ne t)
  obtain ⟨b,p⟩ := root_at_tip A m (by omega)
  have h := p.1.length_eq
  cases b with
  | tip => simp [tips] at h; omega
  | fork u v =>
    cases v with
    | fork a b => exact ⟨_,_,_,_,p⟩
    | tip y =>
      cases u with
      | tip => simp [tips] at h;omega
      | fork a b =>
        refine ⟨x,.tip y,a,b,p.trans ⟨?_,?_⟩⟩
        · simp only [tips];exact (List.Perm.refl _).append List.perm_append_comm
        intro f e
        have ok (s : Tree X) : Allowed f s := fun z _ => e z
        rw [root_minimum (ok _),root_minimum (ok _),fitch_fork,fitch_fork f (.tip x),
          fitch_swap f (.fork a b) (.tip y)]

def liftTree : Tree X → Tree (X ⊕ Bool)
  | .tip x => .tip (.inl x)
  | .fork a b => .fork (liftTree a) (liftTree b)

@[simp] theorem lift_tips (t : Tree X) :
    tips (liftTree t) = (tips t).map Sum.inl := by induction t <;> simp_all [liftTree,tips]

@[simp] theorem lift_back (t : Tree X) :
    backboneTips (liftTree t) = tips t := by
  induction t with
  | tip => rfl
  | fork l r ih jh => simp [liftTree,ih,jh,tips]

@[simp] theorem lift_display (t u : Tree X) (p : Bool) :
    display u p (liftTree t) = some t := by
  induction t with
  | tip => rfl
  | fork l r ih jh => rw [liftTree,display,ih,jh];rfl

theorem lift_summary (t : Tree X) : tagSummary (liftTree t) = .absent := by
  apply Free.summary
  intro k
  simp

def seed (x : X) (u v w : Tree X) : Network X :=
  ⟨u,.fork (.tip (.inl x))
    (.fork (.tip (.inr false)) (.fork (.fork (.tip (.inr true)) (liftTree v)) (liftTree w)))⟩

theorem seed_display (x : X) (u v w : Tree X) :
    display u false (seed x u v w).backbone = some (.fork (.tip x) (.fork u (.fork v w))) := by
  simp only [seed,display,lift_display]
  rfl

theorem permFin [DecidableEq X] {s t : List X} (p : s.Perm t) : s.toFinset = t.toFinset := by
  ext z
  simpa using (p.mem_iff (a := z))

theorem seed_valid [DecidableEq X] (x : X) (u v w : Tree X) (s : Finset X)
    (nd : (x :: (tips u ++ (tips v ++ tips w))).Nodup)
    (e : (x :: (tips u ++ (tips v ++ tips w))).toFinset = s) :
    (seed x u v w).admissible s := by
  let t := (seed x u v w).backbone
  have sep : (tips t).Nodup := by
    have nz : (x :: (tips v ++ tips w)).Nodup := by
      simp only [List.nodup_cons,List.nodup_append,List.mem_append,not_or] at nd ⊢
      exact ⟨nd.1.2,nd.2.2.1⟩
    have d := nz.map (f := (Sum.inl : X → X ⊕ Bool)) Sum.inl_injective
    simp only [List.map_cons,List.map_append,List.nodup_cons] at d
    simpa [t,seed,tips,List.nodup_cons] using d
  have both : Both t := by intro k;cases k <;> simp [t,seed,tips]
  have off : offTagPath t := Or.inl (by simp [tips])
  have good : tagSummary t = .legalPair := by
    simp only [t,seed,tagSummary,lift_summary]
    rfl
  rw [(tag_facts sep both).1] at good
  have len : 4 ≤ tagDistance t := by split at good <;> first | assumption | contradiction
  refine ⟨sep,both _,both _,off,len,enough sep both off len,?_⟩
  have pm : (tips u ++ backboneTips t).Perm (x :: (tips u ++ (tips v ++ tips w))) := by
    simp only [t,seed,back_fork,lift_back]
    change (tips u ++ ([x] ++ ([] ++ (([] ++ tips v) ++ tips w)))).Perm _
    simp
  exact ⟨pm.nodup_iff.mpr nd,(permFin pm).trans e⟩

theorem tree_network [DecidableEq X] (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A]
    (size : 4 ≤ (tips t).length) (nd : (tips t).Nodup) :
    ∃ n : Network X, n.admissible (tips t).toFinset ∧
      ∀ col : X → A, displayCost n col false = rootValue (fun x => {col x}) t := by
  obtain ⟨x,u,v,w,p⟩ := nice_shape A size
  refine ⟨seed x u v w,seed_valid _ _ _ _ _ (p.1.nodup_iff.mp nd) (permFin p.1.symm),?_⟩
  intro col
  have z : (seed x u v w).recombinant = u := rfl
  rw [displayCost,z,seed_display]
  exact (p.2 _ (fun _ => singleton_nonempty _)).symm

end
end LinkedPattern
