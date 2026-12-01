import OPR.Defs

namespace OPR

namespace BTree

def bind (t : BTree α) (f : α → BTree β) : BTree β :=
  match t with
  | .leaf a => f a
  | .fork l r => .fork (bind l f) (bind r f)

/-- Equality of unordered, leaf-labelled rooted binary trees. -/
inductive Same : BTree α → BTree α → Prop where
  | leaf (a : α) : Same (.leaf a) (.leaf a)
  | fork {l r l' r'} : Same l l' → Same r r' → Same (.fork l r) (.fork l' r')
  | swap {l r l' r'} : Same l r' → Same r l' → Same (.fork l r) (.fork l' r')

namespace Same

theorem refl (t : BTree α) : Same t t := by
  induction t with
  | leaf a => exact .leaf a
  | fork l r ihl ihr => exact .fork ihl ihr

theorem symm {t u : BTree α} (h : Same t u) : Same u t := by
  induction h with
  | leaf a => exact .leaf a
  | fork _ _ ihl ihr => exact .fork ihl ihr
  | swap _ _ ihl ihr => exact .swap ihr ihl

theorem trans {t u v : BTree α} (h : Same t u) (k : Same u v) : Same t v := by
  induction h generalizing v with
  | leaf a => cases k; exact .leaf a
  | fork h₁ h₂ ih₁ ih₂ =>
    cases k with
    | fork k₁ k₂ => exact .fork (ih₁ k₁) (ih₂ k₂)
    | swap k₁ k₂ => exact .swap (ih₁ k₁) (ih₂ k₂)
  | swap h₁ h₂ ih₁ ih₂ =>
    cases k with
    | fork k₁ k₂ => exact .swap (ih₁ k₂) (ih₂ k₁)
    | swap k₁ k₂ => exact .fork (ih₁ k₂) (ih₂ k₁)

theorem map {t u : BTree α} (h : Same t u) (f : α → β) :
    Same (t.map f) (u.map f) := by
  induction h with
  | leaf a => exact .leaf (f a)
  | fork _ _ ihl ihr => exact .fork ihl ihr
  | swap _ _ ihl ihr => exact .swap ihl ihr

theorem fitch {t u : BTree Bool} (h : Same t u) : OPR.fitch t = OPR.fitch u := by
  have hc (a b : State) : combine a b = combine b a := by cases a <;> cases b <;> rfl
  induction h with
  | leaf a => rfl
  | @fork l r l' r' hl hr ihl ihr => simp only [OPR.fitch, ihl, ihr]
  | @swap l r l' r' hl hr ihl ihr =>
    simp only [OPR.fitch, ihl, ihr]
    rw [hc (OPR.fitch r').2 (OPR.fitch l').2, Nat.add_comm (OPR.fitch r').1]

end Same

theorem leaves_length_pos (t : BTree α) : 0 < t.leaves.length := by
  induction t with
  | leaf a => simp [leaves]
  | fork l r ihl ihr => simp only [leaves, List.length_append]; omega

theorem one_leaf (t : BTree α) (h : t.leaves.length = 1) :
    ∃ a, t = .leaf a := by
  cases t with
  | leaf a => exact ⟨a, rfl⟩
  | fork l r =>
    have hl := leaves_length_pos l
    have hr := leaves_length_pos r
    simp only [leaves, List.length_append] at h
    omega

theorem two_leaves (t : BTree α) (h : t.leaves.length = 2) :
    ∃ a b, t = .fork (.leaf a) (.leaf b) := by
  cases t with
  | leaf a => simp [leaves] at h
  | fork l r =>
    have hl := leaves_length_pos l
    have hr := leaves_length_pos r
    simp only [leaves, List.length_append] at h
    obtain ⟨a, rfl⟩ := one_leaf l (by omega)
    obtain ⟨b, rfl⟩ := one_leaf r (by omega)
    exact ⟨a, b, rfl⟩

theorem three_leaves (t : BTree α) (h : t.leaves.length = 3) :
    ∃ a b c, t = .fork (.leaf a) (.fork (.leaf b) (.leaf c)) ∨
      t = .fork (.fork (.leaf a) (.leaf b)) (.leaf c) := by
  cases t with
  | leaf a => simp [leaves] at h
  | fork l r =>
    have hl := leaves_length_pos l
    have hr := leaves_length_pos r
    simp only [leaves, List.length_append] at h
    by_cases h₁ : l.leaves.length = 1
    · obtain ⟨a, rfl⟩ := one_leaf l h₁
      obtain ⟨b, c, rfl⟩ := two_leaves r (by simp only [leaves, List.length_cons, List.length_nil] at h; omega)
      exact ⟨a, b, c, Or.inl rfl⟩
    · obtain ⟨a, b, rfl⟩ := two_leaves l (by omega)
      obtain ⟨c, rfl⟩ := one_leaf r (by simp only [leaves, List.length_append, List.length_cons, List.length_nil] at h; omega)
      exact ⟨a, b, c, Or.inr rfl⟩

end BTree

/-- The three incident child subtrees at a polytomy. -/
inductive Port where
  | p | q | t
  deriving DecidableEq, Repr

def graft (shape : BTree Port) (p q t : BTree α) : BTree α :=
  shape.bind (fun x => match x with | .p => p | .q => q | .t => t)

/-- The local shape is any binary tree using each child port exactly once. -/
def ValidShape (shape : BTree Port) : Prop :=
  shape.leaves.Perm [.p, .q, .t]

/-- Structural completeness: every legal three-port binary tree has one of
three resolutions, up to unordered-tree equality. -/
theorem valid_shape_classification (shape : BTree Port) (h : ValidShape shape)
    (p q t : BTree α) :
    ∃ m : Mode, BTree.Same (graft shape p q t) (resolve m p q t) := by
  have hn : shape.leaves.length = 3 := by
    have hl := h.length_eq
    simpa using hl
  obtain ⟨a, b, c, hc⟩ := BTree.three_leaves shape hn
  rcases hc with rfl | rfl
  all_goals
    simp only [ValidShape, BTree.leaves, List.singleton_append] at h
    have hd : [a, b, c].Nodup := h.nodup_iff.mpr (by decide)
    cases a <;> cases b <;> cases c <;> simp at hd
    all_goals
      simp only [graft, BTree.bind]
      first
      | exact ⟨.positive, BTree.Same.refl _⟩
      | exact ⟨.negative, BTree.Same.refl _⟩
      | exact ⟨.neutral, BTree.Same.refl _⟩
      | exact ⟨.positive, .fork (.refl _) (.swap (.refl _) (.refl _))⟩
      | exact ⟨.negative, .fork (.refl _) (.swap (.refl _) (.refl _))⟩
      | exact ⟨.neutral, .fork (.swap (.refl _) (.refl _)) (.refl _)⟩
      | exact ⟨.positive, .swap (.refl _) (.refl _)⟩
      | exact ⟨.negative, .swap (.refl _) (.refl _)⟩
      | exact ⟨.neutral, .swap (.refl _) (.refl _)⟩
      | exact ⟨.positive, .swap (.swap (.refl _) (.refl _)) (.refl _)⟩
      | exact ⟨.negative, .swap (.swap (.refl _) (.refl _)) (.refl _)⟩
      | exact ⟨.neutral, .swap (.refl _) (.swap (.refl _) (.refl _))⟩

/-- A partially resolved rooted tree. Arity three means unrooted degree four. -/
inductive Skeleton (α : Type) where
  | leaf : α → Skeleton α
  | fork : Skeleton α → Skeleton α → Skeleton α
  | triple : Skeleton α → Skeleton α → Skeleton α → Skeleton α
  deriving Repr

namespace Skeleton

/-- Complete binary refinement by arbitrary binary expansions at the
polytomies, with child order immaterial. -/
inductive Refines : Skeleton α → BTree α → Prop where
  | leaf (a) : Refines (.leaf a) (.leaf a)
  | fork {l r l' r'} : Refines l l' → Refines r r' →
      Refines (.fork l r) (.fork l' r')
  | triple {p q t p' q' t'} (shape : BTree Port) :
      ValidShape shape → Refines p p' → Refines q q' → Refines t t' →
      Refines (.triple p q t) (graft shape p' q' t')
  | same {s t u} : Refines s t → BTree.Same t u → Refines s u

end Skeleton


/-- Finite canonical local resolutions, used only after the arbitrary-shape classification. -/
inductive NormalResolution : Skeleton α → BTree α → Prop where
  | leaf (a) : NormalResolution (.leaf a) (.leaf a)
  | fork {l r l' r'} : NormalResolution l l' → NormalResolution r r' →
      NormalResolution (.fork l r) (.fork l' r')
  | triple {p q t p' q' t'} (m : Mode) :
      NormalResolution p p' → NormalResolution q q' → NormalResolution t t' →
      NormalResolution (.triple p q t) (resolve m p' q' t')

theorem graft_same (shape : BTree Port) {p q t p' q' t' : BTree α}
    (hp : BTree.Same p p') (hq : BTree.Same q q') (ht : BTree.Same t t') :
    BTree.Same (graft shape p q t) (graft shape p' q' t') := by
  induction shape with
  | leaf x => cases x <;> assumption
  | fork l r ihl ihr => exact .fork ihl ihr

/-- Every arbitrary vertex-expansion refinement has a canonical local representative. -/
theorem refinement_normalizes {s : Skeleton α} {t : BTree α}
    (h : Skeleton.Refines s t) :
    ∃ u, NormalResolution s u ∧ BTree.Same t u := by
  induction h with
  | leaf a => exact ⟨.leaf a, .leaf a, .refl _⟩
  | fork hl hr ihl ihr =>
    obtain ⟨l, hl', heql⟩ := ihl
    obtain ⟨r, hr', heqr⟩ := ihr
    exact ⟨.fork l r, .fork hl' hr', .fork heql heqr⟩
  | triple shape hs hp hq ht ihp ihq iht =>
    obtain ⟨p, hp', heqp⟩ := ihp
    obtain ⟨q, hq', heqq⟩ := ihq
    obtain ⟨t, ht', heqt⟩ := iht
    obtain ⟨m, hm⟩ := valid_shape_classification shape hs p q t
    exact ⟨resolve m p q t, .triple m hp' hq' ht',
      (graft_same shape heqp heqq heqt).trans hm⟩
  | same h hsame ih =>
    obtain ⟨u, hu, heq⟩ := ih
    exact ⟨u, hu, hsame.symm.trans heq⟩

/-- Canonical representatives really are refinements. -/
theorem normal_refines {s : Skeleton α} {t : BTree α}
    (h : NormalResolution s t) : Skeleton.Refines s t := by
  induction h with
  | leaf a => exact .leaf a
  | fork _ _ ihl ihr => exact .fork ihl ihr
  | triple m _ _ _ ihp ihq iht =>
    cases m with
    | positive =>
      exact .triple (.fork (.leaf .p) (.fork (.leaf .q) (.leaf .t)))
        (by unfold ValidShape; decide) ihp ihq iht
    | negative =>
      exact .triple (.fork (.leaf .q) (.fork (.leaf .p) (.leaf .t)))
        (by unfold ValidShape; decide) ihp ihq iht
    | neutral =>
      exact .triple (.fork (.fork (.leaf .p) (.leaf .q)) (.leaf .t))
        (by unfold ValidShape; decide) ihp ihq iht

/-- The unresolved input has two fixed cherries at every degree-four vertex. -/
def skeletonCherry (v : α) (side : Bool) : Skeleton (Taxon α) :=
  .fork (.leaf (.cherry v side false)) (.leaf (.cherry v side true))

def skeletonComb : List α → Skeleton (Taxon α)
  | [] => .leaf .right
  | v :: vs => .triple (skeletonCherry v false) (skeletonCherry v true) (skeletonComb vs)

def skeleton (vars : List α) : Skeleton (Taxon α) :=
  .fork (.leaf .left) (skeletonComb vars)

theorem comb_normal (vars : List α) (ρ : α → Mode) :
    NormalResolution (skeletonComb vars) (comb vars ρ) := by
  induction vars with
  | nil => exact .leaf _
  | cons v vs ih =>
    exact .triple (ρ v) (.fork (.leaf _) (.leaf _)) (.fork (.leaf _) (.leaf _)) ih

theorem tree_refines (vars : List α) (ρ : α → Mode) :
    Skeleton.Refines (skeleton vars) (tree vars ρ) :=
  normal_refines (.fork (.leaf _) (comb_normal vars ρ))

theorem comb_congr (vars : List α) (ρ σ : α → Mode)
    (h : ∀ v ∈ vars, ρ v = σ v) : comb vars ρ = comb vars σ := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    simp only [comb]
    rw [h v (by simp), ih (fun w hw => h w (by simp [hw]))]

theorem cherry_normal_unique {v : α} {side : Bool} {t : BTree (Taxon α)}
    (h : NormalResolution (skeletonCherry v side) t) : t = cherry v side := by
  cases h with
  | fork hl hr => cases hl; cases hr; rfl

/-- The normal-form assignment is complete for arbitrarily many distinct variables. -/
theorem comb_normal_complete [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    {t : BTree (Taxon α)} (h : NormalResolution (skeletonComb vars) t) :
    ∃ ρ : α → Mode, t = comb vars ρ := by
  induction vars generalizing t with
  | nil => cases h; exact ⟨fun _ => .neutral, rfl⟩
  | cons v vs ih =>
    simp only [List.nodup_cons] at hn
    cases h with
    | @triple _ _ _ p q tail m hp hq ht =>
      obtain ⟨ρ, rfl⟩ := ih hn.2 ht
      have ep := cherry_normal_unique hp
      have eq := cherry_normal_unique hq
      subst p
      subst q
      refine ⟨fun w => if w = v then m else ρ w, ?_⟩
      simp only [comb, ite_true]
      congr 1
      apply comb_congr
      intro w hw
      have hwv : w ≠ v := by intro hh; subst w; exact hn.1 hw
      simp [hwv]

/-- All binary refinements of the actual input skeleton are represented by modes;
the conclusion permits all orientations of the children. -/
theorem all_refinements [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    {t : BTree (Taxon α)} (h : Skeleton.Refines (skeleton vars) t) :
    ∃ ρ : α → Mode, BTree.Same t (tree vars ρ) := by
  obtain ⟨u, hu, heq⟩ := refinement_normalizes h
  cases hu with
  | fork hl hr =>
    cases hl
    obtain ⟨ρ, rfl⟩ := comb_normal_complete vars hn hr
    exact ⟨ρ, heq⟩

end OPR
