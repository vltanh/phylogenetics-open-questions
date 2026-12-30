module

public import LocusQuartets.SpeciesDraw

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open CountLaw (Size)

variable {α : Type*}

namespace Cut

variable {u v : Cut α} (A : Finset α) (n : ℕ)

theorem join_empty (h : u.arity + v.arity = 0) : join A n u v = empty n := by
  cases u <;> cases v <;> simp [arity,join] at *

theorem join_single (h : u.arity + v.arity = 1) : join A n u v = single (n-1) := by
  cases u <;> cases v <;> simp [arity,join] at *

theorem join_many (h : 2 ≤ u.arity + v.arity) : join A n u v = join A 1 u v := by
  cases u <;> cases v <;> simp [arity,join] at *

end Cut

variable [DecidableEq α]

/-- The marked process reads a count only at the top of an arriving
subtree. -/
def Counts.atTop (U : Finset α) (i : Size U.card) : Counts α where
  read S := if S = U then i.val else S.card
  lower S h := by split; exact i.property.1; exact Finset.card_pos.mpr h
  upper S := by split; subst S; exact i.property.2; exact le_rfl

/-- Combine disjoint tables of arrivals from the two sides. -/
def Counts.overlay (U : Finset α) (a b : Counts α) : Counts α where
  read S := if S ⊆ U then a.read S else b.read S
  lower S h := by split; exact a.lower S h; exact b.lower S h
  upper S := by split; exact a.upper S; exact b.upper S

namespace Tree

variable {t l r : Tree α} {e f : Population} {M : Finset α}

theorem project_congr {a b : Counts α}
    (h : ∀ S, S.Nonempty → S ⊆ t.tips → a.read S = b.read S) :
    t.project a M = t.project b M := by
  induction t with
  | leaf => rfl
  | fork l e r f ih jh =>
    rw [project,project,h _ (fork l e r f).tips_nonempty (Finset.Subset.refl _)]
    rw [ih (fun S hs hS => h _ hs (hS.trans Finset.subset_union_left)),
      jh (fun S hs hS => h _ hs (hS.trans Finset.subset_union_right))]

theorem project_empty (hv : t.Valid) (h : t.count M = 0) (ν : Counts α) :
    t.project ν M = .empty (ν.read t.tips) := by
  cases t with
  | leaf a =>
    have ha : a ∉ M := by
      intro h'
      simp [count,marks,tips,h'] at h
    have h₁ := ν.lower _ (leaf a).tips_nonempty
    have h₂ := ν.upper (leaf a).tips
    rw [tips,Finset.card_singleton] at h₂
    rw [tips] at h₁
    simp [project,ha,tips,le_antisymm h₂ h₁]
  | fork l e r f =>
    obtain ⟨hl,hr,hd⟩ := hv
    rw [count_fork hd] at h
    rw [project]
    apply Cut.join_empty
    rw [Cut.step_arity,Cut.step_arity,project_arity ν hl (by omega),project_arity ν hr (by omega)]
    exact h

theorem project_single (hv : t.Valid) (h : t.count M = 1) (ν : Counts α) :
    t.project ν M = .single (ν.read t.tips - 1) := by
  cases t with
  | leaf a =>
    have ha : a ∈ M := by
      by_contra h'
      simp [count,marks,tips,Finset.singleton_inter_of_notMem h'] at h
    have h₁ := ν.lower _ (leaf a).tips_nonempty
    have h₂ := ν.upper (leaf a).tips
    rw [tips,Finset.card_singleton] at h₂
    rw [tips] at h₁
    simp [project,ha,tips,le_antisymm h₂ h₁]
  | fork l e r f =>
    obtain ⟨hl,hr,hd⟩ := hv
    rw [count_fork hd] at h
    rw [project]
    apply Cut.join_single
    rw [Cut.step_arity,Cut.step_arity,project_arity ν hl (by omega),project_arity ν hr (by omega)]
    exact h

/-- Choose the two children independently. The assigned counts affect
the projection only through the child's own table. -/
theorem project_overlay (h : (fork l e r f).Valid) (hm : 2 ≤ (fork l e r f).count M)
    (hu : (fork l e r f).count M ≤ 4) (a b : Counts α) :
    (fork l e r f).project (Counts.overlay l.tips a b) M =
      Cut.join ((fork l e r f).marks M) 1
        ((l.project a M).step ⟨0,e.units⟩) ((r.project b M).step ⟨0,f.units⟩) := by
  obtain ⟨hl,hr,hd⟩ := h
  rw [count_fork hd] at hm hu
  have h₁ : l.project (Counts.overlay l.tips a b) M = l.project a M := by
    apply project_congr
    intro S _ hs
    simp [Counts.overlay,hs]
  have h₂ : r.project (Counts.overlay l.tips a b) M = r.project b M := by
    apply project_congr
    intro S hs hS
    have hn : ¬ S ⊆ l.tips := by
      obtain ⟨x,hx⟩ := hs
      exact fun h => Finset.disjoint_left.mp hd (h hx) (hS hx)
    simp [Counts.overlay,hn]
  rw [project,h₁,h₂]
  apply Cut.join_many
  rw [Cut.step_arity,Cut.step_arity,project_arity a hl (by omega),project_arity b hr (by omega)]
  exact hm

def joinedSize (hd : Disjoint l.tips r.tips)
    (i : Size l.tips.card) (j : Size r.tips.card) : Size (fork l e r f).tips.card :=
  ⟨i.val + j.val,i.property.1.trans (Nat.le_add_right _ _),
    by rw [card_fork hd]; exact add_le_add i.property.2 j.property.2⟩

/-- Run the independent ordinary coalescents in the child populations,
then run the parent population up to its own upper endpoint. -/
def neutral : (t : Tree α) → t.Valid → Population → Draw (Size t.tips.card)
  | leaf a, _, _ => Draw.point ⟨1,le_rfl,by simp [tips]⟩
  | fork l e r f, hv, g =>
      (neutral l hv.1 e).bind fun i =>
        (neutral r hv.2.1 f).bind fun j =>
          CountLaw.through g (joinedSize hv.2.2 i j)

theorem neutral_equation (h : (fork l e r f).Valid) (g : Population)
    (F : Kingman.Bounded.Test) (hF : Kingman.Bounded.Probability F) :
    ((fork l e r f).neutral h g).mean (fun i => F i.val) =
      (l.neutral h.1 e).mean (fun i =>
        (r.neutral h.2.1 f).mean (fun j =>
          Kingman.Bounded.evolve ⟨max (fork l e r f).tips.card 2,le_max_right _ _⟩
            g.units F (i.val + j.val))) := by
  rw [neutral,Draw.mean_bind]
  apply Draw.mean_congr
  intro i
  rw [Draw.mean_bind]
  apply Draw.mean_congr
  intro j
  exact CountLaw.through_law _ _ F hF

/-- Stop at a maximal subtree containing zero or one mark. For larger
marked sets the active process itself runs the population on the edge. -/
def boundary (t : Tree α) (hv : t.Valid) (M : Finset α) (e : Population)
    (inside : Draw (Counts α)) : Draw (Counts α) :=
  if t.count M ≤ 1 then (t.neutral hv e).map (Counts.atTop t.tips) else inside

/-- Random table of all arrival counts needed by the marked process. -/
def inputs (M : Finset α) : (t : Tree α) → t.Valid → Draw (Counts α)
  | leaf _, _ => Draw.point (.separate α)
  | fork l e r f, h =>
      (l.boundary h.1 M e (inputs M l h.1)).bind fun a =>
        (r.boundary h.2.1 M f (inputs M r h.2.1)).map (Counts.overlay l.tips a)

theorem boundary_law (hv : t.Valid) (hm : t.count M ≤ 1) (e : Population)
    (inside : Draw (Counts α)) (F : Cut α → ℝ) :
    (t.boundary hv M e inside).mean (fun a => F ((t.project a M).step ⟨0,e.units⟩)) =
      (t.neutral hv e).mean (fun i => F (if t.count M = 0 then .empty i.val
        else .single (i.val-1))) := by
  simp only [boundary,hm,↓reduceIte,Draw.mean_map]
  apply Draw.mean_congr
  intro i
  by_cases hz : t.count M = 0
  · rw [project_empty hv hz]
    simp [hz,Counts.atTop,Cut.step]
  · rw [project_single hv (by omega)]
    simp [hz,Counts.atTop,Cut.step]

theorem inputs_equation (h : (fork l e r f).Valid) (hm : 2 ≤ (fork l e r f).count M)
    (hu : (fork l e r f).count M ≤ 4) (F : Cut α → ℝ) :
    ((fork l e r f).inputs M h).mean (fun ν => F ((fork l e r f).project ν M)) =
      (l.boundary h.1 M e (l.inputs M h.1)).mean (fun a =>
        (r.boundary h.2.1 M f (r.inputs M h.2.1)).mean (fun b =>
          F (Cut.join ((fork l e r f).marks M) 1
            ((l.project a M).step ⟨0,e.units⟩) ((r.project b M).step ⟨0,f.units⟩)))) := by
  rw [inputs,Draw.mean_bind]
  apply Draw.mean_congr
  intro a
  rw [Draw.mean_map]
  apply Draw.mean_congr
  intro b
  rw [project_overlay h hm hu]

end Tree
end LocusQuartets.Species
