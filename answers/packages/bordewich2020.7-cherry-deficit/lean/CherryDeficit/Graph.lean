module
public import CherryDeficit.Lineage
@[expose] public noncomputable section
namespace CherryDeficit
open Finset CherryDeficit.Tree

variable {X : Finset ℕ} {A : Finset Edge} {N : Network} {u v w : ℕ} {t s : Tree}

@[simp] theorem in_before : u ∈ before A v ↔ (u,v) ∈ A := by simp [before]
@[simp] theorem in_after : v ∈ after A u ↔ (u,v) ∈ A := by simp [after]

theorem TreeChild.degrees (h : TreeChild X N) (m : v ∈ N.verts) :
    if v = N.root then ((before N.arcs v).card, (after N.arcs v).card) = (0,2)
    else if v ∈ X then ((before N.arcs v).card, (after N.arcs v).card) = (1,0)
    else ((before N.arcs v).card, (after N.arcs v).card) = (1,2) ∨
      ((before N.arcs v).card, (after N.arcs v).card) = (2,1) := h.2.2.2.2.2.1 v m

theorem TreeChild.arcs (h : TreeChild X N) (e : (u,v) ∈ N.arcs) : u ∈ N.verts ∧ v ∈ N.verts :=
  h.2.2.2.1 _ e

theorem TreeChild.root_in (h : TreeChild X N) : before N.arcs N.root = ∅ := by
  have := h.degrees h.2.1
  simp at this; exact this.1

theorem TreeChild.nonroot (h : TreeChild X N) (e : (u,v) ∈ N.arcs) : v ≠ N.root := by
  rintro rfl
  exact notMem_empty _ (h.root_in ▸ in_before.mpr e)

theorem TreeChild.terminal (h : TreeChild X N) (m : v ∈ X) : after N.arcs v = ∅ := by
  have d := h.degrees (h.1 m)
  have e : v ≠ N.root := fun e => h.2.2.1 (e ▸ m)
  simp [e,m] at d;exact d.2

theorem retained_arc (h : TreeChild X N) (sw : Switching N A)
    (e : (u,v) ∈ N.arcs) (one : (before N.arcs v).card = 1) : (u,v) ∈ A := by
  have sub : before A v ⊆ before N.arcs v := fun _ p => in_before.mpr (sw.1 (in_before.mp p))
  have eq := eq_of_subset_of_card_le sub (by rw [one,sw.2 v (h.arcs e).2 (h.nonroot e)])
  exact in_before.mp (eq.symm ▸ in_before.mpr e)

theorem Reads.unique (a : Reads X A v t) (b : Reads X A v s) : Iso t s := by
  induction a generalizing s with
  | leaf x _ p =>
    cases b with
    | leaf => exact .leaf _
    | unary q _ => simp [p] at q
    | fork _ q _ _ => exact (insert_ne_empty _ _ (q.symm.trans p)).elim
  | @unary v w t p a ih =>
    cases b with
    | leaf _ _ q => exact (singleton_ne_empty _ (p.symm.trans q)).elim
    | unary q b =>
      have := singleton_inj.mp (p.symm.trans q)
      subst w; exact ih b
    | @fork _ i j _ _ ne q _ _ =>
      have x : i = w := mem_singleton.mp (p ▸ q.symm ▸ mem_insert_self ..)
      have y : j = w := mem_singleton.mp (p ▸ q.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      exact (ne (x.trans y.symm)).elim
  | @fork v w z t u ne p _ _ ih ij =>
    cases b with
    | leaf _ _ q => exact (insert_ne_empty _ _ (p.symm.trans q)).elim
    | @unary _ i _ q _ =>
      have x : w = i := mem_singleton.mp (q ▸ p.symm ▸ mem_insert_self ..)
      have y : z = i := mem_singleton.mp (q ▸ p.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      exact (ne (x.trans y.symm)).elim
    | @fork _ i j _ _ neq q a b =>
      have x : i ∈ ({w,z} : Finset ℕ) := p ▸ q.symm ▸ mem_insert_self ..
      have y : j ∈ ({w,z} : Finset ℕ) := p ▸ q.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert,mem_singleton] at x y
      rcases x with rfl|rfl <;> rcases y with e|e
      · exact (neq e.symm).elim
      · subst j;exact .fork (ih a) (ij b)
      · subst j;exact .swap (ih b) (ij a)
      exact (neq e.symm).elim

theorem Iso.permutation (h : Iso t s) : (labels t).Perm (labels s) := by
  induction h with
  | leaf => exact List.Perm.refl _
  | fork _ _ a b => exact a.append b
  | swap _ _ a b => exact (a.append b).trans List.perm_append_comm

theorem readings (h : TreeChild X N) (sw : Switching N A) :
    ∀ v ∈ N.verts, ∃ t, Reads X A v t := by
  obtain ⟨r,ord⟩ := h.2.2.2.2.1
  intro v
  induction v using (measure (fun u => N.verts.sup r - r u)).wf.induction with
  | h v ih =>
    intro m
    have sub : after A v ⊆ after N.arcs v := fun _ p => in_after.mpr (sw.1 (in_after.mp p))
    have go (w) (g : w ∈ after A v) : ∃ t, Reads X A w t := by
      have e := in_after.mp (sub g)
      have k := (h.arcs e).2
      apply ih w _ k
      change N.verts.sup r - r w < N.verts.sup r - r v
      have l : r v < r w := ord _ e
      have := le_sup (f:=r) k
      omega
    by_cases e : v ∈ X
    · exact ⟨_,.leaf _ e (subset_empty.mp ((h.terminal e) ▸ sub))⟩
    obtain ⟨w,p,q⟩ := h.2.2.2.2.2.2 v m e
    have pos := card_pos.mpr (show (after A v).Nonempty from
      ⟨w,in_after.mpr (retained_arc h sw (in_after.mp p) q)⟩)
    have ub : (after N.arcs v).card ≤ 2 := by
      have := h.degrees m
      split_ifs at this <;> simp_all
      omega
    have := (card_le_card sub).trans ub
    rcases (show (after A v).card = 1 ∨ (after A v).card = 2 by omega) with a|a
    · obtain ⟨y,s⟩ := card_eq_one.mp a
      obtain ⟨_,u⟩ := go y (by simp [s])
      exact ⟨_,.unary s u⟩
    obtain ⟨i,j,ne,s⟩ := card_eq_two.mp a
    obtain ⟨_,u⟩ := go i (by simp [s])
    obtain ⟨_,z⟩ := go j (by simp [s])
    exact ⟨_,.fork ne s u z⟩

end CherryDeficit
