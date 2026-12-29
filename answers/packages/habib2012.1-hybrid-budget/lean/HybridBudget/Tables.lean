module

public import HybridBudget.Export

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {A B : Finset ℕ} {U : Table} {i j h : ℕ}

lemma Triplet.valid.subset (p : t.valid X) (s : X ⊆ Y) : t.valid Y :=
  ⟨s p.1,s p.2.1,s p.2.2.1,p.2.2.2⟩

lemma Triplet.valid.swap (p : t.valid X) : t.swap.valid X :=
  ⟨p.2.1,p.1,p.2.2.1,p.2.2.2.1.symm,p.2.2.2.2.2,p.2.2.2.2.1⟩

lemma Demands.sym (p : Demands T t) : Demands T t.swap := p.symm

lemma Demands.valid (p : Demands T t) (d : TableOn T X) : t.valid X :=
  p.elim (d t) (fun q => (d _ q).swap)

lemma demand_restrict (p : t.valid X) : Demands (restrictTable T X) t ↔ Demands T t := by
  simp [Demands,p,p.swap]

lemma Demands.from_restrict (e : Demands (restrictTable T X) t) : Demands T t :=
  (demand_restrict (e.valid (restricted T X))).mp e

lemma restr_restr (h : Y ⊆ X) (T : Table) :
    restrictTable (restrictTable T X) Y = restrictTable T Y := by
  ext t
  simp only [mem_restrict]
  exact ⟨fun x => ⟨x.1.1,x.2⟩,fun x => ⟨⟨x.1,x.2.subset h⟩,x.2⟩⟩

lemma restr_all (d : TableOn T X) : restrictTable T X = T := by
  ext t
  exact mem_restrict.trans (and_iff_left_of_imp (d t))

lemma Dense.restrict (d : Dense T X) (h : Y ⊆ X) : Dense (restrictTable T Y) Y := by
  refine ⟨restricted _ _,?_⟩
  intro t p
  obtain ⟨a,b,c,ab,ac,bc⟩ := p
  have h1 : (Triplet.mk t.left t.out t.right).valid Y := ⟨a,c,b,ac,ab,bc.symm⟩
  have h2 : (Triplet.mk t.right t.out t.left).valid Y := ⟨b,c,a,bc,ab.symm,ac.symm⟩
  rw [demand_restrict (show t.valid Y from ⟨a,b,c,ab,ac,bc⟩),demand_restrict h1,demand_restrict h2]
  exact d.2 _ (Triplet.valid.subset ⟨a,b,c,ab,ac,bc⟩ h)

lemma SNSet.restrict (d : SNSet T A) (X : Finset ℕ) : SNSet (restrictTable T X) A :=
  fun t e => d t e.from_restrict

def reduced (X A : Finset ℕ) (a : ℕ) := insert a (X \ A)
def retract (A : Finset ℕ) (a i : ℕ) := if i ∈ A then a else i

@[simp] lemma mem_reduced : i ∈ reduced X A j ↔ i = j ∨ i ∈ X ∧ i ∉ A :=
  by simp [reduced]

lemma reduced_sub (h : A ⊆ X) (a : i ∈ A) : reduced X A i ⊆ X := by
  intro z hz
  rcases mem_reduced.mp hz with rfl|t
  · exact h a
  exact t.1

lemma reduced_in (i : ℕ) (X A : Finset ℕ) : i ∈ reduced X A i :=
  mem_reduced.mpr (.inl rfl)

lemma reduced_outer (h : i ∈ X) (z : i ∉ A) : i ∈ reduced X A j :=
  mem_reduced.mpr (.inr ⟨h,z⟩)

lemma retract_mem (h : i ∈ X) : retract A j i ∈ reduced X A j := by
  by_cases t : i ∈ A <;> simp [retract,t,h]

lemma SNSet.distinct (d : SNSet T A) (a : i ∈ A) (p : Demands T t)
    (q : t.valid X) (diff : ¬ (t.left ∈ A ∧ t.right ∈ A)) :
    (t.rename (retract A i)).valid (reduced X A i) := by
  refine ⟨retract_mem q.1,retract_mem q.2.1,retract_mem q.2.2.1,?_⟩
  have helper {b c : ℕ} (bc : b ≠ c) (n : ¬ (b ∈ A ∧ c ∈ A)) :
      retract A i b ≠ retract A i c := by
    unfold retract
    split <;> split
    next l r => exact (n ⟨l,r⟩).elim
    next _ r => exact fun e => r (e ▸ a)
    next l _ => exact fun e => l (e.symm ▸ a)
    exact bc
  exact ⟨helper q.2.2.2.1 diff,
    helper q.2.2.2.2.1 (fun z => diff ⟨z.1,(d _ p).1 z⟩),
    helper q.2.2.2.2.2 (fun z => diff ⟨(d _ p).2 z,z.1⟩)⟩

lemma Dominates.rename (dom : Dominates T A i) (sn : SNSet T A) (p : Demands T t)
    (diff : ¬ (t.left ∈ A ∧ t.right ∈ A)) :
    Demands T (t.rename (retract A i)) := by
  by_cases l : t.left ∈ A
  · exact dom.2 _ p (.inl ⟨l,fun r => diff ⟨l,r⟩,fun o => diff ⟨l,(sn _ p).1 ⟨l,o⟩⟩⟩)
  by_cases r : t.right ∈ A
  · exact dom.2 _ p (.inr (.inl ⟨l,r,fun o => l ((sn _ p).2 ⟨r,o⟩)⟩))
  by_cases o : t.out ∈ A
  · exact dom.2 _ p (.inr (.inr ⟨l,r,o⟩))
  simpa [Triplet.rename,retract,l,r,o] using p

end HybridBudget
