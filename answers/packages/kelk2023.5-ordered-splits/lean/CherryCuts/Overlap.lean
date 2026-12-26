module
public import CherryCuts.Fork
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CherryCuts
open Finset
open scoped Classical

variable {L : Type*}

theorem heavy (f : Ticket) (h : 4 < total f) :
    (∀ i, ∃ j, f i j = true) ∧ (∃ i, f i 2 = true) ∧
    ∀ i, f i 0 = false → f (!i) 0 = true ∧ f (!i) 2 = true := by
  unfold total at h
  have ht (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide
  have a := ht (f false 0)
  have b := ht (f false 1)
  have c := ht (f false 2)
  have d := ht (f true 0)
  have e := ht (f true 1)
  have g := ht (f true 2)
  refine ⟨?_,?_,?_⟩
  · intro i
    by_contra! bad
    have z := bad 0
    have w := bad 1
    cases i <;> simp_all [Bool.toNat] <;> omega
  · by_contra! bad
    simp at bad
    rw [bad.1,bad.2] at h
    simp at h
    omega
  · intro i
    cases i <;> simp only [Bool.not_false,Bool.not_true] <;> intro eq <;>
      constructor <;> by_contra! n <;> simp at n <;> rw [eq,n] at h <;> simp at h <;> omega

theorem detached (D : Overlap L) (cov : D.far ⊆ D.group false ∪ D.group true)
    (i : Bool) (h : ∃ j, D.pay i j = true) : D.C (D.group i ∩ D.far) := by
  obtain ⟨j,hj⟩ := h
  refine pendant D.C _ (D.group (!i)) D.far D.branch (D.meet i).1
    (D.separate i j hj) D.edge inter_subset_right ?_ (D.meet (!i)).2
  intro x hx
  have m : x ∈ D.group i ∪ D.group (!i) := by
    cases i
    · exact cov hx
    · simp only [Bool.not_true, union_comm (D.group true)]; exact cov hx
  rcases mem_union.mp m with left|right
  · exact mem_union_left _ (mem_inter.mpr ⟨left,hx⟩)
  · exact mem_union_right _ right

theorem paid (D : Overlap L) : total D.pay ≤ 4 := by
  by_contra! h
  obtain ⟨both,⟨j,hj⟩,rest⟩ := heavy D.pay h
  have cov := D.cover j hj
  have bound (i : Bool) : (D.group i ∩ D.far).card ≤ 1 := by
    have cl := detached D cov i (both i)
    by_contra! big
    have miss : D.pay i 0 = false := by
      by_contra! z
      simp at z
      exact big.not_ge (D.reduced i cl (D.oriented i z))
    obtain ⟨u,v⟩ := rest i miss
    cases (v.symm.trans (D.cache i (D.breaks i cl big) u))
  have le : D.far ⊆ (D.group false ∩ D.far) ∪ (D.group true ∩ D.far) := by
    intro x hx
    rcases mem_union.mp (cov hx) with u|u
    · exact mem_union_left _ (mem_inter.mpr ⟨u,hx⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨u,hx⟩)
  have z := (card_le_card le).trans (card_union_le _ _)
  exact D.deep.not_ge (z.trans (Nat.add_le_add (bound false) (bound true)))

end CherryCuts
