module

public import TripartitionFibres.Donors
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
open Network

theorem perm_count {α ι : Type} [Fintype α] [Fintype ι] (p : ι → Equiv.Perm α)
    (hi : Function.Injective p) : Fintype.card ι ≤ (Fintype.card α).factorial := by
  classical
  simpa only [Fintype.card_perm] using Fintype.card_le_of_injective p hi

theorem fixing_count {α ι : Type} [Fintype α] [Fintype ι] (p : ι → Equiv.Perm α)
    (hi : Function.Injective p) (a : α) (hf : ∀ i, p i a = a) :
    Fintype.card ι ≤ (Fintype.card α - 1).factorial := by
  classical
  let P := fun x => x ≠ a
  have aux (i : ι) (x : α) : P (p i x) ↔ P x := by
    change p i x ≠ a ↔ x ≠ a
    exact not_congr ((show p i x = a ↔ p i x = p i a by rw [hf]).trans (p i).injective.eq_iff)
  let q := fun i => (p i).subtypePerm (aux i)
  have hq : Function.Injective q := by
    intro i j he
    apply hi
    ext x
    by_cases e : x = a
    · rw [e,hf,hf]
    · exact congrArg Subtype.val (DFunLike.congr_fun he ⟨x,e⟩)
  have hc : Fintype.card {x // P x} = Fintype.card α - 1 := by
    unfold P
    rw [Fintype.card_subtype_compl (fun x => x = a)]
    have haux : Fintype.card {x // x = a} = 1 := by
      rw [Fintype.card_subtype]
      exact card_eq_one.mpr ⟨a,by ext; simp⟩
    rw [haux]
  simpa only [hc] using perm_count q hq

theorem multiset_family_bound {n : ℕ} (hn : 2 ≤ n) {ι : Type} [Fintype ι]
    (G : ι → Network n) (h : ∀ i, (G i).treeChildBinary)
    (common : ∀ i j, (G i).multiplicity = (G j).multiplicity)
    (distinct : ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)) :
    Fintype.card ι ≤ (n - 2).factorial := by
  classical
  by_cases ha : Nonempty ι
  · let a := Classical.choice ha
    choose e he using fun i => align (h a) (h i) (common a i)
    choose p hp using fun i => (he i).assign (h a) (h i)
    have hi : Function.Injective p := by
      intro i j he'
      by_contra hn'
      exact distinct i j hn' ((he i).unique (h i) (h j) (he j) (hp i)
        (by rw [he']; exact hp j))
    have hc : Fintype.card ↥(G a).senders = (G a).senders.card := Fintype.card_coe _
    by_cases hs : n - 1 ≤ (G a).senders.card
    · obtain ⟨u,v,hb,hf⟩ := forced (h a) hn hs
      let x : ↥(G a).senders := ⟨u,mem_senders.mpr ⟨_,hb⟩⟩
      have eq (i) : p i x = x := by
        exact Subtype.ext ((he i).fixed (h a) (h i) hf hb (hp i x v hb)).symm
      apply (fixing_count p hi x eq).trans
      apply Nat.factorial_le
      have := sender_bound (h a)
      have := retic_bound (h a)
      omega
    · exact (perm_count p hi).trans (Nat.factorial_le (by omega))
  · have : IsEmpty ι := not_nonempty_iff.mp ha
    simp

theorem common_multiset_upper_bound {n m : ℕ} (hn : 2 ≤ n)
    (G : Fin m → Network n) (hG : ∀ i, (G i).treeChildBinary)
    (common : ∀ i j, (G i).multiplicity = (G j).multiplicity)
    (distinct : ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)) :
    m ≤ (n - 2).factorial := by
  simpa only [Fintype.card_fin] using multiset_family_bound hn G hG common distinct

end TripartitionFibresChallenge
