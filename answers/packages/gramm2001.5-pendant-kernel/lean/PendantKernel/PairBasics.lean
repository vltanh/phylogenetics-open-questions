module
public import PendantKernel.TreeBasics
@[expose] public section
namespace PendantKernel

theorem complement_twice (q s : Finset Nat) (hs : s ⊆ q) : q\(q\s) = s := by
  ext x
  simp only [Finset.mem_sdiff]
  aesop

theorem same_pair_iff (q s : Finset Nat) (hq : q.card = 4) (hs : s.card = 2)
    (sub : s ⊆ q) (a b : Nat) (ha : a ∈ q) (hb : b ∈ q) (hab : a ≠ b) :
    (a ∈ s ↔ b ∈ s) ↔ s = {a,b} ∨ s = q\{a,b} := by
  have pairCard : ({a,b} : Finset Nat).card = 2 := by simp [hab]
  have compCard : (q\s).card = 2 := by rw [Finset.card_sdiff_of_subset sub, hq, hs]
  constructor
  · intro same
    by_cases has : a ∈ s
    · have hbs : b ∈ s := same.mp has
      have pairSub : ({a,b} : Finset Nat) ⊆ s := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨has,hbs⟩
      exact Or.inl (Finset.eq_of_subset_of_card_le pairSub (by omega)).symm
    · have hbs : b ∉ s := fun h => has (same.mpr h)
      have pairSub : ({a,b} : Finset Nat) ⊆ q\s := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_sdiff]
        exact ⟨⟨ha,has⟩,⟨hb,hbs⟩⟩
      have eqComp := Finset.eq_of_subset_of_card_le pairSub (by omega : (q\s).card ≤ ({a,b} : Finset Nat).card)
      exact Or.inr (by rw [eqComp]; exact (complement_twice q s sub).symm)
  · intro h
    rcases h with rfl | rfl <;> simp

theorem apart_iff (T : Tree) (q s : Finset Nat) : apart T q s = true ↔
    ∃ C ∈ clades T, q ∩ C = s ∨ q ∩ C = q\s := by
  simp [apart]

theorem apart_pair_clade (T : Tree) (q s : Finset Nat) (hq : q.card = 4) (hs : s.card = 2)
    (sub : s ⊆ q) (a b : Nat) (ha : a ∈ q) (hb : b ∈ q) (hab : a ≠ b)
    (same : a ∈ s ↔ b ∈ s) (C : Finset Nat) (hC : C ∈ clades T)
    (inter : q ∩ C = {a,b}) : apart T q s = true := by
  apply (apart_iff T q s).mpr
  refine ⟨C,hC,?_⟩
  rcases (same_pair_iff q s hq hs sub a b ha hb hab).mp same with heq | heq
  · exact Or.inl (inter.trans heq.symm)
  · right
    rw [heq, complement_twice q {a,b} (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨ha,hb⟩)]
    exact inter

end PendantKernel
