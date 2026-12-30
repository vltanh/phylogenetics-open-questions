module

public import Bicomb.BranchRule

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical
open GroupElimination (Weights split clade RootTest Pattern leaves joint)

variable {p : Law} {W : Weights} {x c : Labels}

/-- Tests with a specified group size k and at most m surviving tips. -/
def GroupTest (p : Law) (k m : ℕ) : Prop :=
  ∀ x c : Labels, x.card ≤ m+k → c.card = k → c ⊂ x → Eliminate p x c

theorem Kernel.root_test (hk : Kernel p W) (hp : ProbabilityLaw p)
    {k m i j : ℕ} (h : GroupTest p k m) (hk' : 0 < k)
    (hi : 0 < i) (hj : 0 < j) (hij : i+j ≤ m) : RootTest W k i j := by
  obtain ⟨s,c,hd,ha,hb⟩ := fresh_sets (i+j) k
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  have hc : c.Nonempty := Finset.card_pos.mp (by omega)
  have ht (a : Labels) (hn : a.Nonempty) (hle : a ⊆ s) : Eliminate p (a ∪ c) c := by
    have hd' := Finset.disjoint_of_subset_left hle hd
    exact h _ _ (by rw [Finset.card_union_of_disjoint hd']; have := Finset.card_le_card hle; omega)
      hb (clade_proper hn hd')
  have e := HasChildren.scalar hk hp hp hk hc hd (ht s hs (Finset.Subset.refl _))
    (fun a h₁ h₂ _ => ht a h₁ h₂) hi hj ha
  rw [kernel_clade hp hk hc Finset.subset_union_right,Finset.union_sdiff_right,
    Finset.sdiff_eq_self_of_disjoint hd,ha,hb,Nat.add_comm i k,Nat.add_comm j k] at e
  unfold RootTest
  linarith

theorem Kernel.of_tests (hk : Kernel p W) (hp : ProbabilityLaw p) (hc : c.Nonempty)
    (hcx : c ⊂ x) (h : ∀ i j, 0 < i → 0 < j → i+j ≤ (x \ c).card → RootTest W c.card i j) :
    Eliminate p x c := by
  have h₁ : clade W c.card 1 = split W 1 c.card := by
    rw [clade]
    simp [show clade W c.card 0 = 1 by rw [clade],GroupElimination.split_flip W c.card]
  refine (elimination_of_joint hp hc hcx
    (GroupElimination.clade_pos W c.card (x \ c).card) ?_).2
  intro t ht
  have e := hk.factor hp hc Finset.sdiff_disjoint ht (clade W c.card) h₁ (by
    intro i j hi hj hn
    rw [Nat.add_comm i c.card,Nat.add_comm j c.card]
    exact h i j hi hj hn)
  rwa [extensionMass,Finset.sdiff_union_of_subset hcx.1] at e

theorem Kernel.test_iff (hk : Kernel p W) (hp : ProbabilityLaw p) {k m : ℕ} (hk' : 0 < k) :
    GroupTest p k m ↔ ∀ t : Pattern, leaves t ≤ m →
      joint W k t = clade W k (leaves t) * GroupElimination.mass W t := by
  constructor
  · intro h t
    induction t with
    | block n => simp [joint,GroupElimination.mass,leaves]
    | fork l r il ir =>
      intro b
      have hl := GroupElimination.leaves_pos l
      have hr := GroupElimination.leaves_pos r
      simp only [leaves] at b
      have a := hk.root_test hp h hk' hl hr b
      simp only [joint,leaves,GroupElimination.mass,il (by omega),ir (by omega)]
      unfold RootTest at a
      linear_combination (GroupElimination.mass W l * GroupElimination.mass W r) * a
  · intro h x c hn hc hcx
    apply hk.of_tests hp (Finset.card_pos.mp (by omega)) hcx
    intro i j hi hj he
    have hcard := Finset.card_sdiff_of_subset hcx.1
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [hc]
    simpa [RootTest,joint,leaves,GroupElimination.mass] using
      h (.fork (.block i) (.block j)) (by simp only [leaves]; omega)

theorem Kernel.groups_iff (hk : Kernel p W) (hp : ProbabilityLaw p) (n : ℕ) :
    GroupsThrough p n ↔ ∀ k t, 0 < k → k + leaves t ≤ n →
      joint W k t = clade W k (leaves t) * GroupElimination.mass W t := by
  constructor
  · intro h k t hk' hn
    have ht : GroupTest p k (n-k) := fun x c hx hc hp' =>
      h x c (by omega) (Finset.card_pos.mp (by omega)) hp'
    exact (hk.test_iff hp hk').mp ht t (by omega)
  · intro h x c hx hc hcx
    have h₁ := Finset.card_pos.mpr hc
    have h₂ := Finset.card_lt_card hcx
    exact (hk.test_iff hp (m := n-c.card) h₁).mpr (fun t ht => h _ _ h₁ (by omega))
      x c (by omega) rfl hcx

theorem Kernel.all (hk : Kernel p W) (hp : ProbabilityLaw p)
    (he : GroupElimination.Elimination W) : AllElimination p := by
  intro x c hc hcx
  exact (hk.groups_iff hp x.card).mpr (fun k t h _ => he k h t) x c le_rfl hc hcx

theorem Kernel.pairs_iff (hk : Kernel p W) (hp : ProbabilityLaw p) :
    PairElimination p ↔ GroupElimination.Elimination W := by
  constructor
  · intro hg
    apply (GroupElimination.pair_elimination_iff W).mp
    intro t
    exact (hk.test_iff hp (m := leaves t) (by decide : 0 < 2)).mp
      (fun x c _ hc hcx => hg x c hc hcx) t le_rfl
  · exact fun he => all_implies_pair (hk.all hp he)

end Bicomb
