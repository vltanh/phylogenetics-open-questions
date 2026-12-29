module
public import CladeTriplets.Cells

@[expose] public noncomputable section

namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {I P Q A B U V : Clade n} {x y z : Fin n}

private theorem under_internal (p : P ∈ inner T) (a : x ∈ P)
    (h : parent T {x} ≠ P) : ∃ U ∈ internal T P, x ∈ U := by
  obtain ⟨i,k⟩ := mem_filter.mp p
  obtain ⟨U,u,m⟩ := child_of i a k
  refine ⟨U,mem_filter.mpr ⟨u,?_⟩,m⟩
  by_contra! e
  have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by simpa using e)
  exact h (eq.symm ▸ (child_info u).2.2)

private theorem one_budget (p : P ∈ inner T)
    (small : ¬ 1 < (internal T P).card) (f : fanAt T P x y z) :
    major (univ.filter fun t => parent T {t} = P) x y z := by
  obtain ⟨a,b,c,no⟩ := f
  have one := card_le_one.mp (le_of_not_gt small)
  have two {i j : Fin n} (u : i ∈ P) (v : j ∈ P)
      (h : ∀ U, i ∈ U → j ∈ U → major U x y z) :
      parent T {i} = P ∨ parent T {j} = P := by
    by_contra! e
    obtain ⟨U,g,s⟩ := under_internal p u e.1
    obtain ⟨V,k,t⟩ := under_internal p v e.2
    exact no ⟨U,g,h U s ((one _ k _ g) ▸ t)⟩
  have xy := two a b (fun _ i j => Or.inl ⟨i,j⟩)
  have xz := two a c (fun _ i j => Or.inr (Or.inl ⟨i,j⟩))
  have yz := two b c (fun _ i j => Or.inr (Or.inr ⟨i,j⟩))
  simp only [major,mem_filter,mem_univ,true_and]
  tauto

private theorem common_parent (p : P ∈ inner T) (q : Q ∈ inner S)
    (a : fanAt T P x y z) (b : fanAt S Q x y z) : needed T S P Q := by
  by_contra h
  unfold needed at h
  have u := one_budget p (fun c => h (Or.inl c)) a
  have v := one_budget q (fun c => h (Or.inr (Or.inl c))) b
  simp only [major,mem_filter,mem_univ,true_and] at u v
  apply h
  right
  right
  rcases u with a|a|a <;> rcases v with b|b|b <;>
    first | exact ⟨x,by tauto⟩ | exact ⟨y,by tauto⟩ | exact ⟨z,by tauto⟩

theorem fan_omission (T S : Tree n) (w : Fin n → ℚ) (P Q : Clade n)
    (p : P ∈ inner T) (q : Q ∈ inner S) (h : ¬needed T S P Q) :
    fanCell T S w P Q = 0 := by
  have zero : (fun x y z => fanAt T P x y z ∧ fanAt S Q x y z) =
      fun _ _ _ => False := by
    funext x y z
    exact eq_false (fun m => h (common_parent p q m.1 m.2))
  apply mul_left_cancel₀ (show (6:ℚ) ≠ 0 by norm_num)
  rw [← fan_volume,zero]
  simp [score,volume]

theorem fan_batch (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i = 0 ∧ j = 0) = batch T S (fanCell T S w) := by
  rw [fan_dense,batch]
  apply sum_congr rfl
  intro P p
  apply sum_congr rfl
  intro Q q
  split
  · rfl
  exact fan_omission T S w P Q p q ‹_›

private theorem single_strip (p : P ∈ inner T) (small : ¬1 < (internal T P).card)
    (u : U ∈ internal T P) (h : x ∈ parent T U \ U) : parent T {x} = P := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  rw [(child_info (mem_filter.mp u).1).2.2] at a
  by_contra e
  obtain ⟨V,v,t⟩ := under_internal p a e
  exact b ((card_le_one.mp (le_of_not_gt small) _ v _ u) ▸ t)

theorem same_omission (T S : Tree n) (w : Fin n → ℚ) (P Q : Clade n)
    (p : P ∈ inner T) (q : Q ∈ inner S) (h : ¬needed T S P Q) :
    sameCell T S w P Q = 0 := by
  unfold sameCell
  apply sum_eq_zero
  intro U u
  apply sum_eq_zero
  intro V v
  have empty : (parent T U \ U) ∩ (parent S V \ V) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x a
    obtain ⟨b,c⟩ := mem_inter.mp a
    exact h (Or.inr (Or.inr ⟨x,single_strip p (fun r => h (Or.inl r)) u b,
      single_strip q (fun r => h (Or.inr (Or.inl r))) v c⟩))
  simp [strips,empty,quantity]

theorem internal_partition {α : Type} [AddCommMonoid α] (T : Tree n) (f : Clade n → α) :
    ∑ U ∈ edges T, f U = ∑ P ∈ inner T, ∑ U ∈ internal T P, f U := by
  have maps : ∀ U ∈ edges T, parent T U ∈ inner T := by
    intro U u
    obtain ⟨node,proper,big⟩ := edge_info u
    exact mem_filter.mpr ⟨parent_node T (T.inhabited_nodes _ node) proper,
      big.trans_le (card_le_card (edge_sub u))⟩
  rw [← Finset.sum_fiberwise_of_maps_to maps f]
  apply sum_congr rfl
  intro P _
  apply sum_congr _ (fun _ _ => rfl)
  ext U
  simp only [edges,internal,children,mem_filter]
  change (_ ∧ _ ∧ 1 < U.card) ∧ _ ↔ (_ ∧ _ ∧ _) ∧ 1 < U.card
  tauto

theorem same_batch (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) = batch T S (sameCell T S w) := by
  rw [same_dense,internal_partition,batch]
  apply sum_congr rfl
  intro P p
  rw [sum_comm,internal_partition]
  apply sum_congr rfl
  intro Q q
  rw [sum_comm]
  split
  · rfl
  exact same_omission T S w P Q p q ‹_›

theorem total_mass (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun _ _ => True) = thirdWeight w univ := by
  apply mul_left_cancel₀ (show (6:ℚ) ≠ 0 by norm_num)
  rw [← ordered_third,eq_comm]
  apply score_volume
  intro a b c
  norm_num [hits,flag,inside]

theorem fan_distance (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ j) =
      thirdWeight w univ - tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) -
      tripleWeight T S w (fun i j => i = 0 ∧ j = 0) := by
  rw [← total_mass T S]
  simp only [tripleWeight,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  generalize shape T a b c = i
  generalize shape S a b c = j
  by_cases h : i = j
  · subst j
    by_cases e : i = 0 <;> simp [e]
  by_cases e : i = 0
  · subst i
    simp [h, Ne.symm h]
  simp [h,e]

theorem batch_distance (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ j) =
      thirdWeight w univ - batch T S (sameCell T S w) - batch T S (fanCell T S w) := by
  rw [fan_distance,same_batch,fan_batch]

theorem profile_counts (T S : Tree n) (w : Fin n → ℚ) :
    let A := tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j)
    let B := tripleWeight T S w (fun i j => i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j)
    let C := tripleWeight T S w (fun i j => i ≠ 0 ∧ j = 0)
    let D := tripleWeight T S w (fun i j => i = 0 ∧ j ≠ 0)
    let F := tripleWeight T S w (fun i j => i = 0 ∧ j = 0)
    C = resolved T w - A - B ∧ D = resolved S w - A - B ∧
      B = resolved T w + resolved S w - A - thirdWeight w univ + F := by
  rw [← resolved_mass T S,← resolved_mass S T,← total_mass T S]
  dsimp only
  refine ⟨?_,?_,?_⟩ <;>
    simp only [tripleWeight,← sum_add_distrib,← sum_sub_distrib] <;>
    apply sum_congr rfl <;> intro a _ <;>
    apply sum_congr rfl <;> intro b _ <;>
    apply sum_congr rfl <;> intro c _ <;>
    generalize shape T a b c = i <;>
    generalize shape S a b c = j <;>
    grind

end CladeTriplets
