module

public import TripletMin.Components

@[expose] public section
namespace TripletMin
noncomputable section
attribute [local instance] Classical.propDecidable
open Finset PartitionIE

variable {α : Type*} [DecidableEq α] {S A B : Finset α} {R T : Profile α}

theorem entry_le {cap q : ℕ} {opt : Finset α → ℕ} (hs : 2 ≤ S.card)
    (zero : opt ∅ = 0) (hq : q ≤ cap) :
    entry R cap S opt ≤ q ↔
      ∃ K : Finset (Finset α), Split S K ∧ (∀ A ∈ K, Unsplittable R S A) ∧
        (∑ A ∈ K, fee S opt A) ≤ q := by
  let C := enumCells R S
  have h : Components R S C := enumeration R S
  have card := count_pos h.1 hs
  let F := localFamilies (r := (cells R S).card) S C
  let w := localWeights (r := (cells R S).card) S C opt
  have step (u : ℕ) :
      u ∈ algebraicCosts cap F w ↔ u ≤ cap ∧
        ∃ Q, UnorderedPartition Q ∧ 2 ≤ Q.card ∧ (∑ B ∈ Q, childCost S C opt B) = u := by
    rw [← stepCosts_eq_algebraicCosts]
    simp only [stepCosts, mem_filter, mem_range, Nat.lt_succ_iff]
    exact and_congr_right fun _ => local_plan_iff_unordered_partition S C opt h.1 card zero u
  have cost (Q : Finset (Finset (Fin (cells R S).card))) :
      ∑ A ∈ Q.image (mergeBlocks C), fee S opt A = ∑ B ∈ Q, childCost S C opt B := by
    rw [sum_image (merge_inj h.1).injOn]
    rfl
  change (insert (cap+1) (algebraicCosts cap F w)).min' _ ≤ q ↔ _
  have least (X : Finset ℕ) (hX : X.Nonempty) :
      X.min' hX ≤ q ↔ ∃ u ∈ X, u ≤ q :=
    ⟨fun le => ⟨_, min'_mem _ _, le⟩,
      fun ⟨u, hu, le⟩ => le_trans (min'_le _ _ hu) le⟩
  rw [least]
  constructor
  · rintro ⟨u, hu, he⟩
    rcases mem_insert.mp hu with rfl | hm
    · omega
    obtain ⟨_, Q, hQ, ht, hu⟩ := (step u).mp hm
    obtain ⟨sp, hc⟩ := merge_split h hQ ht
    exact ⟨_, sp, hc, by rw [cost, hu]; exact he⟩
  · rintro ⟨K, sp, hc, le⟩
    obtain ⟨Q, hQ, ht, rfl⟩ := split_lift h hs sp hc
    rw [cost] at le
    exact ⟨_, mem_insert_of_mem ((step _).mpr ⟨le.trans hq, Q, hQ, ht, rfl⟩), le⟩

theorem decision_split {cap q : ℕ} {opt : Finset α → ℕ} (hs : 2 ≤ S.card)
    (ih : ∀ A ⊂ S, A.Nonempty → ∀ b ≤ cap, opt A ≤ b ↔ decision R A b)
    (hq : q ≤ cap) (zero : opt ∅ = 0) :
    entry R cap S opt ≤ q ↔ decision R S q := by
  rw [entry_le hs zero hq]
  constructor
  · rintro ⟨K, sp, hc, le⟩
    have recurs (A : Finset α) (hA : A ∈ K) : decision R A (opt A) := by
      have bd : fee S opt A ≤ q :=
        (single_le_sum (f := fee S opt) (fun _ _ => Nat.zero_le _) hA).trans le
      have ha : opt A ≤ cap := le_trans (Nat.le_add_right _ _) (bd.trans hq)
      exact (ih A (sp.1 _ hA).2 (sp.1 _ hA).1 _ ha).mp le_rfl
    unfold decision at recurs
    choose! f hf pref count using recurs
    refine ⟨_, Tree.root hs sp hf, (root_feasible sp hf).mpr (fun A ha =>
      ⟨hc A ha, pref A ha⟩), ?_⟩
    rw [root_count sp hf]
    exact (sum_le_sum (fun A ha => Nat.add_le_add_right (count A ha) _)).trans le
  · rintro ⟨T, ht, hr, le⟩
    cases ht with
    | leaf x => simp at hs
    | @root _ K f _ sp sub =>
      have all := (root_feasible sp sub).mp hr
      refine ⟨K, sp, fun A ha => (all A ha).1, ?_⟩
      rw [root_count sp sub] at le
      refine le_trans (sum_le_sum ?_) le
      intro A ha
      have bd : fee S (fun A => (f A).card) A ≤ q :=
        (single_le_sum (f := fee S (fun A => (f A).card)) (fun _ _ => Nat.zero_le _) ha).trans le
      have ub : (f A).card ≤ cap := le_trans (Nat.le_add_right _ _) (bd.trans hq)
      exact Nat.add_le_add_right ((ih _ (sp.1 A ha).2 (sp.1 A ha).1 _ ub).mpr
        ⟨_, sub A ha, (all A ha).2, le_rfl⟩) _

theorem table_zero (R : Profile α) (cap k : ℕ) : table R cap k ∅ = 0 := by
  cases k <;> simp [table]

theorem table_correct {cap k q : ℕ} (hne : S.Nonempty) (hk : S.card ≤ k)
    (hq : q ≤ cap) :
    table R cap k S ≤ q ↔ decision R S q := by
  induction k generalizing S q with
  | zero => have := card_pos.mpr hne; omega
  | succ k ih =>
    rw [table]
    split
    next ht =>
      obtain ⟨x, hx⟩ := card_eq_one.mp (by have := card_pos.mpr hne; omega : S.card = 1)
      subst S
      refine iff_of_true (Nat.zero_le _) ⟨∅, Tree.leaf x, ?_, by simp⟩
      intro t h
      have hs := (mem_filter.mp h).2
      have hb := card_le_card hs.1
      rw [hs.2.1, card_singleton] at hb
      omega
    next ht =>
      refine decision_split (by omega) ?_ hq (table_zero _ _ _)
      intro A hA hn b hb
      have ha := card_lt_card hA
      exact ih hn (by omega) hb

theorem optimum {cap : ℕ} (hne : S.Nonempty) (hc : S.card.choose 3 ≤ cap)
    (hr : ∀ t ∈ R, IsTriple S t) :
    let v := table R cap S.card S
    (v ≤ cap ↔ ∃ T, Tree S T ∧ R ⊆ T) ∧
      (v ≤ cap → ∃ T, Tree S T ∧ R ⊆ T ∧ T.card = v ∧
        ∀ U, Tree S U → R ⊆ U → v - R.card ≤ U.card - R.card) := by
  let v := table R cap S.card S
  have he : onSet R S = R := filter_true_of_mem hr
  have lower (U : Profile α) (hu : Tree S U) (h : R ⊆ U) : v ≤ U.card :=
    (table_correct hne le_rfl ((resolution_bound hu).trans hc)).mpr
      ⟨_, hu, by rwa [he], le_rfl⟩
  have witness (hv : v ≤ cap) := (table_correct (R := R) hne le_rfl hv).mp (le_refl v)
  refine ⟨⟨fun hv => ?_, fun ⟨U, hu, h⟩ =>
    (lower U hu h).trans ((resolution_bound hu).trans hc)⟩, fun hv => ?_⟩
  · obtain ⟨U, hu, h, _⟩ := witness hv
    exact ⟨_, hu, by rwa [he] at h⟩
  · obtain ⟨T, ht, h, le⟩ := witness hv
    rw [he] at h
    exact ⟨_, ht, h, le_antisymm le (lower _ ht h), fun U hu hU =>
      Nat.sub_le_sub_right (lower _ hu hU) _⟩

end
end TripletMin
