module

public import GreedyTrace.Alignments

@[expose] public section
namespace GreedyTrace

noncomputable section

open Finset

lemma centre_of_side {R : Finset ℕ} {right : Bool} (h : (side right R).Nonempty) :
    hasCentre right R := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,side_subset right R hi,?_⟩
  rintro (_|j) _
  · right
    cases right <;> exact (mem_filter.mp hi).2
  · by_cases he : i = j
    · left
      rw [he]
    · exact .inr he

theorem frontier_centre {n k : ℕ} (hk : k + 5 ≤ n) (right : Bool) :
    hasCentre right (Ico k n) ∧ hasCentre right (side right (Ico k n)) := by
  have hb := suffix_balanced (show k ≤ n by omega)
  have hc := parity_card (Ico k n)
  rw [Nat.card_Ico] at hc
  have h : (side right (Ico k n)).Nonempty := by
    apply card_pos.mp
    cases right <;> simp only [side, Bool.false_eq_true, ↓reduceIte] <;> omega
  exact ⟨centre_of_side h, centre_of_side (by rwa [side_full (Subset.refl _)])⟩

def tailClass (n : ℕ) (right : Bool) : Finset (Fin n) :=
  univ.filter (fun i => (greedyAlignment n).singletonColumn i = n-5 + right.toNat)

lemma tail_member {n : ℕ} {i : Fin n} {right : Bool} :
    i ∈ tailClass n right ↔ n-5 ≤ i.val ∧ i.val % 2 = right.toNat := by
  unfold tailClass
  rw [mem_filter, and_iff_right (mem_univ _)]
  simp only [greedyAlignment]
  split <;> omega

lemma tail_image (n : ℕ) (right : Bool) :
    (tailClass n right).image Fin.val = side right (Ico (n-5) n) := by
  ext i
  have hm : i ∈ side right (Ico (n-5) n) ↔ (n-5 ≤ i ∧ i < n) ∧ i%2 = right.toNat := by
    cases right <;> simp [side, early, late]
  rw [hm, mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have h := tail_member.mp hj
    exact ⟨⟨h.1,j.isLt⟩,h.2⟩
  · rintro ⟨⟨hl,hr⟩,hp⟩
    exact ⟨⟨i,hr⟩, tail_member.mpr ⟨hl,hp⟩, rfl⟩

lemma tail_pair {n : ℕ} {S : Finset (Fin n)} (hs : S.card = 2) :
    (∀ i ∈ S, ∀ j ∈ S, (greedyAlignment n).singletonColumn i =
        (greedyAlignment n).singletonColumn j) ↔
      (S ⊆ tailClass n false ∨ S ⊆ tailClass n true) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨j,hj,hne⟩ := exists_mem_ne (show 1 < S.card by omega) i
    have he := h j hj i hi
    have hne' : j.val ≠ i.val := fun e => hne (Fin.ext e)
    have hl : n-5 ≤ i.val := by
      simp only [greedyAlignment] at he
      split at he <;> split at he <;> omega
    have hit (right : Bool) (hp : i.val % 2 = right.toNat) : S ⊆ tailClass n right := by
      intro t ht
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [h t ht i hi]
      exact (mem_filter.mp (tail_member.mpr ⟨hl,hp⟩)).2
    rcases (show i.val % 2 = 0 ∨ i.val % 2 = 1 by omega) with hp|hp
    · exact .inl (hit false hp)
    · exact .inr (hit true hp)
  · rintro (h|h) i hi j hj <;>
      exact (mem_filter.mp (h hi)).2.trans (mem_filter.mp (h hj)).2.symm

lemma tail_pair_score (n : ℕ) :
    pairScore (greedyAlignment n) = pairValue n (side false (Ico (n-5) n)) +
      pairValue n (side true (Ico (n-5) n)) := by
  let P := (univ : Finset (Fin n)).powersetCard 2
  let Q := fun b => (tailClass n b).powersetCard 2
  let f := fun S : Finset (Fin n) => ∀ i ∈ S, ∀ j ∈ S, (greedyAlignment n).singletonColumn i =
    (greedyAlignment n).singletonColumn j
  have hd : Disjoint (Q false) (Q true) := by
    apply disjoint_left.mpr
    intro S hs ht
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp hs
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have he := (tail_member.mp (h1 hi)).2
    have ho := (tail_member.mp ((mem_powersetCard.mp ht).1 hi)).2
    simp at he ho
    omega
  have hset : P.filter f = Q false ∪ Q true := by
    ext S
    rw [mem_filter, mem_union]
    by_cases h : S.card = 2
    · have hf : f S ↔ S ⊆ tailClass n false ∨ S ⊆ tailClass n true := tail_pair h
      simp only [P, Q, mem_powersetCard, h, subset_univ, hf, and_true, true_and]
    · simp only [P, Q, mem_powersetCard, h, and_false, false_and, or_false]
  have hs : pairScore (greedyAlignment n) = ∑ _i ∈ P.filter f, (n : ℤ) := by
    rw [sum_filter]
    rfl
  rw [hs, sum_const, nsmul_eq_mul, hset, card_union_of_disjoint hd, ← tail_image, ← tail_image]
  simp only [Q, pairValue, card_image_of_injective _ Fin.val_injective, card_powersetCard]
  push_cast
  ring

lemma tail_bonus (n : ℕ) :
    ∑ i, bonus (greedyAlignment n) i =
      sideTotal n false (side false (Ico (n-5) n)) +
      sideTotal n true (side true (Ico (n-5) n)) := by
  simp only [← tail_image, image_total, tailClass]
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val < n-5
  · have h1 : i.val ≠ n-5 := by omega
    have h2 : i.val ≠ n-5 + 1 := by omega
    have h3 : i.val ≠ n-5 + i.val % 2 := by omega
    simp [bonus, greedyAlignment, h, h1, h2, h3]
  · rcases (show i.val % 2 = 0 ∨ i.val % 2 = 1 by omega) with hp|hp <;>
      simp [bonus, greedyAlignment, h, hp]

theorem witness_score {n : ℕ} (hn : 5 ≤ n) :
    alignmentScore (greedyAlignment n) = 24 * (n : ℤ) - 10 := by
  rw [score_split, tail_pair_score, tail_bonus]
  have h := split_value (n := n) (k := n-5) (by omega) false
  rw [Bool.not_false] at h
  unfold jointValue at h
  unfold sideTotal
  linarith

theorem no_endpoint_factor (K : ℕ) :
    ∃ n : ℕ, 10 ≤ n ∧ (∃ q, EndRun n (Ico 0 n) q) ∧
      ∀ q, EndRun n (Ico 0 n) q → (K : ℤ) * q < bestValue n n := by
  obtain ⟨n,hn,⟨q,hq⟩,h⟩ := no_constant_factor K
  refine ⟨n,hn,⟨q,(greedy_to_ends hq).1 rfl⟩,?_⟩
  intro r hr
  have hg : GreedyRun n (initial n) r :=
    (exact_greedy (by omega) r).mpr (endpoints_score hr 0 (by omega) rfl)
  exact (h r (greedy_is_controlled hg)).trans_le (alignment_bound (by omega) _)

end

end GreedyTrace
