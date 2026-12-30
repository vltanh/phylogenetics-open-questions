module

public import RootedEdgeSupport.Counts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


open Finset

variable {E : Type u} {F : Type v} {K : Type w} [DecidableEq K]
  {R : Finset E} {S : Finset F} {a : E → K} {b : F → K}

lemma mem_copies {x : E} {k : K} : x ∈ copies R a k ↔ x ∈ R ∧ a x = k :=
  mem_filter

lemma copies_pos {k : K} : 0 < (copies R a k).card ↔ k ∈ keys R a := by
  simp only [card_pos,Finset.Nonempty,mem_copies,keys,mem_image]

lemma unit_copies (h : Set.InjOn a R) (k : K) :
    (copies R a k).card = if k ∈ keys R a then 1 else 0 := by
  have small : (copies R a k).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,e⟩ := mem_copies.mp hx
    obtain ⟨hy,f⟩ := mem_copies.mp hy
    exact h hx hy (e.trans f.symm)
  split <;> rename_i p
  · exact Nat.le_antisymm small (copies_pos.mpr p)
  · exact Nat.eq_zero_of_not_pos (mt copies_pos.mp p)

lemma strict_overlap (hr : Set.InjOn a R) (hs : Set.InjOn b S) :
    overlap R S a b = (keys R a ∩ keys S b).card := by
  unfold overlap
  calc
    _ = ∑ k ∈ keys R a, if k ∈ keys S b then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [unit_copies hr,unit_copies hs,ite_eq_left hk]
      split <;> rfl
    _ = _ := by simp

variable [DecidableEq E] [DecidableEq F] {P : Finset (E × F)}

lemma by_key (g : goodMatching R S a b P) (k : K) :
    (copies P (fun p => a p.1) k).card ≤ min (copies R a k).card (copies S b k).card := by
  have sub : copies P (fun p => a p.1) k ⊆ P := filter_subset _ _
  refine le_min ?_ ?_
  · refine card_le_card_of_injOn Prod.fst ?_ (g.2.1.mono sub)
    intro p hp
    obtain ⟨hp,hk⟩ := mem_copies.mp hp
    exact mem_copies.mpr ⟨(mem_product.mp (g.1 hp)).1,hk⟩
  · refine card_le_card_of_injOn Prod.snd ?_ (g.2.2.1.mono sub)
    intro p hp
    obtain ⟨hp,hk⟩ := mem_copies.mp hp
    exact mem_copies.mpr ⟨(mem_product.mp (g.1 hp)).2,(g.2.2.2 p hp).symm.trans hk⟩

lemma extend_injection {A B : Type*} [DecidableEq A] {T : Finset A} {f : A → B} {e : A}
    (h : Set.InjOn f T) (avoid : ∀ x ∈ T, f x ≠ f e) :
    Set.InjOn f (↑(insert e T) : Set A) := by
  intro x hx y hy e
  rcases mem_insert.mp hx with E1|h1 <;> rcases mem_insert.mp hy with E2|h2
  · exact E1.trans E2.symm
  · exact (avoid _ h2 (e.symm.trans (congrArg f E1))).elim
  · exact (avoid _ h1 (e.trans (congrArg f E2))).elim
  · exact h h1 h2 e

lemma extend_pair (g : goodMatching R S a b P) (k : K)
    (h : (copies P (fun p => a p.1) k).card < min (copies R a k).card (copies S b k).card) :
    ∃ Q, goodMatching R S a b Q ∧ P.card < Q.card := by
  let T := copies P (fun p => a p.1) k
  obtain ⟨x,hx,bx⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_image_le (s := T) (f := Prod.fst)) (lt_min_iff.mp h).1)
  obtain ⟨y,hy,by'⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_image_le (s := T) (f := Prod.snd)) (lt_min_iff.mp h).2)
  obtain ⟨hx,ex⟩ := mem_copies.mp hx
  obtain ⟨hy,ey⟩ := mem_copies.mp hy
  have ax : ∀ p ∈ P, p.1 ≠ x := by
    intro p hp e
    exact bx (mem_image.mpr ⟨p,mem_copies.mpr ⟨hp,(congrArg a e).trans ex⟩,e⟩)
  have ay : ∀ p ∈ P, p.2 ≠ y := by
    intro p hp e
    exact by' (mem_image.mpr ⟨p,mem_copies.mpr
      ⟨hp,(g.2.2.2 p hp).trans ((congrArg b e).trans ey)⟩,e⟩)
  refine ⟨insert (x,y) P, ⟨insert_subset (mem_product.mpr ⟨hx,hy⟩) g.1,
    extend_injection g.2.1 ax,extend_injection g.2.2.1 ay,?_⟩,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact ex.trans ey.symm
    · exact g.2.2.2 p hp
  · rw [card_insert_of_notMem (fun hm => ax (x,y) hm rfl)]
    omega

lemma all_keys (g : goodMatching R S a b P) :
    (∑ k ∈ keys R a, (copies P (fun p => a p.1) k).card) = P.card := by
  unfold copies
  rw [sum_card_fiberwise_eq_card_filter]
  exact congrArg Finset.card (filter_true_of_mem (fun p hp =>
    mem_image_of_mem a (mem_product.mp (g.1 hp)).1))

theorem matching_multiplicities {E : Type u} {F : Type v} {K : Type w}
    [DecidableEq E] [DecidableEq F] [DecidableEq K]
    (R : Finset E) (S : Finset F) (a : E → K) (b : F → K) :
    (∀ P, goodMatching R S a b P → P.card ≤ overlap R S a b) ∧
    (∃ P, goodMatching R S a b P ∧ P.card = overlap R S a b) := by
  constructor
  · intro P g
    rw [← all_keys g]
    exact sum_le_sum (fun k _ => by_key g k)
  classical
  let pool := (R.product S).powerset.filter (goodMatching R S a b)
  have hp (P) : P ∈ pool ↔ goodMatching R S a b P :=
    ⟨fun e => (mem_filter.mp e).2,fun e => mem_filter.mpr ⟨mem_powerset.mpr e.1,e⟩⟩
  have empty : goodMatching R S a b ∅ := by simp [goodMatching]
  obtain ⟨P,hP,high⟩ := pool.exists_max_image Finset.card ⟨∅,(hp _).mpr empty⟩
  have g := (hp _).mp hP
  refine ⟨P,g,?_⟩
  rw [← all_keys g]
  apply sum_congr rfl
  intro k _
  refine (by_key g k).eq_or_lt.resolve_right ?_
  intro h
  obtain ⟨Q,q,l⟩ := extend_pair g k h
  exact l.not_ge (high Q ((hp Q).mpr q))

theorem matching_key_count {E : Type u} {F : Type v} {K : Type w}
    [DecidableEq E] [DecidableEq F] [DecidableEq K]
    (reference : Finset E) (sample : Finset F) (refKey : E → K) (sampleKey : F → K)
    (injectiveRef : Set.InjOn refKey (↑reference : Set E))
    (injectiveSample : Set.InjOn sampleKey (↑sample : Set F)) :
    (∀ pairs : Finset (E × F), goodMatching reference sample refKey sampleKey pairs →
      pairs.card ≤ (keys reference refKey ∩ keys sample sampleKey).card) ∧
    (∃ pairs : Finset (E × F), goodMatching reference sample refKey sampleKey pairs ∧
      pairs.card = (keys reference refKey ∩ keys sample sampleKey).card) := by
  rw [← strict_overlap injectiveRef injectiveSample]
  exact matching_multiplicities _ _ _ _

end RootedEdgeSupport
