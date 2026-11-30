module

public import EQSCherry.Recovery

@[expose] public section

namespace EQSCherry
open Finset
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

private theorem separated_crossPair {q : Quartet α} {x y : α}
    (h : Separated q x y) : {x,y} ∈ crossPairs q := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  all_goals rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl
  all_goals simp [crossPairs,pair_comm]

@[simp] theorem mem_allCross (Q : List (Quartet α)) (p : Finset α) :
    p ∈ allCross Q ↔ ∃ q ∈ Q, p ∈ crossPairs q := by
  induction Q with
  | nil => simp [allCross]
  | cons q qs ih => simp [allCross,ih]; tauto

private theorem crossPairs_card_le (q : Quartet α) : (crossPairs q).card ≤ 4 := by
  have h1 := card_insert_le ({q.a,q.c} : Finset α) {{q.a,q.d},{q.b,q.c},{q.b,q.d}}
  have h2 := card_insert_le ({q.a,q.d} : Finset α) {{q.b,q.c},{q.b,q.d}}
  have h3 := card_insert_le ({q.b,q.c} : Finset α) {{q.b,q.d}}
  simp only [card_singleton] at h3
  unfold crossPairs
  omega

theorem allCross_card_le (Q : List (Quartet α)) : (allCross Q).card ≤ 4*Q.length := by
  induction Q with
  | nil => simp [allCross]
  | cons q qs ih =>
    have un := card_union_le (crossPairs q) (allCross qs)
    have four := crossPairs_card_le q
    simp only [allCross,List.length_cons]
    omega

/-- A general counting obstruction: if every noncherry is witnessed by a
separating record, four taxon-pairs per record must cover them all. -/
theorem zero_certificate_pair_bound {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)}
    (safe : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ZeroGood Q x y → {x,y} ∈ S) :
    U.card.choose 2 ≤ 4*Q.length + (cherryPairs U S).card := by
  have sub : U.powersetCard 2 \ S ⊆ allCross Q := by
    intro p hp
    obtain ⟨hpool,notS⟩ := mem_sdiff.mp hp
    obtain ⟨bound,two⟩ := mem_powersetCard.mp hpool
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
    have xu : x ∈ U := bound (by simp)
    have yu : y ∈ U := bound (by simp)
    have nz : ¬ZeroGood Q x y := fun z => notS (safe x xu y yu ne z)
    simp only [ZeroGood,not_forall,not_imp,not_not] at nz
    obtain ⟨q,hq,sep⟩ := nz
    exact (mem_allCross Q _).mpr ⟨q,hq,separated_crossPair sep⟩
  have le := (card_le_card sub).trans (allCross_card_le Q)
  have partition := card_sdiff_add_card_inter (U.powersetCard 2) S
  rw [card_powersetCard] at partition
  change _ ≤ _ + (U.powersetCard 2 ∩ S).card
  omega

/-- Distinct cherry pairs of a binary tree with at least four leaves are disjoint. -/
theorem cherry_pairs_disjoint {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : 4 ≤ U.card) :
    ((cherryPairs U S : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
  intro A hA B hB ne
  obtain ⟨poolA,aS⟩ := mem_inter.mp hA
  obtain ⟨poolB,bS⟩ := mem_inter.mp hB
  obtain ⟨_,cardA⟩ := mem_powersetCard.mp poolA
  obtain ⟨_,cardB⟩ := mem_powersetCard.mp poolB
  rcases hS.compatible A aS B bS with dis|sub|sub|un
  · exact dis
  · exact (ne (eq_of_subset_of_card_le sub (by omega))).elim
  · exact (ne (eq_of_subset_of_card_le sub (by omega)).symm).elim
  · have total := card_union_add_card_inter A B
    rw [un,cardA,cardB] at total
    have zero : (A ∩ B).card=0 := by omega
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp zero)

theorem cherry_count_bound {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : 4 ≤ U.card) :
    2*(cherryPairs U S).card ≤ U.card := by
  have sub : (cherryPairs U S).biUnion id ⊆ U := by
    intro x hx
    obtain ⟨A,hA,xa⟩ := mem_biUnion.mp hx
    exact hS.bounded A (mem_inter.mp hA).2 xa
  have card : ((cherryPairs U S).biUnion id).card = 2*(cherryPairs U S).card := by
    rw [card_biUnion (cherry_pairs_disjoint hS hn)]
    have eq : ∀ A ∈ cherryPairs U S, A.card=2 :=
      fun A hA => (mem_powersetCard.mp (mem_inter.mp hA).1).2
    simp only [id_eq]
    rw [sum_congr rfl (fun A hA => eq A hA)]
    simp [Nat.mul_comm]
  rw [← card]
  exact card_le_card sub

/-- The two counting ingredients yield the quadratic barrier
m ≥ (binom(n,2)-c(T))/4 ≥ n(n-2)/8. -/
theorem pathCover_record_bound {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 4 ≤ U.card)
    (hQ : PathCover U S Q) :
    U.card.choose 2 ≤ 4*Q.length+(cherryPairs U S).card ∧
      2*(cherryPairs U S).card ≤ U.card := by
  constructor
  · apply zero_certificate_pair_bound
    intro x hx y hy ne zero
    exact ((zeroGood_iff_cherry hS hn hQ hx hy ne).mp zero).2
  · exact cherry_count_bound hS hn

/-- The numerical form of the barrier applies to any initially safe zero-pair
criterion, without assuming path coverage. -/
theorem quadratic_record_bound {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 4 ≤ U.card)
    (safe : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ZeroGood Q x y → {x,y} ∈ S) :
    U.card*(U.card-2) ≤ 8*Q.length := by
  have one := zero_certificate_pair_bound safe
  have two := cherry_count_bound hS hn
  have twice : 2*(U.card.choose 2) = U.card*(U.card-1) := by
    rw [mul_comm 2, Nat.choose_two_right,
      Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self U.card)]
  have pred : U.card-1=U.card-2+1 := by omega
  rw [pred] at twice
  nlinarith

theorem pathCover_quadratic_bound {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 4 ≤ U.card)
    (hQ : PathCover U S Q) : U.card*(U.card-2) ≤ 8*Q.length := by
  apply quadratic_record_bound hS hn
  intro x hx y hy ne zero
  exact ((zeroGood_iff_cherry hS hn hQ hx hy ne).mp zero).2

/-- One original quartet occurrence can move only after its cluster doubles. -/
theorem doubling_charge_bound (s : ℕ → ℕ) (r n : ℕ)
    (start : 1 ≤ s 0) (step : ∀ i < r, 2*s i ≤ s (i+1))
    (finish : s r ≤ n) : 2^r ≤ n := by
  have grow : ∀ i ≤ r, 2^i ≤ s i := by
    intro i
    induction i with
    | zero => intro _; simpa using start
    | succ i ih =>
      intro hir
      have hi := ih (by omega)
      have st := step i (by omega)
      rw [pow_succ]
      nlinarith
  exact (grow r le_rfl).trans finish

/-- Sum the charges over the four original occurrences of every input record. -/
theorem amortized_move_bound (m n moves : ℕ) (hn : 0<n)
    (charges : Fin (4*m) → ℕ) (paid : moves ≤ ∑ i,charges i)
    (powers : ∀ i,2^(charges i) ≤ n) : moves ≤ 4*m*Nat.log2 n := by
  have each : ∀ i, charges i ≤ Nat.log2 n := fun i => (Nat.le_log2 (by omega)).mpr (powers i)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at sum
  exact paid.trans sum

end EQSCherry
