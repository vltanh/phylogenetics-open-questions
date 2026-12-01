import Mathlib

namespace MultistateRecoveryChallenge

open Finset

noncomputable section

def support {X A : Type*} [Fintype X] [DecidableEq A] (word : X → A) : Finset A :=
  univ.image word

def smallWords (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A]
    (cutoff : ℕ) : Finset (X → A) := by
  classical
  exact univ.filter fun word => (support word).card ≤ cutoff

def covers (A : Type*) [Fintype A] [DecidableEq A] (cutoff : ℕ) : Finset (Finset A) :=
  univ.powersetCard cutoff

def allowedWords (X : Type*) [Fintype X] {A : Type*} [DecidableEq A]
    (board : Finset A) : Finset (X → A) := by
  classical
  exact Fintype.piFinset fun _ => board

def exactSupportWords (X : Type*) [Fintype X] {A : Type*} [Fintype A]
    [DecidableEq A] (board : Finset A) : Finset (X → A) := by
  classical
  exact univ.filter fun word => support word = board

abbrev Character (X : Type*) (r : ℕ) := X → Fin r

def pairWord {X : Type*} {r : ℕ} (f g : Character X r) : X → Fin r × Fin r :=
  fun x => (f x, g x)

def SparsePair {X : Type*} [Fintype X] {r : ℕ} (f g : Character X r) : Prop :=
  (support (pairWord f g)).card ≤ 2 * r - 1

def row (r : ℕ) (board : Finset (Fin r × Fin r)) (i : Fin r) : Finset (Fin r) :=
  univ.filter fun j => (i, j) ∈ board

def classSize {X : Type*} [Fintype X] {r : ℕ} (f : Character X r) (i : Fin r) : ℕ := by
  classical
  exact (univ.filter fun x => f x = i).card

def fixedAllowed {X : Type*} [Fintype X] {r : ℕ} (f : Character X r)
    (board : Finset (Fin r × Fin r)) : Finset (Character X r) := by
  classical
  exact Fintype.piFinset fun x => row r board (f x)

def fixedSmall {X : Type*} [Fintype X] {r : ℕ} (f : Character X r) :
    Finset (Character X r) := by
  classical
  exact univ.filter (SparsePair f)

def coverConstant (r : ℕ) : ℕ := (r * r).choose (2 * r - 1)

def pairBound (r n : ℕ) : ℝ :=
  (coverConstant r : ℝ) * ((2 * r - 1 : ℕ) / (r * r : ℝ)) ^ n

def anchorBound (r m : ℕ) : ℝ :=
  (coverConstant r : ℝ) * ((2 : ℝ) ^ (r - 1) / (r : ℝ) ^ r) ^ m

def incidence {r : ℕ} (board : Finset (Fin r × Fin r)) :
    SimpleGraph (Fin r ⊕ Fin r) where
  Adj u v := match u, v with
    | .inl i, .inr j => (i, j) ∈ board
    | .inr j, .inl i => (i, j) ∈ board
    | _, _ => False
  symm := by intro u v h; cases u <;> cases v <;> simpa using h
  loopless := by intro u; cases u <;> simp

instance incidenceAdjDecidable {r : ℕ} (board : Finset (Fin r × Fin r)) :
    DecidableRel (incidence board).Adj := by
  intro u v
  cases u <;> cases v <;> dsimp [incidence] <;> infer_instance

def PairCompatible {X : Type*} [Fintype X] {r : ℕ} (f g : Character X r) : Prop :=
  (incidence (support (pairWord f g))).IsAcyclic

def sparseGraph {X I : Type*} [Fintype X] {r : ℕ}
    (columns : I → Character X r) : SimpleGraph I :=
  SimpleGraph.fromRel fun i j => SparsePair (columns i) (columns j)

def neighbours {I : Type*} [Fintype I] (G : SimpleGraph I) (v : I) : Finset I := by
  classical
  exact univ.filter (G.Adj v)

def degree {I : Type*} [Fintype I] (G : SimpleGraph I) (v : I) : ℕ :=
  (neighbours G v).card

def Clique {I : Type*} (G : SimpleGraph I) (S : Finset I) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

def rankSet {I : Type*} [Fintype I] (G : SimpleGraph I) (k : ℕ) : Finset I := by
  classical
  exact univ.filter fun v => k ≤ degree G v + 1

def height {I : Type*} [Fintype I] (G : SimpleGraph I) : ℕ := by
  classical
  exact (range (Fintype.card I + 1)).sup fun k =>
    if k ≤ (rankSet G k).card then k else 0

def recovered {I : Type*} [Fintype I] (G : SimpleGraph I) : Finset I :=
  rankSet G (height G)

def DegreeSeparated {I : Type*} [Fintype I] (G : SimpleGraph I) (S : Finset I) : Prop :=
  Clique G S ∧ ∀ v, v ∉ S → degree G v + 2 ≤ S.card

def AnchorSeparated {I : Type*} [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (a b : I) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ Clique G S ∧
  (∀ u, u ∉ S → ∀ v, v ∉ S → ¬G.Adj u v) ∧
  (∀ v, v ∉ S → ¬G.Adj v a ∧ ¬G.Adj v b)

structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1

def probability {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if event ω then P.weight ω else 0

def UniformMap {Ω A : Type*} [Fintype Ω] [Fintype A]
    (P : FiniteLaw Ω) (f : Ω → A) : Prop :=
  ∀ a, probability P (fun ω => f ω = a) = 1 / (Fintype.card A : ℝ)

def PairwiseUniformNoise {Ω X : Type*} [Fintype Ω] [Fintype X] {r M : ℕ}
    (P : FiniteLaw Ω) (noise : Fin M → Ω → Character X r) : Prop :=
  (∀ i, UniformMap P (noise i)) ∧
  (∀ i j, i ≠ j → UniformMap P (fun ω => pairWord (noise i ω) (noise j ω)))

def noisePairs (M : ℕ) : Finset (Fin M × Fin M) :=
  (univ ×ˢ univ).filter fun ij => ij.1 < ij.2

def BadSample {Ω X : Type*} [Fintype X] {r M : ℕ}
    (a b : Character X r) (noise : Fin M → Ω → Character X r) (ω : Ω) : Prop :=
  (∃ i, SparsePair a (noise i ω) ∨ SparsePair b (noise i ω)) ∨
  (∃ ij ∈ noisePairs M, SparsePair (noise ij.1 ω) (noise ij.2 ω))

def failureBound (r n m M : ℕ) : ℝ :=
  2 * M * anchorBound r m + (M.choose 2 : ℝ) * pairBound r n

def signalSet (K M : ℕ) : Finset (Fin K ⊕ Fin M) :=
  univ.image Sum.inl

def mixedColumns {Ω X : Type*} {r K M : ℕ}
    (signal : Fin K → Character X r) (noise : Fin M → Ω → Character X r)
    (ω : Ω) : (Fin K ⊕ Fin M) → Character X r :=
  Sum.elim signal (fun j => noise j ω)

end


open Finset

noncomputable section

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]

theorem allowedWords_card (board : Finset A) :
    (allowedWords X board).card = board.card ^ Fintype.card X := by
  classical
  simp [allowedWords, Fintype.card_piFinset]

theorem mem_allowedWords_iff (board : Finset A) (word : X → A) :
    word ∈ allowedWords X board ↔ support word ⊆ board := by
  classical
  simp [allowedWords, Fintype.mem_piFinset, support, image_subset_iff]

theorem smallWords_covered (k : ℕ) (hk : k ≤ Fintype.card A) :
    smallWords X A k ⊆ (covers A k).biUnion (allowedWords X) := by
  classical
  intro word hw
  have hsize : (support word).card ≤ k := (mem_filter.mp hw).2
  obtain ⟨board, hsupport, hboard, hcard⟩ :=
    Finset.exists_subsuperset_card_eq (subset_univ (support word)) hsize (by simpa using hk)
  exact mem_biUnion.mpr ⟨board, mem_powersetCard.mpr ⟨hboard, hcard⟩,
    (mem_allowedWords_iff board word).mpr hsupport⟩

/-- The finite upper bound has no asymptotic qualification. -/
theorem occupancy_upper (k : ℕ) (hk : k ≤ Fintype.card A) :
    (smallWords X A k).card ≤ (Fintype.card A).choose k * k ^ Fintype.card X := by
  classical
  calc
    (smallWords X A k).card
        ≤ ((covers A k).biUnion (allowedWords X)).card :=
      card_le_card (smallWords_covered k hk)
    _ ≤ ∑ board ∈ covers A k, (allowedWords X board).card := card_biUnion_le
    _ = (Fintype.card A).choose k * k ^ Fintype.card X := by
      simp only [allowedWords_card]
      have h : ∀ board ∈ covers A k, board.card = k := by
        intro board hb
        exact (mem_powersetCard.mp hb).2
      calc
        (∑ board ∈ covers A k, board.card ^ Fintype.card X)
            = ∑ _board ∈ covers A k, k ^ Fintype.card X :=
          sum_congr rfl (fun board hb => congrArg (fun j => j ^ Fintype.card X) (h board hb))
        _ = (Fintype.card A).choose k * k ^ Fintype.card X := by simp [covers]

/-- A fixed allowed k-set proves sharpness of the exponential base. -/
theorem occupancy_lower (k : ℕ) (hk : k ≤ Fintype.card A) :
    k ^ Fintype.card X ≤ (smallWords X A k).card := by
  classical
  obtain ⟨board, _, hcard⟩ := exists_subset_card_eq (s := (univ : Finset A)) (by simpa using hk)
  have hincl : allowedWords X board ⊆ smallWords X A k := by
    intro word hw
    exact mem_filter.mpr ⟨mem_univ _, (card_le_card ((mem_allowedWords_iff _ _).mp hw)).trans_eq hcard⟩
  simpa [allowedWords_card, hcard] using card_le_card hincl

/-- Exact occupancy law partitioned by the realized support, including the empty word. -/
theorem occupancy_exact (k : ℕ) :
    (smallWords X A k).card =
      ∑ board ∈ (univ : Finset A).powerset.filter (fun board => board.card ≤ k),
        (exactSupportWords X board).card := by
  classical
  let boards := (univ : Finset A).powerset.filter (fun board => board.card ≤ k)
  have hmaps : ∀ word ∈ smallWords X A k, support word ∈ boards := by
    intro word hw
    simp only [boards, mem_filter, mem_powerset]
    exact ⟨subset_univ _, (mem_filter.mp hw).2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  apply sum_congr rfl
  intro board hb
  congr 1
  ext word
  simp only [exactSupportWords, smallWords, mem_filter, mem_univ, true_and]
  have hbk : board.card ≤ k := (mem_filter.mp hb).2
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by simpa [h] using hbk, h⟩

theorem pair_capacity (r : ℕ) (hr : 2 ≤ r) : 2 * r - 1 ≤ r * r := by
  exact (Nat.sub_le (2 * r) 1).trans (Nat.mul_le_mul_right r hr)

theorem pair_count_upper (r : ℕ) (hr : 2 ≤ r) :
    (smallWords X (Fin r × Fin r) (2 * r - 1)).card ≤
      coverConstant r * (2 * r - 1) ^ Fintype.card X := by
  simpa [coverConstant] using
    (occupancy_upper (X := X) (A := Fin r × Fin r) (2 * r - 1)
      (by simpa using pair_capacity r hr))

theorem pair_count_lower (r : ℕ) (hr : 2 ≤ r) :
    (2 * r - 1) ^ Fintype.card X ≤
      (smallWords X (Fin r × Fin r) (2 * r - 1)).card := by
  simpa using
    (occupancy_lower (X := X) (A := Fin r × Fin r) (2 * r - 1)
      (by simpa using pair_capacity r hr))

theorem classSize_sum {r : ℕ} (f : Character X r) :
    ∑ i, classSize f i = Fintype.card X := by
  classical
  simpa [classSize] using
    (sum_card_fiberwise_eq_card_filter (univ : Finset X) (univ : Finset (Fin r)) f)

theorem row_sum (r : ℕ) (board : Finset (Fin r × Fin r)) :
    ∑ i, (row r board i).card = board.card := by
  classical
  have hfiber : ∀ i, (board.filter fun p => p.1 = i).card = (row r board i).card := by
    intro i
    apply card_bij (fun p _ => p.2)
    · intro p hp
      rcases mem_filter.mp hp with ⟨hp, hi⟩
      simp only [row, mem_filter, mem_univ, true_and]
      simpa [hi] using hp
    · intro p hp q hq heq
      apply Prod.ext
      · exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      · exact heq
    · intro j hj
      refine ⟨(i, j), ?_, rfl⟩
      simpa [row] using hj
  rw [← sum_congr rfl (fun i _ => hfiber i)]
  simpa using sum_card_fiberwise_eq_card_filter board (univ : Finset (Fin r)) Prod.fst

theorem row_le (r : ℕ) (board : Finset (Fin r × Fin r)) (i : Fin r) :
    (row r board i).card ≤ r := by
  simpa [row] using card_filter_le (univ : Finset (Fin r)) (fun j => (i, j) ∈ board)

private theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

/-- Integer degree budget, with zero rows handled explicitly. -/
theorem degree_product_bound (r : ℕ) (d : Fin r → ℕ)
    (hsum : ∑ i, d i ≤ 2 * r - 1) : ∏ i, d i ≤ 2 ^ (r - 1) := by
  classical
  by_cases hz : ∃ i, d i = 0
  · obtain ⟨i, hi⟩ := hz
    have hp : (∏ j, d j) = 0 := Finset.prod_eq_zero (mem_univ i) hi
    simp [hp]
  · have hd : ∀ i, 1 ≤ d i := by intro i; have := not_exists.mp hz i; omega
    have hprod : (∏ i, d i) ≤ ∏ i : Fin r, 2 ^ (d i - 1) := by
      apply Finset.prod_le_prod
      intro i _
      have h := succ_le_two_pow (d i - 1)
      have hi := hd i
      omega
    have hsum' : (∑ i, (d i - 1)) ≤ r - 1 := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => hd i)]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    calc
      (∏ i, d i) ≤ ∏ i : Fin r, 2 ^ (d i - 1) := hprod
      _ = 2 ^ (∑ i : Fin r, d i - 1) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) hsum'

theorem row_product_bound (r : ℕ) (board : Finset (Fin r × Fin r))
    (hcard : board.card ≤ 2 * r - 1) :
    (∏ i, (row r board i).card) ≤ 2 ^ (r - 1) :=
  degree_product_bound r _ ((row_sum r board).trans_le hcard)

theorem fixedAllowed_card {r : ℕ} (f : Character X r)
    (board : Finset (Fin r × Fin r)) :
    (fixedAllowed f board).card = ∏ i, (row r board i).card ^ classSize f i := by
  classical
  rw [fixedAllowed, Fintype.card_piFinset]
  simpa [classSize] using
    (Finset.prod_fiberwise' (univ : Finset X) f (fun i => (row r board i).card)).symm

theorem balanced_card_le {r m : ℕ} (f : Character X r)
    (hbalance : ∀ i, m ≤ classSize f i) : r * m ≤ Fintype.card X := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) => hbalance i)
  simpa [classSize_sum, Nat.mul_comm] using h

theorem fixedAllowed_bound {r m : ℕ} (f : Character X r)
    (hbalance : ∀ i, m ≤ classSize f i)
    (board : Finset (Fin r × Fin r)) (hboard : board.card ≤ 2 * r - 1) :
    (fixedAllowed f board).card ≤
      2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m) := by
  classical
  have hsum : (∑ i, (classSize f i - m)) = Fintype.card X - r * m := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => hbalance i), classSize_sum]
    simp
  rw [fixedAllowed_card]
  calc
    (∏ i, (row r board i).card ^ classSize f i)
        = ∏ i, ((row r board i).card ^ m * (row r board i).card ^ (classSize f i - m)) := by
      apply prod_congr rfl
      intro i _
      rw [← pow_add, Nat.add_sub_of_le (hbalance i)]
    _ ≤ ∏ i, ((row r board i).card ^ m * r ^ (classSize f i - m)) := by
      apply prod_le_prod
      intro i _
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (row_le r board i) _)
    _ = (∏ i, (row r board i).card) ^ m * r ^ (Fintype.card X - r * m) := by
      rw [prod_mul_distrib, ← prod_pow, prod_pow_eq_pow_sum, hsum]
    _ ≤ (2 ^ (r - 1)) ^ m * r ^ (Fintype.card X - r * m) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (row_product_bound r board hboard) m)
    _ = 2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m) := by rw [pow_mul]

theorem fixedSmall_covered {r : ℕ} (hr : 2 ≤ r) (f : Character X r) :
    fixedSmall f ⊆ (covers (Fin r × Fin r) (2 * r - 1)).biUnion (fixedAllowed f) := by
  classical
  intro g hg
  have hsize : (support (pairWord f g)).card ≤ 2 * r - 1 := (mem_filter.mp hg).2
  obtain ⟨board, hsupport, hboard, hcard⟩ :=
    Finset.exists_subsuperset_card_eq (subset_univ (support (pairWord f g))) hsize
      (by simpa using pair_capacity r hr)
  refine mem_biUnion.mpr ⟨board, mem_powersetCard.mpr ⟨hboard, hcard⟩, ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro x
  simp only [row, mem_filter, mem_univ, true_and]
  exact hsupport (mem_image.mpr ⟨x, mem_univ _, rfl⟩)

theorem anchor_count_upper {r m : ℕ} (hr : 2 ≤ r) (f : Character X r)
    (hbalance : ∀ i, m ≤ classSize f i) :
    (fixedSmall f).card ≤ coverConstant r *
      (2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m)) := by
  classical
  calc
    (fixedSmall f).card
        ≤ ((covers (Fin r × Fin r) (2 * r - 1)).biUnion (fixedAllowed f)).card :=
      card_le_card (fixedSmall_covered hr f)
    _ ≤ ∑ board ∈ covers (Fin r × Fin r) (2 * r - 1), (fixedAllowed f board).card :=
      card_biUnion_le
    _ ≤ ∑ _board ∈ covers (Fin r × Fin r) (2 * r - 1),
        2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m) := by
      apply sum_le_sum
      intro board hb
      exact fixedAllowed_bound f hbalance board (mem_powersetCard.mp hb).2.le
    _ = coverConstant r * (2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m)) := by
      simp [covers, coverConstant]

end



open Finset

noncomputable section

private def cellEdge {r : ℕ} : (Fin r × Fin r) ↪ Sym2 (Fin r ⊕ Fin r) where
  toFun p := s(Sum.inl p.1, Sum.inr p.2)
  inj' := by
    intro p q h
    simpa only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, false_and, or_false, ← Prod.mk.injEq] using h

theorem incidence_edges {r : ℕ} (board : Finset (Fin r × Fin r)) :
    (incidence board).edgeFinset = board.map cellEdge := by
  classical
  ext edge
  refine Sym2.ind (fun u v => ?_) edge
  cases u <;> cases v <;>
    simp [incidence, cellEdge, Finset.mem_map, Sym2.eq_iff, eq_comm]

/-- The standard pairwise compatibility representation gives an observable necessary condition. -/
theorem compatible_sparse {X : Type*} [Fintype X] {r : ℕ} (hr : 2 ≤ r)
    (f g : Character X r) (h : PairCompatible f g) : SparsePair f g := by
  classical
  letI : NeZero r := ⟨by omega⟩
  have hc := h.ncard_edgeSet_add_one_le_card
  have he : (incidence (support (pairWord f g))).edgeSet.ncard =
      (support (pairWord f g)).card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, incidence_edges, card_map]
  rw [he] at hc
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at hc
  unfold SparsePair
  omega

theorem sparsePair_symm {X : Type*} [Fintype X] {r : ℕ} (f g : Character X r) :
    SparsePair f g ↔ SparsePair g f := by
  classical
  have hs : support (pairWord g f) = (support (pairWord f g)).image Prod.swap := by
    simp [support, pairWord, Finset.image_image, Function.comp_def]
  have hinj : Function.Injective (Prod.swap : Fin r × Fin r → Fin r × Fin r) :=
    fun _ _ h => Prod.swap_injective h
  unfold SparsePair
  rw [hs, card_image_of_injective _ hinj]

theorem sparseGraph_adj {X I : Type*} [Fintype X] {r : ℕ}
    (columns : I → Character X r) (i j : I) :
    (sparseGraph columns).Adj i j ↔ i ≠ j ∧ SparsePair (columns i) (columns j) := by
  rw [sparseGraph, SimpleGraph.fromRel_adj, ← sparsePair_symm (columns i) (columns j)]
  simp

variable {I : Type*} [Fintype I]

theorem clique_degree_lower (G : SimpleGraph I) (S : Finset I) (hS : Clique G S)
    (v : I) (hv : v ∈ S) : S.card ≤ degree G v + 1 := by
  classical
  have hsub : S.erase v ⊆ neighbours G v := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, hS v hv u (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hv] at hcard
  have hp : 0 < S.card := card_pos.mpr ⟨v, hv⟩
  unfold degree
  omega

theorem anchors_give_degree_separation (G : SimpleGraph I) (S : Finset I) (a b : I)
    (h : AnchorSeparated G S a b) : DegreeSeparated G S := by
  classical
  rcases h with ⟨ha, hb, hab, hclique, hnoise, hanchors⟩
  refine ⟨hclique, ?_⟩
  intro v hv
  have hsub : neighbours G v ⊆ (S.erase a).erase b := by
    intro u hu
    have hadj := (mem_filter.mp hu).2
    have huS : u ∈ S := by
      by_contra hnu
      exact hnoise v hv u hnu hadj
    have hua : u ≠ a := by intro heq; exact (hanchors v hv).1 (heq ▸ hadj)
    have hub : u ≠ b := by intro heq; exact (hanchors v hv).2 (heq ▸ hadj)
    exact mem_erase.mpr ⟨hub, mem_erase.mpr ⟨hua, huS⟩⟩
  have hcard := card_le_card hsub
  have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  rw [card_erase_of_mem hb', card_erase_of_mem ha] at hcard
  have htwo : 2 ≤ S.card := by
    have hpair : ({a, b} : Finset I) ⊆ S := by simp [insert_subset_iff, ha, hb]
    have hle := card_le_card hpair
    simpa [hab] using hle
  unfold degree
  omega

theorem rankSet_exact (G : SimpleGraph I) (S : Finset I)
    (h : DegreeSeparated G S) : rankSet G S.card = S := by
  classical
  ext v
  simp only [rankSet, mem_filter, mem_univ, true_and]
  constructor
  · intro hv
    by_contra hnot
    have := h.2 v hnot
    omega
  · intro hv
    exact clique_degree_lower G S h.1 v hv

theorem height_exact (G : SimpleGraph I) (S : Finset I)
    (h : DegreeSeparated G S) : height G = S.card := by
  classical
  have hcard : S.card ≤ Fintype.card I := card_le_univ S
  have hupper : ∀ k, (if k ≤ (rankSet G k).card then k else 0) ≤ S.card := by
    intro k
    split_ifs with hk
    · by_contra hnot
      have hgt : S.card < k := by omega
      have hsub : rankSet G k ⊆ S := by
        intro v hv
        have hdeg := (mem_filter.mp hv).2
        by_contra hnv
        have := h.2 v hnv
        omega
      have := card_le_card hsub
      omega
    · omega
  apply Nat.le_antisymm
  · exact Finset.sup_le (fun k _ => hupper k)
  · have hmem : S.card ∈ range (Fintype.card I + 1) := mem_range.mpr (by omega)
    have hle := Finset.le_sup
      (f := fun k => if k ≤ (rankSet G k).card then k else 0) hmem
    simpa only [rankSet_exact G S h, le_refl, if_true, height] using hle

/-- The actual degree statistic identifies the signal size without it being supplied. -/
theorem recovery_exact (G : SimpleGraph I) (S : Finset I)
    (h : DegreeSeparated G S) : recovered G = S := by
  rw [recovered, height_exact G S h, rankSet_exact G S h]

theorem unique_maximum_clique (G : SimpleGraph I) (S : Finset I)
    (h : DegreeSeparated G S) (C : Finset I) (hC : Clique G C)
    (hsize : S.card ≤ C.card) : C = S := by
  classical
  have hsub : C ⊆ S := by
    intro v hv
    by_contra hnv
    have hlow := clique_degree_lower G C hC v hv
    have hupp := h.2 v hnv
    omega
  exact eq_of_subset_of_card_le hsub hsize

/-- Applies to any feasible-family notion whose feasible sets pass the pair test. -/
theorem unique_maximum_feasible (G : SimpleGraph I) (S : Finset I)
    (h : DegreeSeparated G S) (Feasible : Finset I → Prop) (hS : Feasible S)
    (hnecessary : ∀ C, Feasible C → Clique G C) :
    Feasible S ∧ ∀ C, Feasible C → S.card ≤ C.card → C = S := by
  exact ⟨hS, fun C hC hsize => unique_maximum_clique G S h C (hnecessary C hC) hsize⟩

end



open Finset

noncomputable section

variable {Ω : Type*} [Fintype Ω]

theorem probability_nonneg (P : FiniteLaw Ω) (event : Ω → Prop) :
    0 ≤ probability P event := by
  classical
  exact sum_nonneg fun ω _ => by dsimp; split_ifs <;> simp [P.nonneg]

theorem probability_mono (P : FiniteLaw Ω) (first second : Ω → Prop)
    (h : ∀ ω, first ω → second ω) : probability P first ≤ probability P second := by
  classical
  apply sum_le_sum
  intro ω _
  dsimp
  by_cases ha : first ω
  · simp [ha, h ω ha]
  · by_cases hb : second ω <;> simp [ha, hb, P.nonneg]

theorem probability_or_le (P : FiniteLaw Ω) (first second : Ω → Prop) :
    probability P (fun ω => first ω ∨ second ω) ≤
      probability P first + probability P second := by
  classical
  unfold probability
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  by_cases ha : first ω <;> by_cases hb : second ω <;>
    simp [ha, hb] <;> linarith [P.nonneg ω]

theorem probability_exists_le {J : Type*} (P : FiniteLaw Ω) (s : Finset J)
    (event : J → Ω → Prop) :
    probability P (fun ω => ∃ j ∈ s, event j ω) ≤
      ∑ j ∈ s, probability P (event j) := by
  classical
  unfold probability
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro ω _
  by_cases hex : ∃ j ∈ s, event j ω
  · obtain ⟨j, hj, he⟩ := hex
    rw [if_pos ⟨j, hj, he⟩]
    have hsingle := Finset.single_le_sum
      (s := s) (f := fun j => if event j ω then P.weight ω else 0)
      (fun j _ => by split_ifs <;> simp [P.nonneg]) hj
    simpa [he] using hsingle
  · rw [if_neg hex]
    exact sum_nonneg fun j _ => by split_ifs <;> simp [P.nonneg]

theorem uniform_preimage {A : Type*} [Fintype A] (P : FiniteLaw Ω)
    (f : Ω → A) (hf : UniformMap P f) (event : Finset A) :
    probability P (fun ω => f ω ∈ event) = event.card / (Fintype.card A : ℝ) := by
  classical
  calc
    probability P (fun ω => f ω ∈ event)
        = ∑ a ∈ event, probability P (fun ω => f ω = a) := by
      unfold probability
      rw [sum_comm]
      apply sum_congr rfl
      intro ω _
      simp [eq_comm]
    _ = event.card / (Fintype.card A : ℝ) := by
      simp [hf, UniformMap, div_eq_mul_inv]

theorem uniform_pair_bound {X : Type*} [Fintype X] {r : ℕ} (hr : 2 ≤ r)
    (P : FiniteLaw Ω) (f g : Ω → Character X r)
    (hpair : UniformMap P (fun ω => pairWord (f ω) (g ω))) :
    probability P (fun ω => SparsePair (f ω) (g ω)) ≤ pairBound r (Fintype.card X) := by
  classical
  have hrpos : 0 < r := by omega
  have hexact := uniform_preimage P (fun ω => pairWord (f ω) (g ω)) hpair
    (smallWords X (Fin r × Fin r) (2 * r - 1))
  have hexact' : probability P (fun ω => SparsePair (f ω) (g ω)) =
      ((smallWords X (Fin r × Fin r) (2 * r - 1)).card : ℝ) /
        ((r * r : ℕ) : ℝ) ^ Fintype.card X := by
    simpa [smallWords, SparsePair, Fintype.card_fun] using hexact
  have hden : (0 : ℝ) < ((r * r : ℕ) : ℝ) ^ Fintype.card X := by positivity
  have hcount : ((smallWords X (Fin r × Fin r) (2 * r - 1)).card : ℝ) ≤
      (coverConstant r : ℝ) * ((2 * r - 1 : ℕ) : ℝ) ^ Fintype.card X := by
    exact_mod_cast pair_count_upper (X := X) r hr
  have hdiv := div_le_div_of_nonneg_right hcount hden.le
  simpa [pairBound, div_pow, mul_div_assoc] using (hexact'.trans_le hdiv)

theorem anchor_normalization {r n m : ℕ} (hr : 0 < r) (hsize : r * m ≤ n) :
    (coverConstant r : ℝ) *
      ((2 : ℝ) ^ ((r - 1) * m) * (r : ℝ) ^ (n - r * m)) / (r : ℝ) ^ n =
      anchorBound r m := by
  have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hden : (r : ℝ) ^ n = ((r : ℝ) ^ r) ^ m * (r : ℝ) ^ (n - r * m) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hsize]
  rw [hden, pow_mul, anchorBound, div_pow]
  field_simp [hrne]
  <;> ring

theorem uniform_anchor_bound {X : Type*} [Fintype X] {r m : ℕ} (hr : 2 ≤ r)
    (P : FiniteLaw Ω) (f : Character X r) (g : Ω → Character X r)
    (hg : UniformMap P g) (hbalance : ∀ i, m ≤ classSize f i) :
    probability P (fun ω => SparsePair f (g ω)) ≤ anchorBound r m := by
  classical
  have hrpos : 0 < r := by omega
  have hexact := uniform_preimage P g hg (fixedSmall f)
  have hexact' : probability P (fun ω => SparsePair f (g ω)) =
      ((fixedSmall f).card : ℝ) / (r : ℝ) ^ Fintype.card X := by
    simpa [fixedSmall, Fintype.card_fun] using hexact
  have hden : (0 : ℝ) < (r : ℝ) ^ Fintype.card X := by positivity
  have hcount : ((fixedSmall f).card : ℝ) ≤ (coverConstant r : ℝ) *
      ((2 : ℝ) ^ ((r - 1) * m) * (r : ℝ) ^ (Fintype.card X - r * m)) := by
    exact_mod_cast anchor_count_upper hr f hbalance
  have hdiv := div_le_div_of_nonneg_right hcount hden.le
  have hnorm := anchor_normalization (n := Fintype.card X) (m := m) (by omega : 0 < r)
    (balanced_card_le f hbalance)
  exact hexact'.trans_le (hdiv.trans_eq hnorm)

theorem noisePairs_card (M : ℕ) : (noisePairs M).card = M.choose 2 := by
  simpa [noisePairs] using card_product_filter_lt (s := (univ : Finset (Fin M)))

/-- Pairwise independence of columns suffices; no joint independence is used. -/
theorem bad_sample_bound {X : Type*} [Fintype X] {r m M : ℕ} (hr : 2 ≤ r)
    (P : FiniteLaw Ω) (a b : Character X r) (noise : Fin M → Ω → Character X r)
    (hnoise : PairwiseUniformNoise P noise)
    (ha : ∀ i, m ≤ classSize a i) (hb : ∀ i, m ≤ classSize b i) :
    probability P (BadSample a b noise) ≤ failureBound r (Fintype.card X) m M := by
  classical
  have hanchor : probability P
      (fun ω => ∃ i, SparsePair a (noise i ω) ∨ SparsePair b (noise i ω)) ≤
      (M : ℝ) * (2 * anchorBound r m) := by
    have hsum := probability_exists_le P (univ : Finset (Fin M))
      (fun i ω => SparsePair a (noise i ω) ∨ SparsePair b (noise i ω))
    have hterm : ∀ i : Fin M,
        probability P (fun ω => SparsePair a (noise i ω) ∨ SparsePair b (noise i ω)) ≤
          2 * anchorBound r m := by
      intro i
      have hx := probability_or_le P (fun ω => SparsePair a (noise i ω))
        (fun ω => SparsePair b (noise i ω))
      have h1 := uniform_anchor_bound hr P a (noise i) (hnoise.1 i) ha
      have h2 := uniform_anchor_bound hr P b (noise i) (hnoise.1 i) hb
      linarith
    calc
      probability P (fun ω => ∃ i, SparsePair a (noise i ω) ∨ SparsePair b (noise i ω))
          ≤ ∑ i : Fin M, probability P
              (fun ω => SparsePair a (noise i ω) ∨ SparsePair b (noise i ω)) := by
        simpa using hsum
      _ ≤ ∑ _i : Fin M, 2 * anchorBound r m := sum_le_sum (fun i _ => hterm i)
      _ = (M : ℝ) * (2 * anchorBound r m) := by simp
  have hpairs : probability P
      (fun ω => ∃ ij ∈ noisePairs M, SparsePair (noise ij.1 ω) (noise ij.2 ω)) ≤
      (M.choose 2 : ℝ) * pairBound r (Fintype.card X) := by
    calc
      probability P (fun ω => ∃ ij ∈ noisePairs M, SparsePair (noise ij.1 ω) (noise ij.2 ω))
          ≤ ∑ ij ∈ noisePairs M, probability P
              (fun ω => SparsePair (noise ij.1 ω) (noise ij.2 ω)) :=
        probability_exists_le P (noisePairs M) _
      _ ≤ ∑ _ij ∈ noisePairs M, pairBound r (Fintype.card X) := by
        apply sum_le_sum
        intro ij hij
        have hne : ij.1 ≠ ij.2 := ne_of_lt (mem_filter.mp hij).2
        exact uniform_pair_bound hr P (noise ij.1) (noise ij.2) (hnoise.2 _ _ hne)
      _ = (M.choose 2 : ℝ) * pairBound r (Fintype.card X) := by simp [noisePairs_card]
  have hunion := probability_or_le P
    (fun ω => ∃ i, SparsePair a (noise i ω) ∨ SparsePair b (noise i ω))
    (fun ω => ∃ ij ∈ noisePairs M, SparsePair (noise ij.1 ω) (noise ij.2 ω))
  change probability P (fun ω =>
    (∃ i, SparsePair a (noise i ω) ∨ SparsePair b (noise i ω)) ∨
    (∃ ij ∈ noisePairs M, SparsePair (noise ij.1 ω) (noise ij.2 ω))) ≤ _
  unfold failureBound
  linarith

theorem no_bad_gives_separation {X : Type*} [Fintype X] {r K M : ℕ}
    (signal : Fin K → Character X r) (noise : Fin M → Ω → Character X r)
    (a b : Fin K) (hab : a ≠ b)
    (hsignal : ∀ i j, i ≠ j → SparsePair (signal i) (signal j)) (ω : Ω)
    (hgood : ¬ BadSample (signal a) (signal b) noise ω) :
    AnchorSeparated (sparseGraph (mixedColumns signal noise ω)) (signalSet K M)
      (Sum.inl a) (Sum.inl b) := by
  classical
  have hnanchor : ∀ j, ¬SparsePair (signal a) (noise j ω) ∧
      ¬SparsePair (signal b) (noise j ω) := by
    intro j
    constructor
    · intro hj
      exact hgood (Or.inl ⟨j, Or.inl hj⟩)
    · intro hj
      exact hgood (Or.inl ⟨j, Or.inr hj⟩)
  have hnpair : ∀ i j, i ≠ j → ¬SparsePair (noise i ω) (noise j ω) := by
    intro i j hij hsp
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hgood (Or.inr ⟨(i, j), by simp [noisePairs, hlt], hsp⟩)
    · exact hgood (Or.inr ⟨(j, i), by simp [noisePairs, hgt],
        (sparsePair_symm _ _).mp hsp⟩)
  refine ⟨by simp [signalSet], by simp [signalSet], by simpa using hab, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    rw [sparseGraph_adj]
    exact ⟨huv, hsignal i j (by simpa using huv)⟩
  · intro u hu v hv hadj
    cases u with
    | inl i => simp [signalSet] at hu
    | inr i =>
      cases v with
      | inl j => simp [signalSet] at hv
      | inr j =>
        obtain ⟨hne, hsp⟩ := (sparseGraph_adj _ _ _).mp hadj
        exact hnpair i j (by simpa using hne) hsp
  · intro v hv
    cases v with
    | inl i => simp [signalSet] at hv
    | inr i =>
      constructor
      · intro hadj
        have hsp := ((sparseGraph_adj _ _ _).mp hadj).2
        exact (hnanchor i).1 ((sparsePair_symm _ _).mp hsp)
      · intro hadj
        have hsp := ((sparseGraph_adj _ _ _).mp hadj).2
        exact (hnanchor i).2 ((sparsePair_symm _ _).mp hsp)

theorem no_bad_recovery {X : Type*} [Fintype X] {r K M : ℕ}
    (signal : Fin K → Character X r) (noise : Fin M → Ω → Character X r)
    (a b : Fin K) (hab : a ≠ b)
    (hsignal : ∀ i j, i ≠ j → SparsePair (signal i) (signal j)) (ω : Ω)
    (hgood : ¬ BadSample (signal a) (signal b) noise ω) :
    recovered (sparseGraph (mixedColumns signal noise ω)) = signalSet K M := by
  apply recovery_exact
  exact anchors_give_degree_separation _ _ _ _
    (no_bad_gives_separation signal noise a b hab hsignal ω hgood)

/-- Main finite-sample theorem for the actual observed-data degree procedure. -/
theorem recovery_probability {X : Type*} [Fintype X] {r K M m : ℕ} (hr : 2 ≤ r)
    (P : FiniteLaw Ω) (signal : Fin K → Character X r)
    (noise : Fin M → Ω → Character X r) (a b : Fin K) (hab : a ≠ b)
    (hsignal : ∀ i j, i ≠ j → SparsePair (signal i) (signal j))
    (hnoise : PairwiseUniformNoise P noise)
    (ha : ∀ i, m ≤ classSize (signal a) i)
    (hb : ∀ i, m ≤ classSize (signal b) i) :
    probability P (fun ω => recovered (sparseGraph (mixedColumns signal noise ω)) ≠
      signalSet K M) ≤ failureBound r (Fintype.card X) m M := by
  apply le_trans (probability_mono P _ (BadSample (signal a) (signal b) noise) ?_)
    (bad_sample_bound hr P (signal a) (signal b) noise hnoise ha hb)
  intro ω hfail
  by_contra hgood
  exact hfail (no_bad_recovery signal noise a b hab hsignal ω hgood)

end



open Finset

noncomputable section

-- TARGET paper_occupancy_exact
theorem paper_occupancy_exact (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A]
    (k : ℕ) :
    (smallWords X A k).card =
      ∑ board ∈ (univ : Finset A).powerset.filter (fun board => board.card ≤ k),
        (exactSupportWords X board).card := by
  exact occupancy_exact k
-- END TARGET

-- TARGET paper_occupancy_upper
theorem paper_occupancy_upper (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : k ≤ Fintype.card A) :
    (smallWords X A k).card ≤ (Fintype.card A).choose k * k ^ Fintype.card X := by
  exact occupancy_upper k hk
-- END TARGET

-- TARGET paper_occupancy_lower
theorem paper_occupancy_lower (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : k ≤ Fintype.card A) :
    k ^ Fintype.card X ≤ (smallWords X A k).card := by
  exact occupancy_lower k hk
-- END TARGET

-- TARGET paper_compatibility_filter
theorem paper_compatibility_filter (X : Type*) [Fintype X] (r : ℕ) (hr : 2 ≤ r)
    (f g : Character X r) (h : PairCompatible f g) : SparsePair f g := by
  exact compatible_sparse hr f g h
-- END TARGET

-- TARGET paper_degree_product
theorem paper_degree_product (r : ℕ) (d : Fin r → ℕ)
    (hsum : ∑ i, d i ≤ 2 * r - 1) : ∏ i, d i ≤ 2 ^ (r - 1) := by
  exact degree_product_bound r d hsum
-- END TARGET

-- TARGET paper_anchor_exact
theorem paper_anchor_exact (X : Type*) [Fintype X] (r : ℕ) (f : Character X r)
    (board : Finset (Fin r × Fin r)) :
    (fixedAllowed f board).card = ∏ i, (row r board i).card ^ classSize f i := by
  exact fixedAllowed_card f board
-- END TARGET

-- TARGET paper_anchor_count
theorem paper_anchor_count (X : Type*) [Fintype X] (r m : ℕ) (hr : 2 ≤ r)
    (f : Character X r) (hbalance : ∀ i, m ≤ classSize f i) :
    (fixedSmall f).card ≤ coverConstant r *
      (2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m)) := by
  exact anchor_count_upper hr f hbalance
-- END TARGET

-- TARGET paper_anchor_separation
theorem paper_anchor_separation (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (a b : I) (h : AnchorSeparated G S a b) :
    DegreeSeparated G S := by
  exact anchors_give_degree_separation G S a b h
-- END TARGET

-- TARGET paper_signal_size
theorem paper_signal_size (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (h : DegreeSeparated G S) : height G = S.card := by
  exact height_exact G S h
-- END TARGET

-- TARGET paper_recovery
theorem paper_recovery (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (h : DegreeSeparated G S) : recovered G = S := by
  exact recovery_exact G S h
-- END TARGET

-- TARGET paper_unique_clique
theorem paper_unique_clique (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (h : DegreeSeparated G S) (C : Finset I)
    (hC : Clique G C) (hsize : S.card ≤ C.card) : C = S := by
  exact unique_maximum_clique G S h C hC hsize
-- END TARGET

-- TARGET paper_unique_feasible
theorem paper_unique_feasible (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (h : DegreeSeparated G S) (Feasible : Finset I → Prop)
    (hS : Feasible S) (hnecessary : ∀ C, Feasible C → Clique G C) :
    Feasible S ∧ ∀ C, Feasible C → S.card ≤ C.card → C = S := by
  exact unique_maximum_feasible G S h Feasible hS hnecessary
-- END TARGET

-- TARGET paper_pair_probability
theorem paper_pair_probability (Ω X : Type*) [Fintype Ω] [Fintype X]
    (r : ℕ) (hr : 2 ≤ r) (P : FiniteLaw Ω) (f g : Ω → Character X r)
    (hpair : UniformMap P (fun ω => pairWord (f ω) (g ω))) :
    probability P (fun ω => SparsePair (f ω) (g ω)) ≤ pairBound r (Fintype.card X) := by
  exact uniform_pair_bound hr P f g hpair
-- END TARGET

-- TARGET paper_anchor_probability
theorem paper_anchor_probability (Ω X : Type*) [Fintype Ω] [Fintype X]
    (r m : ℕ) (hr : 2 ≤ r) (P : FiniteLaw Ω)
    (f : Character X r) (g : Ω → Character X r) (hg : UniformMap P g)
    (hbalance : ∀ i, m ≤ classSize f i) :
    probability P (fun ω => SparsePair f (g ω)) ≤ anchorBound r m := by
  exact uniform_anchor_bound hr P f g hg hbalance
-- END TARGET

-- TARGET paper_bad_probability
theorem paper_bad_probability (Ω X : Type*) [Fintype Ω] [Fintype X]
    (r m M : ℕ) (hr : 2 ≤ r) (P : FiniteLaw Ω)
    (a b : Character X r) (noise : Fin M → Ω → Character X r)
    (hnoise : PairwiseUniformNoise P noise)
    (ha : ∀ i, m ≤ classSize a i) (hb : ∀ i, m ≤ classSize b i) :
    probability P (BadSample a b noise) ≤ failureBound r (Fintype.card X) m M := by
  exact bad_sample_bound hr P a b noise hnoise ha hb
-- END TARGET

-- TARGET paper_recovery_probability
theorem paper_recovery_probability (Ω X : Type*) [Fintype Ω] [Fintype X]
    (r K M m : ℕ) (hr : 2 ≤ r) (P : FiniteLaw Ω)
    (signal : Fin K → Character X r) (noise : Fin M → Ω → Character X r)
    (a b : Fin K) (hab : a ≠ b)
    (hsignal : ∀ i j, i ≠ j → SparsePair (signal i) (signal j))
    (hnoise : PairwiseUniformNoise P noise)
    (ha : ∀ i, m ≤ classSize (signal a) i)
    (hb : ∀ i, m ≤ classSize (signal b) i) :
    probability P (fun ω => recovered (sparseGraph (mixedColumns signal noise ω)) ≠
      signalSet K M) ≤ failureBound r (Fintype.card X) m M := by
  exact recovery_probability hr P signal noise a b hab hsignal hnoise ha hb
-- END TARGET

end


end MultistateRecoveryChallenge
