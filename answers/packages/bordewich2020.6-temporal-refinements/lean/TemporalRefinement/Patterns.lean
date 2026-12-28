module

public import TemporalRefinement.Sweep

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

variable {R : Row} {W : Finset ℕ} {p q : Selection}


theorem menu_bound (V : Row) (k : ℕ) : (menus V k).card ≤ (V.card+1)^k := by
  induction k with
  | zero => simp [menus]
  | succ i ih =>
    rw [menus,pow_succ,Nat.mul_comm,add_mul,one_mul]
    exact (card_insert_le _ _).trans (Nat.add_le_add
      (card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le.trans ih))
      (Nat.one_le_pow _ _ (Nat.succ_pos _)))

theorem menu_mem (h : R ⊆ S) (hc : R.card ≤ k) : R ∈ menus S k := by
  induction k generalizing R with
  | zero =>
    rw [card_eq_zero.mp (by omega : R.card = 0),menus]
    exact mem_singleton_self _
  | succ i ih =>
    rw [menus]
    rcases R.eq_empty_or_nonempty with he | ⟨a,ha⟩
    · rw [he]
      exact mem_insert_self _ _
    have hi := ih ((erase_subset a R).trans h)
      (by rw [card_erase_of_mem ha];omega)
    exact mem_insert_of_mem (mem_biUnion.mpr
      ⟨a,h ha,mem_image.mpr ⟨_,hi,insert_erase ha⟩⟩)


theorem menu_subset (h : R ∈ menus S k) : R ⊆ S := by
  induction k generalizing R with
  | zero =>
    rw [menus,mem_singleton] at h
    rw [h]
    exact empty_subset _
  | succ k ih =>
    rw [menus] at h
    rcases mem_insert.mp h with he | hu
    · rw [he]
      exact empty_subset _
    obtain ⟨A,ha,hR⟩ := mem_biUnion.mp hu
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hR
    exact insert_subset ha (ih hb)

theorem sweep_fuel (h : Chart P S f) (hR : R ∈ menus (pieces S f x) k) :
    (1 + ∑ A ∈ R, A.card) ≤ 1 + P.taxa.card := by
  have hu := menu_subset hR
  have hd : (R : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro A ha B hb hne
    exact disjoint_left.mpr fun i hi hi' =>
      hne (h.piece_apart (hu ha) (hu hb) hi hi')
  have hs : R.biUnion id ⊆ P.taxa := by
    intro i hi
    obtain ⟨A,ha,hA⟩ := mem_biUnion.mp hi
    exact (mem_erase.mp (h.piece_live (hu ha) hA)).2
  have hl := card_le_card hs
  rw [card_biUnion hd] at hl
  exact Nat.add_le_add_left hl _

theorem trial_count (h : S.card ≤ chartBound k) (f : ℕ → ℕ) (x : ℕ) :
    (trials S f x k).card ≤ trialBound k := by
  unfold trials trialBound
  dsimp only
  rw [card_product,← pow_two]
  apply Nat.pow_le_pow_left
  apply (menu_bound _ _).trans
  exact Nat.pow_le_pow_left (Nat.add_le_add_right
    ((pieces_count _ _ _).trans (Nat.mul_le_mul_left 2 h)) 1) _

theorem pattern_size (h : Chart P S f) (hR : R ⊆ pieces S f x)
    (hW : t ⊆ pieces S f x)
    (one : ∀ A ∈ R, (A ∩ D).card = 1) (two : ∀ B ∈ t, 2 ≤ (B ∩ D).card) :
    (extremes t f).card + R.card ≤ D.card ∧ t.card ≤ D.card := by
  have hu : R ∪ t ⊆ pieces S f x := union_subset hR hW
  have hsub : ((R ∪ t).biUnion (fun A => A ∩ D)) ⊆ D := by
    intro i hi
    obtain ⟨A,_,ha⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp ha).2
  have hc := card_le_card hsub
  have hdis : Disjoint R t := disjoint_left.mpr fun A ha hb => by
    have := one _ ha
    have := two _ hb
    omega
  have hparts : (↑(R ∪ t) : Set (Finset ℕ)).PairwiseDisjoint (fun A => A ∩ D) := by
    intro A ha B hb hne
    exact disjoint_left.mpr fun i hi hi' => hne (h.piece_apart (hu ha) (hu hb)
      (mem_inter.mp hi).1 (mem_inter.mp hi').1)
  rw [card_biUnion hparts,sum_union hdis,sum_const_nat one,mul_one] at hc
  have hle : (extremes t f).card ≤ ∑ A ∈ t, (A ∩ D).card := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i hi
    exact (card_insert_le _ _).trans (by rw [card_singleton];exact two i hi)
  have hu' : t.card ≤ ∑ A ∈ t, (A ∩ D).card := by
    have hs := sum_le_sum (s := t) (f := fun _ => 1) (g := fun A => (A ∩ D).card)
      (fun a ha => (show 1 ≤ 2 by decide).trans (two _ ha))
    simpa using hs
  omega

theorem pattern (hp : good P) (hr : Reduced P) (h : Chart P S f) (hm : Move m P x D)
    (hd : D.card ≤ k+1) :
    ∃ E ∈ found P x S f k, Move m P x E ∧ E.card ≤ D.card := by
  let R := (pieces S f x).filter fun A => (A ∩ D).card = 1
  let T := (pieces S f x).filter fun A => 2 ≤ (A ∩ D).card
  have hR : R ⊆ pieces S f x := filter_subset _ _
  have hT : T ⊆ pieces S f x := filter_subset _ _
  have one (A : Finset ℕ) (ha : A ∈ R) := (mem_filter.mp ha).2
  have two (A : Finset ℕ) (ha : A ∈ T) := (mem_filter.mp ha).2
  obtain ⟨hsize,hTsize⟩ := pattern_size h hR hT one two
  let q (A : Finset ℕ) := leastAt (A ∩ D) f
  have hq' (A : Finset ℕ) (ha : A ∈ R) : A ∩ D = {q A} := by
    have he : (A ∩ D).Nonempty := card_pos.mp (by rw [one _ ha];decide)
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (leastAt_spec he f).1)
      (by rw [card_singleton,one _ ha])).symm
  have hq (A : Finset ℕ) (ha : A ∈ R) : q A ∈ A := by
    have hi : q A ∈ A ∩ D := by rw [hq' _ ha];exact mem_singleton_self _
    exact (mem_inter.mp hi).1
  have hinit (A : Finset ℕ) (ha : A ∈ R) := leastAt_spec (pieces_mem.mp (hR ha)).1 f
  have hsub : extremes T f ⊆ P.taxa.erase x := by
    intro i hi
    obtain ⟨B,hb,hi⟩ := mem_biUnion.mp hi
    have he := (pieces_mem.mp (hT hb)).1
    apply h.piece_live (hT hb)
    rcases mem_insert.mp hi with hi | hi
    · rw [hi]
      exact (leastAt_spec he f).1
    rw [mem_singleton.mp hi,lastAt,dite_eq_left he]
    exact (exists_max_image _ _ he).choose_spec.1
  have hhit (u : Row) (hu : u ∈ P.rows) : hit u x (marks (extremes T f) R q) := by
    obtain ⟨y,hy,hxy⟩ := hm.cover _ hu
    obtain ⟨A,ha,hya⟩ := h.in_piece hr (hm.inside hy)
    have hi := mem_inter.mpr ⟨hya,hy⟩
    by_cases hs : (A ∩ D).card = 1
    · have he : A ∈ R := mem_filter.mpr ⟨ha,hs⟩
      have heq : y = q A := by rw [hq' _ he,mem_singleton] at hi;exact hi
      exact ⟨y,mem_union_right _ (mem_image.mpr ⟨_,he,heq.symm⟩),hxy⟩
    have hp := card_pos.mpr ⟨_,hi⟩
    have he : A ∈ T := mem_filter.mpr ⟨ha,by omega⟩
    rcases h.extreme_hit ha hu hya hxy with hl | hh
    · exact ⟨_,mem_union_left _ (mem_biUnion.mpr ⟨A,he,mem_insert_self _ _⟩),hl⟩
    exact ⟨_,mem_union_left _ (mem_biUnion.mpr ⟨A,he,
      mem_insert_of_mem (mem_singleton_self _)⟩),hh⟩
  have fuel : (∑ A ∈ R, (upper f A (starts f A)).card) < 1 + ∑ A ∈ R, A.card := by
    have hle : (∑ A ∈ R, (upper f A (starts f A)).card) ≤ ∑ A ∈ R, A.card :=
      sum_le_sum fun _ _ => card_filter_le _ _
    omega
  obtain ⟨E,hans,hE,hc,hcov⟩ := sweep_finds hp hr h hR hsub hq hhit
    (fun A ha => (hinit A ha).1) (fun A ha => (hinit A ha).2 _ (hq A ha)) _ fuel
  have hle := hc.trans hsize
  obtain ⟨u,hu⟩ := hp.2.1
  obtain ⟨y,hy,_⟩ := hcov _ hu
  refine ⟨E,?_,⟨hm.live,hE,⟨_,hy⟩,fun hb => hle.trans (hm.binary hb),hcov⟩,hle⟩
  refine mem_biUnion.mpr ⟨(R,T),mem_product.mpr
    ⟨menu_mem hR (show R.card ≤ k+1 by omega),menu_mem hT (show T.card ≤ k+1 by omega)⟩,?_⟩
  change E ∈ (trial P x R T f).toFinset
  unfold trial starts
  rw [hans]
  simp

theorem cheapest_mem (h : D ∈ cheapest S) : D ∈ S := by
  rw [cheapest] at h
  split at h
  next he =>
    rw [mem_singleton.mp h]
    exact (exists_min_image S byCost he).choose_spec.1
  exact (notMem_empty _ h).elim

theorem cheapest_le (h : D ∈ S) : ∃ B ∈ cheapest S, B.card ≤ D.card := by
  have he : S.Nonempty := ⟨D,h⟩
  rw [cheapest,dite_eq_left he]
  exact ⟨_,mem_singleton_self _,Prod.Lex.monotone_fst _ _
    ((exists_min_image S byCost he).choose_spec.2 _ h)⟩

theorem options_bound (h : S.card ≤ chartBound k) (m : Bool) (P : Profile) (f : ℕ → ℕ) :
    (options m P S f k).card ≤ rankFanout k := by
  have he := (near_count S f k).trans (Nat.mul_le_mul_right _ h)
  unfold options
  refine (card_biUnion_le_card_mul _ _ 1 ?_).trans ((Nat.mul_one _).le.trans he)
  intro x _
  apply card_image_le.trans
  rw [cheapest]
  split <;> simp

theorem options_mem : (x,D) ∈ options m P S f k ↔
    x ∈ nearEnds S f k ∧ D ∈ cheapest (offers m P x S f k) := by
  simp [options]

theorem options_valid {v : Attempt} (hv : v ∈ options m P S f k) :
    Move m P v.1 v.2 ∧ v.2.card - 1 ≤ k :=
  (mem_filter.mp (cheapest_mem (options_mem.mp hv).2)).2

theorem rank_branch (hp : good P) (hr : Reduced P) (hn : 2 ≤ P.taxa.card)
    (h : Chart P S f) (hs : Plays m P k) :
    ∃ e ∈ options m P S f k, Plays m (restrict P e.1) (k - (e.2.card - 1)) := by
  obtain ⟨x,hx,D,hm,j,ht,hcost⟩ := first_at_end hp hr h hs hn
  obtain ⟨B,hb,hu,hsize⟩ := pattern hp hr h hm (show D.card ≤ k+1 by omega)
  have hB : B ∈ offers m P x S f k := mem_filter.mpr ⟨hb,hu,by omega⟩
  obtain ⟨A,ha,hA⟩ := cheapest_le hB
  refine ⟨(x,A),options_mem.mpr ⟨hx,ha⟩,ht.weaken ?_⟩
  dsimp only
  omega

end TemporalRefinement
