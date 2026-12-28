module

public import TemporalRefinement.Endpoint
public import TemporalRefinement.Donors

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}


theorem pieces_mem : A ∈ pieces S f x ↔ A.Nonempty ∧ ∃ B ∈ S,
    (x ∉ B ∧ A = B) ∨ (x ∈ B ∧ (A = left B f x ∨ A = right B f x)) := by
  rw [pieces,mem_filter,and_comm,mem_biUnion]
  apply and_congr_right
  intro _
  apply exists_congr
  intro B
  by_cases he : x ∈ B <;> simp [he]

theorem pieces_count (S : Row) (f : ℕ → ℕ) (x : ℕ) : (pieces S f x).card ≤ 2*S.card := by
  rw [Nat.mul_comm]
  apply (card_filter_le _ _).trans
  apply card_biUnion_le_card_mul
  intro B _
  split
  · exact (card_insert_le _ _).trans (by rw [card_singleton])
  rw [card_singleton]
  decide

theorem piece_origin (ha : A ∈ pieces S f x) : ∃ B ∈ S, A ⊆ B ∧
    (x ∉ B ∨ (∀ z ∈ A, f z < f x) ∨ (∀ z ∈ A, f x < f z)) ∧
    (x ∈ B → ∀ z ∈ A, f z < f x → A = left B f x) := by
  obtain ⟨_,B,hb,hc⟩ := pieces_mem.mp ha
  refine ⟨B,hb,?_⟩
  rcases hc with ⟨hn,rfl⟩ | ⟨_,rfl | rfl⟩
  · exact ⟨Subset.rfl,Or.inl hn,fun hh => (hn hh).elim⟩
  · exact ⟨filter_subset _ _,Or.inr (Or.inl (fun _ he => (mem_filter.mp he).2)),
      fun _ _ _ _ => rfl⟩
  exact ⟨filter_subset _ _,Or.inr (Or.inr (fun _ he => (mem_filter.mp he).2)),
    fun _ _ he he' => (not_lt_of_ge (mem_filter.mp he).2.le he').elim⟩

theorem Chart.piece_live (h : Chart P S f) (ha : A ∈ pieces S f x) :
    A ⊆ P.taxa.erase x := by
  obtain ⟨B,hb,hi,hs,_⟩ := piece_origin ha
  intro i hin
  refine mem_erase.mpr ⟨?_,h.inside _ hb (hi hin)⟩
  intro he
  subst i
  rcases hs with hs | hs | hs
  · exact hs (hi hin)
  · exact lt_irrefl _ (hs _ hin)
  exact lt_irrefl _ (hs _ hin)

theorem Chart.in_piece (h : Chart P S f) (hr : Reduced P) (hy : y ∈ P.taxa.erase x) :
    ∃ A ∈ pieces S f x, y ∈ A := by
  obtain ⟨hne,hyp⟩ := mem_erase.mp hy
  obtain ⟨B,hb,hyb⟩ := h.cover _ hyp
  by_cases hx : x ∈ B
  · have he : f y ≠ f x := fun e => hne (h.unique hr hb hyb hx e)
    rcases lt_or_gt_of_ne he with he | he
    · have hi : y ∈ left B f x := mem_filter.mpr ⟨hyb,he⟩
      exact ⟨_,pieces_mem.mpr ⟨⟨_,hi⟩,B,hb,Or.inr ⟨hx,Or.inl rfl⟩⟩,hi⟩
    have hi : y ∈ right B f x := mem_filter.mpr ⟨hyb,he⟩
    exact ⟨_,pieces_mem.mpr ⟨⟨_,hi⟩,B,hb,Or.inr ⟨hx,Or.inr rfl⟩⟩,hi⟩
  exact ⟨B,pieces_mem.mpr ⟨⟨_,hyb⟩,B,hb,Or.inl ⟨hx,rfl⟩⟩,hyb⟩

theorem Chart.piece_apart (h : Chart P S f) (ha : A ∈ pieces S f x)
    (hb : B ∈ pieces S f x) (hya : y ∈ A) (hyb : y ∈ B) : A = B := by
  obtain ⟨_,C,hc,hA⟩ := pieces_mem.mp ha
  obtain ⟨_,D,hd,hB⟩ := pieces_mem.mp hb
  have hit {Y U : Finset ℕ} (h : (x ∉ U ∧ Y = U) ∨
      (x ∈ U ∧ (Y = left U f x ∨ Y = right U f x))) (hy : y ∈ Y) : y ∈ U := by
    rcases h with ⟨_,rfl⟩ | ⟨_,rfl|rfl⟩
    · exact hy
    · exact (mem_filter.mp hy).1
    exact (mem_filter.mp hy).1
  have hi := h.apart _ hc _ hd y (hit hA hya) (hit hB hyb)
  subst D
  rcases hA with ⟨hn,rfl⟩ | ⟨hn,rfl | rfl⟩ <;>
    rcases hB with ⟨hn',rfl⟩ | ⟨hn',rfl | rfl⟩ <;> try contradiction
  all_goals try rfl
  · exact (lt_asymm (mem_filter.mp hya).2 (mem_filter.mp hyb).2).elim
  exact (lt_asymm (mem_filter.mp hyb).2 (mem_filter.mp hya).2).elim

theorem Chart.extreme_hit (h : Chart P S f) (ha : A ∈ pieces S f x)
    (ht : t ∈ P.rows) (hy : y ∈ A) (hs : sib t x y) :
    sib t x (leastAt A f) ∨ sib t x (lastAt A f) := by
  obtain ⟨B,hb,hi,he,_⟩ := piece_origin ha
  have hne : A.Nonempty := ⟨y,hy⟩
  have hl : leastAt A f ∈ A ∧ ∀ b ∈ A, f (leastAt A f) ≤ f b := by
    rw [leastAt,dite_eq_left hne];exact (exists_min_image A f hne).choose_spec
  have hu : lastAt A f ∈ A ∧ ∀ b ∈ A, f b ≤ f (lastAt A f) := by
    rw [lastAt,dite_eq_left hne];exact (exists_max_image A f hne).choose_spec
  let a := leastAt A f
  let b := lastAt A f
  change sib t x a ∨ sib t x b
  by_contra! hn
  have hl' := h.order _ hb a (hi hl.1) _ (hi hy) (hl.2 y hy) t ht
  have hu' := h.order _ hb y (hi hy) b (hi hu.1) (hu.2 y hy) t ht
  have hC : ∃ C ∈ t, y ∈ C ∧ a ∉ C := by
    by_contra! hh
    exact hn.1 (hs.trans fun C hc => ⟨hh _ hc,hl' _ hc⟩)
  have hD : ∃ D ∈ t, b ∈ D ∧ y ∉ D := by
    by_contra! hh
    exact hn.2 (hs.trans fun D hd => ⟨hu' _ hd,hh _ hd⟩)
  obtain ⟨C,hc,hyc,hac⟩ := hC
  obtain ⟨D,hd,hbd,hyd⟩ := hD
  obtain ⟨hxB,hax,hxb⟩ := h.interval _ ht _ hc _ hd _ hb a (hi hl.1) b (hi hu.1)
    (hl.2 b hu.1) hac (hu' _ hc hyc) hbd x ((hs C hc).mpr hyc)
    (fun hx => hyd ((hs D hd).mp hx))
  rcases he with he | he | he
  · exact he hxB
  · exact not_lt_of_ge hxb (he _ hu.1)
  exact not_lt_of_ge hax (he _ hl.1)


theorem Chart.rise_position {u' : Selection} (h : Chart P S f) (ht : t ∈ P.rows)
    (ha : A ∈ pieces S f x) (hi : u' A ∈ A) (hn : ¬ sib t x (u' A))
    (hgain : (gains t x f u' A).Nonempty) :
    ∃ U ∈ S, A = (if x ∈ U then left U f x else U) ∧
      ∃ C ∈ t, x ∈ C ∧ ∀ D ∈ t, x ∈ D → D ⊆ C → splits D U := by
  let i := u' A
  obtain ⟨y,hy⟩ := hgain
  obtain ⟨hy',hle,hs⟩ := mem_filter.mp hy
  obtain ⟨_,U,hu,hU⟩ := pieces_mem.mp ha
  have hsub : A ⊆ U := by
    rcases hU with ⟨_,rfl⟩ | ⟨_,rfl|rfl⟩
    · exact Subset.rfl
    · exact filter_subset _ _
    exact filter_subset _ _
  have hbefore := h.order U hu i (hsub hi) y (hsub hy') hle.le t ht
  have hex : ∃ C ∈ t, x ∈ C ∧ i ∉ C := by
    by_contra! hh
    exact hn fun C hc => ⟨hh _ hc,fun h0 => (hs C hc).mpr (hbefore C hc h0)⟩
  obtain ⟨C,hc,hx,hiC⟩ := hex
  refine ⟨U,hu,?_,C,hc,hx,?_⟩
  · rcases hU with ⟨he,rfl⟩ | ⟨he,rfl|rfl⟩
    · exact (ite_eq_right he).symm
    · exact (ite_eq_left he).symm
    exact (hiC (h.order _ hu x he i (hsub hi) (mem_filter.mp hi).2.le t ht C hc hx)).elim
  intro D hd hdx hdc
  exact ⟨i,hsub hi,y,hsub hy',fun hh => hiC (hdc hh),(hs D hd).mp hdx⟩

theorem Chart.unique_rise {R : Row} {u' : Selection} {W : Finset ℕ}
    (h : Chart P S f) (hp : good P) (hr : R ⊆ pieces S f x)
    (hg : ∀ A ∈ R, u' A ∈ A) (ht : t ∈ uncovered P x W R u') :
    (rising t x f R u').card ≤ 1 := by
  obtain ⟨ht',hno⟩ := mem_filter.mp ht
  have none (A : Finset ℕ) (ha : A ∈ R) : ¬sib t x (u' A) := by
    intro hh
    exact hno ⟨_,mem_union_right _ (mem_image_of_mem _ ha),hh⟩
  apply card_le_one_iff.mpr
  intro A B hA hB
  obtain ⟨ha,ha'⟩ := mem_filter.mp hA
  obtain ⟨hb,hb'⟩ := mem_filter.mp hB
  obtain ⟨U,hU,heA,C,hc,hxC,hc'⟩ :=
    h.rise_position ht' (hr ha) (hg A ha) (none _ ha) ha'
  obtain ⟨V,hV,heB,D,hd,hxD,hd'⟩ :=
    h.rise_position ht' (hr hb) (hg B hb) (none _ hb) hb'
  have heq : U = V := by
    rcases (hp.2.2 _ ht').2 C hc D hd with he | he | he
    · exact (disjoint_left.mp he hxC hxD).elim
    · exact h.single t ht' C hc U hU V hV (hc' C hc hxC Subset.rfl) (hd' C hc hxC he)
    exact h.single t ht' D hd U hU V hV (hc' D hd hxD he) (hd' D hd hxD Subset.rfl)
  rw [heA,heB,heq]

end TemporalRefinement
