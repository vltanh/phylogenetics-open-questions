module
public import TemporalRefinement.Results
public import TemporalRefinement.Switchings
public import TemporalRefinement.Star

public noncomputable section
namespace TemporalRefinementChallenge
open TemporalRefinement
open scoped BigOperators
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem bottom_below {X : Finset ℕ} {t : Row} {C : Finset ℕ}
    (hX : X.Nonempty) (ht : ∀ D ∈ t, 2 ≤ D.card)
    (hc : C ∈ hierarchy X t) (hsize : 2 ≤ C.card) :
    ∃ B ∈ bottoms X t, B ⊆ C :=
  TemporalRefinement.bottom_below hX ht hc hsize

theorem polytomy_cap {X : Finset ℕ} {t : Row} (hp : good ⟨X,{t}⟩) :
    (polytomies X t).card ≤ (bottoms X t).card * depth X t :=
  TemporalRefinement.polytomy_cap hp

theorem depth_bound_from_bottom_cap {X : Finset ℕ} {t : Row} {k : ℕ}
    (hp : good ⟨X,{t}⟩) (hb : (bottoms X t).card ≤ 2*k) :
    (polytomies X t).card ≤ 2*k*depth X t :=
  TemporalRefinement.depth_bound_from_bottom_cap hp hb

theorem search_nodes_eq_sum (R d : ℕ) :
    searchNodes R d = ∑ i ∈ Finset.range (d+1), R^i :=
  TemporalRefinement.search_nodes_eq_sum R d

theorem bounded_choice_certificate (rows : Finset α) (choices : α → Finset β)
    (Valid : Finset β → Prop) (bound R : ℕ) (hR : ∀ r ∈ rows, (choices r).card ≤ R)
    (h0 : Valid ∅)
    (hno : ¬ ∃ W, Valid W ∧ W.card ≤ bound ∧ ∀ r ∈ rows, Covered choices W r) :
    ∃ S ⊆ rows, S.Nonempty ∧ S.card ≤ searchNodes R bound ∧
      ¬ ∃ W, Valid W ∧ W.card ≤ bound ∧ ∀ r ∈ S, Covered choices W r :=
  TemporalRefinement.bounded_choice_certificate rows choices Valid bound R hR h0 hno

theorem parent_choice_bound {ι : Type*} (R : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ R, 1 ≤ d i) :
    (∏ i ∈ R, d i) ≤ 2^(∑ i ∈ R, (d i-1)) :=
  TemporalRefinement.parent_choice_bound R d hd

theorem switching_count_valid {binary : Bool} {N : Graph} {X : Finset ℕ}
    (hv : valid binary N X) : (allSwitchings N).card ≤ 2^(rank N) :=
  TemporalRefinement.switching_count_valid hv

theorem switching_cover_bound {binary : Bool} {P : Profile} {k : ℕ} {N : Graph}
    (hv : valid binary N P.taxa) (hk : rank N ≤ k)
    (hdisplay : ∀ t ∈ P.rows, Displays N P.taxa t) :
    ∃ R : Finset Row, R.card ≤ 2^k ∧ ∀ t ∈ P.rows, ∃ C ∈ R, t ⊆ C :=
  TemporalRefinement.switching_cover_bound hv hk hdisplay

theorem profile_certificate_from_lists {binary : Bool} (P : Profile) (k R : ℕ)
    (choices : Row → Finset Row) (hbound : ∀ t ∈ P.rows, (choices t).card ≤ R)
    (hrefines : ∀ t ∈ P.rows, ∀ u ∈ choices t, t ⊆ u)
    (hrecovers : ∀ N, valid binary N P.taxa → rank N ≤ k → ∀ t ∈ P.rows,
      Displays N P.taxa t → ∃ u ∈ choices t, switchingRows N P.taxa u)
    (h0 : ∃ N, valid binary N P.taxa ∧ rank N ≤ k)
    (hbad : ¬ Feasible binary P k) :
    ∃ S ⊆ P.rows, S.Nonempty ∧ S.card ≤ searchNodes R (2^k) ∧
      ¬ Feasible binary { P with rows := S } k :=
  TemporalRefinement.profile_certificate_from_lists P k R choices hbound hrefines hrecovers h0 hbad

theorem star_center_cover_card {m : ℕ} (D : Finset (Option (Fin m))) (h : StarCover none D) :
    m ≤ D.card :=
  TemporalRefinement.star_center_cover_card D h

theorem star_donor_cover_card {m : ℕ} (hm : 2 ≤ m) (j : Fin m)
    (D : Finset (Option (Fin m))) (h : StarCover (some j) D) :
    3 ≤ D.card :=
  TemporalRefinement.star_donor_cover_card hm j D h

theorem star_donor_cover_three {m : ℕ} {j a b : Fin m}
    (ha : a ≠ j) (hb : b ≠ j) (hab : a ≠ b) :
    StarCover (some j) {none, some a, some b} :=
  TemporalRefinement.star_donor_cover_three ha hb hab

theorem star_first_pick_exceeds_binary_cap {m : ℕ} (hm : 3 ≤ m)
    (pick : Option (Fin m)) (D : Finset (Option (Fin m))) (h : StarCover pick D) :
    2 < D.card :=
  TemporalRefinement.star_first_pick_exceeds_binary_cap hm pick D h

end TemporalRefinementChallenge
