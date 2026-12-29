module

public import TemporalRefinement.Algorithm
public import TemporalRefinement.Chart
public import TemporalRefinement.Markers
public import TemporalRefinement.Patterns

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}


theorem pair_free {a : Link} (ha : a ∈ freePairs P) : Shared P a.1 a.2 :=
  (mem_filter.mp ha).2

theorem no_pairs (hn : ¬ (freePairs P).Nonempty) : Reduced P := by
  intro x y h
  exact hn ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩,h⟩⟩

theorem selection_valid (he : e ∈ selections m P k) :
    Move m P e.1 e.2 ∧ e.2.card - 1 ≤ k := by
  rw [selections] at he
  split at he
  next h =>
    rw [mem_singleton.mp he]
    exact ⟨(pair_free (show chooseOne _ h ∈ freePairs P from
      (exists_min_image _ OrderCode.key h).choose_spec.1)).move m,by simp⟩
  split at he
  · exact options_valid he
  exact (notMem_empty _ he).elim

theorem selection_exists (hp : good P) (hn : 2 ≤ P.taxa.card) (hs : Plays m P k) :
    ∃ a ∈ selections m P k, Plays m (restrict P a.1) (k - (a.2.card - 1)) := by
  rw [selections]
  by_cases h : (freePairs P).Nonempty
  · rw [dite_eq_left h]
    have hfree := pair_free (show chooseOne _ h ∈ freePairs P from
      (exists_min_image _ OrderCode.key h).choose_spec.1)
    refine ⟨_,mem_singleton_self _,?_⟩
    simpa using (shared_play hp hfree).mp hs
  have hr := no_pairs h
  rw [dite_eq_right h,ite_eq_left (chart_size hr hn (picks_to_network hp hs))]
  exact rank_branch hp hr hn (chart_exists hr) hs

theorem plan_executes (hs : plan ∈ plans m n P k) : Executes m P k plan := by
  induction n generalizing P k plan with
  | zero => simp [plans] at hs
  | succ i ih =>
    rw [plans] at hs
    split at hs
    next he =>
      rw [mem_singleton.mp hs]
      exact .done he
    obtain ⟨⟨x,D⟩,hx,hd⟩ := mem_biUnion.mp hs
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hd
    obtain ⟨hm,hc⟩ := selection_valid hx
    exact .pick hm (ih hs') (Nat.sub_add_cancel hc).le

theorem plan_complete (hp : good P) (hn : P.taxa.card ≤ n) (hs : Plays m P k) :
    (plans m n P k).Nonempty := by
  induction n generalizing P k with
  | zero =>
    have := card_pos.mpr hp.1
    omega
  | succ i ih =>
    rw [plans]
    by_cases ht : P.taxa.card = 1
    · rw [ite_eq_left ht]
      exact singleton_nonempty _
    rw [ite_eq_right ht]
    have := card_pos.mpr hp.1
    obtain ⟨a,ha,hq⟩ := selection_exists hp (by omega) hs
    have hm := (selection_valid ha).1
    have hlt : (restrict P a.1).taxa.card ≤ i := by
      rw [restrict_taxa,card_erase_of_mem hm.live]
      omega
    obtain ⟨s,hp'⟩ := ih (hm.good hp) hlt hq
    exact ⟨_,mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ hp'⟩⟩

theorem rank_search (hp : good P) (m : Bool) (k : ℕ) :
    (plans m P.taxa.card P k).Nonempty ↔ Feasible m P k := by
  constructor
  · rintro ⟨plan,hs⟩
    have h := plan_executes hs
    obtain ⟨G,hg⟩ := h.output
    exact ⟨G,written_witness hp h hg⟩
  intro hf
  exact plan_complete hp (le_refl _) (network_to_picks hp hf)

theorem optimal_exists (hp : good P) :
    (∃ s, optimal m P k s) ↔ Feasible m P k := by
  constructor
  · rintro ⟨s,j,hj,_,_⟩
    obtain ⟨hj',hj''⟩ := mem_filter.mp hj
    have hle := Nat.le_of_lt_succ (mem_range.mp hj')
    obtain ⟨G,hg,hk,hd⟩ := (rank_search hp m j).mp hj''
    exact ⟨G,hg,hk.trans hle,hd⟩
  intro hf
  have hb : k ∈ affordable m P k := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_self _),(rank_search hp m k).mpr hf⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image (affordable m P k) id ⟨k,hb⟩
  obtain ⟨s,hs⟩ := (mem_filter.mp hj).2
  exact ⟨s,j,hj,hs,hmin⟩

theorem optimal_written (ho : optimal m P k plan) : ∃ G, Written m P.taxa plan G := by
  obtain ⟨_,_,hs,_⟩ := ho
  exact (plan_executes hs).output

theorem optimal_network (hp : good P) (ho : optimal m P k plan) (hw : Written m P.taxa plan G) :
    valid m G P.taxa ∧ (∀ t ∈ P.rows, Displays G P.taxa t) ∧ rank G ≤ k ∧
      ∀ r, Feasible m P r → rank G ≤ r := by
  obtain ⟨j,hj,hs,hmin⟩ := ho
  obtain ⟨hv,hk,hd⟩ := written_witness hp (plan_executes hs) hw
  have hle := hk.trans (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1))
  refine ⟨hv,hd,hle,?_⟩
  intro r hr
  rcases le_total k r with he | he
  · exact hle.trans he
  exact hk.trans (hmin r (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le he),(rank_search hp m r).mpr hr⟩))

theorem bottom_cap {m : Bool} {P : Profile} {t : Row} {k : ℕ}
    (hp : good P) (hn : 2 ≤ P.taxa.card) (hr : Reduced P) (ht : t ∈ P.rows) (hf : Feasible m P k) :
    (bottoms P.taxa t).card ≤ 2*k := by
  have hnt : P.taxa.Nonempty := card_pos.mp (by omega)
  replace hp : good P := ⟨hnt,hp.2⟩
  exact bottom_play hp hr ht (network_to_picks hp hf)

end TemporalRefinement
