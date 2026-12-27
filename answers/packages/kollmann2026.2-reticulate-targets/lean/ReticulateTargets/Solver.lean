module

public import ReticulateTargets.Search

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

variable {N : Network} {surv tc : Bool} {q : Network.Family}
open Network

def Hits (N : Network) (F : Finset (List Pair)) (T : Finset Network) (surv : Bool) :=
  ∀ M ∈ T, ∃ S ∈ F, Reduced N M S surv

/-- The finite recurrence for a residual demand set. -/
lemma feasible_iff (N : Network) (surv tc : Bool) (k : ℕ) (T : Finset Network) :
    feasible N surv tc k T ↔
      ∃ F ⊆ N.candidates tc, F.card ≤ k ∧ Hits N F T surv := by
  induction k generalizing T with
  | zero =>
    rw [feasible]
    constructor
    · rintro rfl
      exact ⟨∅,empty_subset _,by simp,by simp [Hits]⟩
    rintro ⟨F,_,h,hh⟩
    have e : F = ∅ := by simpa using h
    subst F
    exact eq_empty_of_forall_notMem fun M hm => by simpa using hh M hm
  | succ k ih =>
    rw [feasible]
    constructor
    · rintro (rfl|⟨M,_,S,hs,_,r⟩)
      · exact ⟨∅,empty_subset _,by simp,by simp [Hits]⟩
      obtain ⟨F,hf,hc,he⟩ := (ih _).mp r
      refine ⟨insert S F,insert_subset hs hf,(card_insert_le _ _).trans
        (Nat.succ_le_succ hc),?_⟩
      intro X hx
      by_cases p : Reduced N X S surv
      · exact ⟨S,mem_insert_self _ _,p⟩
      obtain ⟨s,hq,hr⟩ := he X (mem_filter.mpr ⟨hx,p⟩)
      exact ⟨s,mem_insert_of_mem hq,hr⟩
    rintro ⟨F,hf,hc,he⟩
    rcases T.eq_empty_or_nonempty with e|⟨M,hm⟩
    · exact .inl e
    obtain ⟨S,hs,hr⟩ := he M hm
    refine .inr ⟨M,hm,S,hf hs,hr,(ih _).mpr
      ⟨F.erase S,(erase_subset _ _).trans hf,?_,?_⟩⟩
    · have := card_erase_lt_of_mem hs
      omega
    intro X hx
    obtain ⟨tm,hn⟩ := mem_filter.mp hx
    obtain ⟨s,hq,hr'⟩ := he X tm
    exact ⟨s,mem_erase.mpr ⟨fun e => hn (e ▸ hr'),hq⟩,hr'⟩

namespace Proof

/-- Exact budget recurrence for a target family (`thm:search`). -/
theorem exact_search (N : Network) (h : N.Binary) (q : Family) (surv tc : Bool) (k : ℕ) :
    feasible N surv tc k (N.queries q) ↔
    ∃ F, N.Covers q F surv tc ∧ F.card ≤ k := by
  rw [feasible_iff]
  simp only [covers_iff h,Answers,Hits]
  exact exists_congr fun _ => by tauto

/-- Freedom to choose an outstanding target (`thm:search`). -/
theorem pivot_rule (N : Network) (surv tc : Bool) (k : ℕ)
    (T : Finset Network) (M : Network) (hm : M ∈ T) :
    feasible N surv tc (k+1) T ↔
    ∃ S ∈ N.candidates tc, Reduced N M S surv ∧ feasible N surv tc k (residual N S T surv) := by
  constructor
  · intro h
    obtain ⟨F,hf,hc,he⟩ := (feasible_iff _ _ _ _ _).mp h
    obtain ⟨S,hs,hr⟩ := he M hm
    refine ⟨S,hf hs,hr,(feasible_iff _ _ _ _ _).mpr
      ⟨F.erase S,(erase_subset _ _).trans hf,?_,?_⟩⟩
    · have := card_erase_lt_of_mem hs
      omega
    intro X hx
    obtain ⟨tm,hn⟩ := mem_filter.mp hx
    obtain ⟨s,hq,hr'⟩ := he X tm
    exact ⟨s,mem_erase.mpr ⟨fun e => hn (e ▸ hr'),hq⟩,hr'⟩
  intro h
  rw [feasible]
  exact .inr ⟨M,hm,h⟩

/-- Finiteness through individual hits (`thm:search`). -/
theorem unrestricted_finite (N : Network) (h : N.Binary) (q : Family) (surv tc : Bool) :
    (∃ F, N.Covers q F surv tc) ↔
      ∀ M ∈ N.queries q, ∃ S ∈ N.candidates tc, Reduced N M S surv := by
  constructor
  · rintro ⟨F,hf⟩ M hm
    obtain ⟨hs,hh⟩ := (covers_iff h q F surv tc).mp hf
    obtain ⟨S,he,hr⟩ := hh M hm
    exact ⟨S,hs he,hr⟩
  intro hh
  exact ⟨_,(covers_iff h _ _ _ _).mpr ⟨Subset.rfl,hh⟩⟩

/-- Least successful budget for the full family (`thm:search`). -/
theorem exact_minimum (N : Network) (h : N.Binary) (surv tc : Bool) (k : ℕ) :
    Optimal N surv tc k ↔
    feasible N surv tc k (N.queries .all) ∧
      ∀ j < k, ¬ feasible N surv tc j (N.queries .all) := by
  simp only [exact_search _ h,covers_all]
  constructor
  · rintro ⟨⟨F,hf,hk⟩,lo⟩
    exact ⟨⟨F,hf,hk.le⟩,fun j hj ⟨G,hg,hc⟩ => hj.not_ge ((lo _ hg).trans hc)⟩
  rintro ⟨⟨F,hf,hk⟩,lo⟩
  have low (G) (hg : Cover N G surv tc) : k ≤ G.card :=
    le_of_not_gt fun e => lo _ e ⟨G,hg,le_rfl⟩
  exact ⟨⟨F,hf,hk.antisymm (low _ hf)⟩,low⟩

end Proof

lemma finite_iff (h : N.Binary) (tc : Bool) :
    FiniteCover N tc ↔
    ∀ M, N.Display M → ∃ S, N.SequenceOK tc S ∧ Reduced N M S false := by
  simp only [FiniteCover, ← covers_all, Proof.unrestricted_finite N h,queries,mem_filter,
    Family.accept,and_true,mem_outputs h,mem_candidates]

end
end ReticulateTargets
