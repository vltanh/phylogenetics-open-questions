import WeightedConversion.FrontierTerminal
import WeightedConversion.GeneralFinite

namespace WeightedConversion
namespace Frontier

variable {α : Type*} [DecidableEq α]

theorem root_lost_entry {S : Tree α} (R : History S) :
    General.lostEntries S R = (if R.project.isSome then 0 else 1) := by
  cases R with
  | loss S => simp [General.lostEntries,History.project]
  | tip a => simp [General.lostEntries,History.project]
  | dup R Q =>
    cases h : (merge R.project Q.project).isSome <;>
      simp [General.lostEntries,History.project,h]
  | split R Q =>
    cases h : (merge R.project Q.project).isSome <;>
      simp [General.lostEntries,History.project,h]

theorem root_forest_entries {S : Tree α} (Rs : Forest S) :
    (Rs.map (General.lostEntries S)).sum = deadRoots Rs := by
  induction Rs with
  | nil => rfl
  | cons R Rs ih => simp [root_lost_entry,deadRoots,ih]

theorem capped_root {S : Tree α} {Rs : Forest S} {F : List (Tree α)} {k cap : ℕ}
    (hr : Realizes Rs F k) (hcap : ForestCapped Rs cap) : k ≤ cap := by
  simpa only [root_forest_entries,hr.2] using hcap S

/-- Every accepted recurrence derivation constructs an actual forest at
exactly its stated cost. Matching is optimized using actual same-cell events. -/
theorem dp_sound {cap : ℕ} {d l c : ℝ} {S : Tree α} {F : List (Tree α)} {k : ℕ} {v : ℝ}
    (hS : S.unique) (h : Schedule cap d l c S F k v) :
    ∃ Rs : Forest S, Realizes Rs F k ∧ price Rs d l c = v := by
  revert hS
  induction h with
  | @leaf a F k hF hk =>
    intro hS
    exact terminal_realization a F k hF d l c
  | @split A B F J Ps Qs k q r vL vR hk hcut hroutes hseed hL hR ihL ihR =>
    intro hS
    obtain ⟨Ls,hLs,hPL⟩ := ihL hS.1
    obtain ⟨Rs,hRs,hPR⟩ := ihR hS.2.1
    obtain ⟨Us,hU,hD,hLoss⟩ := transition_realization hcut Ps Qs hroutes Ls Rs k r hLs hRs hseed
    refine ⟨Us,hU,?_⟩
    rw [price_split hS.2.2 Us Ls Rs _ _ hD hLoss d l c,hPL,hPR]
    rfl

/-- One live root and no anonymous roots is literally a single history. -/
theorem realizes_singleton {S G : Tree α} (Rs : Forest S) (h : Realizes Rs [G] 0) :
    ∃ R : History S, Rs = [R] ∧ Cone.OptionIso R.project (some G) := by
  have hlen := h.1.length_eq
  have hroot := root_count Rs
  have hdead := h.2
  have hn : Rs.length = 1 := by simp only [List.length_singleton] at hlen; omega
  cases Rs with
  | nil => simp at hn
  | cons R Rs =>
    have hz : Rs = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hn
      omega
    subst Rs
    refine ⟨R,rfl,?_⟩
    cases hp : R.project with
    | none => simp [deadRoots,hp] at hdead
    | some T =>
      have hh : List.Forall₂ Cone.Iso [T] [G] := by simpa [liveRoots,hp] using h.1
      cases hh with
      | cons hTG htail => simpa [Cone.OptionIso,hp] using hTG

/-- A root recurrence value has a literal source-history/pairing witness. -/
theorem root_sound {S G : Tree α} (hS : S.unique) {d l c v : ℝ}
    (h : v ∈ DPValues S G d l c) : v ∈ Cone.GeneralCosts S G d l c := by
  obtain ⟨Rs,hRs,hcost⟩ := dp_sound hS h
  obtain ⟨R,rfl,hR⟩ := realizes_singleton Rs hRs
  obtain ⟨P,hP⟩ := singleton_price_attained R d l c
  exact ⟨R,hR,P,(hP.trans hcost).symm⟩

/-- Every actual capped forest has a recurrence derivation of no larger
cost. The child forests and caps come from literal boundary extraction. -/
theorem dp_complete {cap : ℕ} (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (S : Tree α) : S.unique → ∀ (Rs : Forest S) (F : List (Tree α)) (k : ℕ),
      Realizes Rs F k → ForestCapped Rs cap →
      ∃ v : ℝ, Schedule cap d l c S F k v ∧ v ≤ price Rs d l c := by
  induction S with
  | leaf a =>
    intro hS Rs F k hr hcap
    refine ⟨General.cellCost d l c (leafNative F) k,
      Schedule.leaf (realizes_labels hr) (capped_root hr hcap),?_⟩
    exact terminal_lower_bound Rs F k hr d l c hd hl hc
  | fork A B ihA ihB =>
    intro hS Us F k hU hcap
    obtain ⟨J,Ps,Qs,q,h,t,r,Ls,Rs,hcut,hroutes,hL,hR,hbal,hseed,hD,hLoss,hcapL,hcapR⟩ :=
      transition_decomposition Us hU hcap
    obtain ⟨vL,hvL,hcostL⟩ := ihA hS.1 Ls (taskLive Ps) (taskDead Ps+r) hL hcapL
    obtain ⟨vR,hvR,hcostR⟩ := ihB hS.2.1 Rs (taskLive Qs) (taskDead Qs+r) hR hcapR
    refine ⟨General.transitionCost d l c q k r+vL+vR,
      Schedule.split (capped_root hU hcap) hcut hroutes hseed hvL hvR,?_⟩
    rw [price_split hS.2.2 Us Ls Rs _ _ hD hLoss d l c]
    have hlocal := General.transitionCost_le d l c hd hl hc q k r h t hbal
    linarith

theorem singleton_realizes {S G : Tree α} (R : History S)
    (h : Cone.OptionIso R.project (some G)) : Realizes [R] [G] 0 := by
  cases hp : R.project with
  | none => simp [hp,Cone.OptionIso] at h
  | some T =>
    have hi : Cone.Iso T G := by simpa [hp,Cone.OptionIso] using h
    refine ⟨?_,?_⟩
    · simpa [liveRoots,hp] using List.Forall₂.cons hi List.Forall₂.nil
    · simp [deadRoots,hp]

/-- Every unrestricted source competitor is dominated by a value of the
bounded root recurrence. This is where the all-weight witness bound is used. -/
theorem root_complete {S G : Tree α} (hS : S.unique) (R : History S)
    (P : WeightedConversion.Pairing R) (hp : Cone.OptionIso R.project (some G))
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ v : ℝ, v ∈ DPValues S G d l c ∧ v ≤ P.cost d l c := by
  have hLive : R.project ≠ none := by
    intro he
    simp [he,Cone.OptionIso] at hp
  have hsize : Cone.observedSize R.project = G.size := by
    simpa only [Cone.observedSize] using Cone.optionIso_size hp
  obtain ⟨Q,J,hQ,hcost,hD,hcap,hnodes⟩ :=
    General.bounded_capped_history hS R P hLive d l c hd hl hc
  have hQG : Cone.OptionIso Q.project (some G) := by simpa only [hQ] using hp
  have hforest : ForestCapped [Q] (2*G.size-1) := by
    intro U
    simpa [hsize] using hcap U
  obtain ⟨v,hv,hvle⟩ := dp_complete d l c hd hl hc S hS [Q] [G] 0
    (singleton_realizes Q hQG) hforest
  exact ⟨v,hv,le_trans hvle (le_trans (singleton_price_le Q J d l c) hcost)⟩

/-- The bounded frontier recurrence and the original unrestricted DLC
problem have the same attained least value. The witness is an actual finite
history with an injective same-cell occurrence-count pairing, not an oracle. -/
theorem exact_frontier_optimum (S G : Tree α) (hS : S.unique)
    (hG : G.labels ⊆ S.labels) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ v : ℝ, IsLeast (DPValues S G d l c) v ∧
      IsLeast (Cone.GeneralCosts S G d l c) v ∧
      ∃ R : History S, ∃ P : WeightedConversion.Pairing R,
        Cone.OptionIso R.project (some G) ∧ P.cost d l c = v := by
  obtain ⟨R,P,hR,hD,hmin⟩ := General.optimal_exists S G hS hG d l c hd hl hc
  obtain ⟨v,hv,hvle⟩ := root_complete hS R P hR d l c hd hl hc
  have hsource : v ∈ Cone.GeneralCosts S G d l c := root_sound hS hv
  have he : v = P.cost d l c := le_antisymm hvle (hmin.2 hsource)
  have hglobal : IsLeast (Cone.GeneralCosts S G d l c) v := by
    simpa only [he] using hmin
  have hdp : IsLeast (DPValues S G d l c) v :=
    ⟨hv,fun w hw => hglobal.2 (root_sound hS hw)⟩
  obtain ⟨Q,hQ,J,hQcost⟩ := hsource
  exact ⟨v,hdp,hglobal,Q,J,hQ,hQcost.symm⟩

end Frontier
end WeightedConversion
