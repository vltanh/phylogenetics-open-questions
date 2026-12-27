module

public import RareLandscape.Profile
public import RareLandscape.NNITie

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V I : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable [Fintype X] [DecidableEq X]
variable (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
variable {l : Filter I} {ε β : I → ℝ} {r : ℝ}
open Real

omit [Fintype X] [DecidableEq X] [DecidableEq S] in
lemma alternate_cost (T1 T2 : Tree X V) (a b : V)
    (hab : NNIChoices P.topology T1 T2 a b) (hT : T = T1 ∨ T = T2)
    (e : V × V) (he : e ∈ P.topology.arcs) (ha : Undirected a b e.1 e.2)
    (f : V × V) (hf : f ∈ P.topology.arcs) :
    EdgeCut P T f = if f = e then 2 else 1 := by
  classical
  have hs : ∃ u v, Switch P.topology T a b u v := by
    rcases hT with rfl|rfl
    · exact (switch_exists hab).1
    · exact (switch_exists hab).2
  obtain ⟨_,_,hu⟩ := hs
  let side := fun x => decide (IsBelow P.topology f.2 x)
  obtain ⟨C,_,h₀,h₁,hc,hx⟩ := edge_coloring P.topology f hf
  have hm : LeafMatch P.topology side C := by
    intro x
    simp [side,← hx x]
  have hs : numFlips P.topology C = 1 := by
    rw [← flip_card,true_flip P.topology f hf C h₀ h₁ hc,card_singleton]
  change CutCost T side = _
  rw [(switch_cut hu side C hm hs).1]
  have hh : C a = C b ↔ C e.1 = C e.2 := by
    rcases ha with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h']
    exact eq_comm
  simp only [hh]
  by_cases h : f = e
  · subst f
    simp [h₀,h₁]
  simp [h,hc e (mem_erase.mpr ⟨Ne.symm h,he⟩)]

omit [Fintype X] [DecidableEq X] [DecidableEq S] in
/-- A single true edge accounts for the entire slope of either NNI alternative. -/
theorem nni_penalty (T1 T2 : Tree X V) (a b : V)
    (hab : NNIChoices P.topology T1 T2 a b) (hT : T = T1 ∨ T = T2)
    (e : V × V) (he : e ∈ P.topology.arcs) (ha : Undirected a b e.1 e.2)
    (d : S → S → ℝ) :
    ParsimonySlope P T d = P.scale e * (∑ g, ∑ h, P.pi g * P.generator e g h * d g h) := by
  unfold ParsimonySlope
  rw [sum_eq_single_of_mem e he]
  · rw [alternate_cost P T T1 T2 a b hab hT e he ha e he]
    norm_num
  intro f hf h
  simp [alternate_cost P T T1 T2 a b hab hT e he ha f hf,h]

/-- The alternative coefficients tie and the fitted central length vanishes on the ε scale. -/
theorem nni_tie (T1 T2 : Tree X V) (a b : V) (hab : NNIChoices P.topology T1 T2 a b) :
    K P F T1 = K P F T2 ∧ CoeffMax P F T1 = CoeffMax P F T2 ∧
    ∀ T, T = T1 ∨ T = T2 → ∀ e ∈ T.arcs, Undirected a b e.1 e.2 →
      ∀ t : ℝ → Times V, NearOptimal P F T t →
      Tendsto (fun ε => t ε e / ε) RightZero (𝓝 0) := by
  obtain ⟨hK,hM⟩ := nni_measures P F T1 T2 a b hab
  refine ⟨hK,hM,fun U hU e he ha t ht => ?_⟩
  exact near_optimal_map P F U t ht (fun z => z e) (continuous_apply _)
    (fun _ _ h => h e he) _ (nni_center_zero P F T1 T2 a b hab U hU e he ha
      (exit_pos P F (truth_nontrivial P)))

/-- At equal leading costs the next coefficient gives the rescaled difference. -/
theorem profile_equal_K (U : Tree X V) (hK : K P F T = K P F U) :
    Tendsto (fun ε => (Profile P F T ε - Profile P F U ε) / ε)
      RightZero (𝓝 (CoeffMax P F T - CoeffMax P F U)) := by
  convert (profile_expansion P F T).sub (profile_expansion P F U) using 2
  · rw [hK]; ring
  · ring

/-- A strict lexicographic ranking of the coefficients persists at sufficiently small scales. -/
theorem profile_strict (U : Tree X V)
    (h : K P F T < K P F U ∨
      K P F T = K P F U ∧ CoeffMax P F U < CoeffMax P F T) :
    ∀ᶠ ε in RightZero, Profile P F U ε < Profile P F T ε := by
  rcases h with h|⟨hK,hM⟩
  · have h₀ := (profile_expansion P F T).sub (profile_expansion P F U)
    let c := C1 P + CoeffMax P F T - (C1 P + CoeffMax P F U) - 1
    have hb : ∀ᶠ ε in RightZero, log ε * (K P F U - K P F T) ≤ c :=
      (tendsto_atBot.mp (tendsto_log_nhdsGT_zero.atBot_mul_const (sub_pos.mpr h))) c
    filter_upwards [right_pos,hb,h₀.eventually_const_lt (sub_one_lt _)] with x hx hi hg
    rw [← sub_div, lt_div_iff₀ hx] at hg
    have hu := mul_le_mul_of_nonneg_right hi hx.le
    unfold c at hu
    linarith only [hu,hg]
  filter_upwards [right_pos,(profile_equal_K P F T U hK).eventually_const_lt
    (sub_pos.mpr hM)] with x hx hi
  exact sub_pos.mp ((div_pos_iff_of_pos_right hx).mp hi)

/-- A missing true split separates both population scores for all sufficiently short times. -/
theorem strict_of_cut (d : S → S → ℝ) (hd : IsDistance d)
    (hm : ∃ e ∈ P.topology.arcs, 1 < EdgeCut P T e) :
    ∀ᶠ ε in RightZero, MeanParsimony P P.topology d ε < MeanParsimony P T d ε ∧
      Profile P F T ε < Profile P F P.topology ε := by
  have hs := slope_pos_of_cut P T d hd hm
  obtain ⟨C,δ,hδ,_,h⟩ := mean_parsimony P T d hd
  have hu : Tendsto (fun x => C*x) RightZero (𝓝 0) := by simpa using right_tends.const_mul C
  filter_upwards [right_pos,right_tends.eventually_lt_const hδ,hu.eventually_lt_const hs,
    profile_strict P F P.topology T (Or.inl (K_strict_of_cut P F T hm))] with x hx hx' hl hP
  exact ⟨by linarith only [(abs_le.mp (h _ hx hx')).1,mul_lt_mul_of_pos_right hl hx],hP⟩

end RareLandscapeProof
