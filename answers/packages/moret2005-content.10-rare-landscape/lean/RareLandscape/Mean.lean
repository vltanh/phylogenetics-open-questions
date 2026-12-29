module

public import RareLandscape.Min

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V]

omit [Fintype S] in
lemma metric_const (T : Tree X V) (d : S → S → ℝ) (hd : IsDistance d) (g : S) :
    Parsimony T d (fun _ => g) = 0 := by
  simpa [(hd.2.1 g g).mpr rfl] using two_state_cost T d hd (fun _ => false) g g

lemma metric_edge (P : Truth S X V) (T : Tree X V) (d : S → S → ℝ)
    (hd : IsDistance d) (e : V × V) (g h : S) :
    Parsimony T d (EdgePattern P.topology e g h) = d g h * EdgeCut P T e := by
  classical
  unfold EdgePattern
  simpa [EdgeCut] using
    two_state_cost T d hd (fun x => decide (IsBelow P.topology e.2 x)) g h

instance : RightZero.NeBot := inferInstanceAs (𝓝[>] (0:ℝ)).NeBot

lemma right_tends : Tendsto id RightZero (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
lemma right_pos : ∀ᶠ ε in RightZero, 0 < ε := self_mem_nhdsWithin

lemma right_interval {p : ℝ → Prop} (h : ∀ᶠ x in RightZero, p x) :
    ∃ δ > 0, ∀ x : ℝ, 0 < x → x < δ → p x := by
  obtain ⟨δ,hδ,hd⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp h
  exact ⟨δ,hδ,fun x hx h => hd ⟨hx,h⟩⟩

lemma err_bound {I : Type*} {l : Filter I} {ε f : I → ℝ} {n : ℕ}
    (hp : ∀ᶠ i in l, 0 < ε i) (h : Err l ε n f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, |f i| ≤ C * (ε i) ^ n := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,hb.bound] with i hi hb'
  simpa [Real.norm_eq_abs,abs_of_pos hi] using hb'

variable [Fintype X] [DecidableEq X] [DecidableEq S]

/-- Theorem 2, the weighted cut expansion of expected parsimony. -/
theorem mean_parsimony (P : Truth S X V) (T : Tree X V) (d : S → S → ℝ)
    (hd : IsDistance d) :
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ ε, 0 < ε → ε < δ →
      |MeanParsimony P T d ε - MeanParsimony P P.topology d ε -
        ε * ParsimonySlope P T d| ≤ C * ε ^ 2 := by
  let u := fun y => Parsimony T d y - Parsimony P.topology d y
  have hh := law_lin P.topology P.pi P.generator (fun _ => P.scale) right_tends
    (fun _ _ => bnd_const _ _) u
  have h₁ : Lin RightZero id (fun ε => MeanParsimony P T d ε -
      MeanParsimony P P.topology d ε) 0 (fun _ => ParsimonySlope P T d) := by
    convert hh using 1
    · simp [MeanParsimony,TrueLaw,u,mul_sub,sum_sub_distrib]
    · simp [u,metric_const _ _ hd]
    · funext ε
      unfold ParsimonySlope
      refine sum_congr rfl fun e he => ?_
      simp only [mul_sum,sum_mul,u,metric_edge _ _ _ hd,edge_cut_one P e he,Nat.cast_one]
      exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  obtain ⟨C,hC,h⟩ := err_bound (ε := id) right_pos h₁.rem
  obtain ⟨δ,hδ,hb⟩ := right_interval h
  exact ⟨C,δ,hδ,hC.le,by simpa using hb⟩

end RareLandscapeProof
