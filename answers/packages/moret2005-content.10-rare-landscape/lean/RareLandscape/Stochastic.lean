module

public import RareLandscape.StochasticBase

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

lemma fit_short_pos {S X V : Type*} [Fintype S] [DecidableEq V] [DecidableEq S]
    (P : Truth S X V) (F : Fit S P.pi) (g h : S) :
    ∀ᶠ u in RightZero, 0 < Transition F.Q u g h := by
  have hl := transition_lead P F g h right_tends (bnd_const _ 1)
  obtain ⟨C,hC,hb⟩ := err_bound (ε := id) right_pos hl.rem
  filter_upwards [right_pos,hb,right_tends.eventually
    (gt_mem_nhds (div_pos (coeff_pos P F g h) hC))] with u hu herr hu'
  have hco : u * C < JumpCoefficient F.Q g h := (lt_div_iff₀ hC).mp hu'
  have hlt := mul_lt_mul_of_pos_left hco (pow_pos hu (JumpDistance F.Q g h))
  simp only [id_eq,one_pow,mul_one,pow_succ] at herr
  linarith [(abs_le.mp herr).1]

lemma long_edge_bound {S X V : Type*} [Fintype S] [DecidableEq V] [DecidableEq S]
    (P : Truth S X V) (F : Fit S P.pi) (u c : ℝ)
    (hc : ∀ g h, c * P.pi h ≤ Transition F.Q u g h)
    (t : ℝ) (ht : u ≤ t) (g h : S) :
    c * P.pi h ≤ Transition F.Q t g h := by
  calc
    _ = (∑ i, Transition F.Q (t-u) g i) * (c * P.pi h) := by
      rw [transition_row _ F.rate,one_mul]
    _ ≤ ∑ i, Transition F.Q (t-u) g i * Transition F.Q u i h := by
      rw [sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i h)
        (transition_nonneg _ F.rate _ (sub_nonneg.mpr ht) g i)
    _ = _ := by rw [← transition_add,sub_add_cancel]

/-- `lem:reset` Total length bounded away from zero forces uniform nonconstant mass. -/
theorem fit_const_gap {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (hs : 2 ≤ Fintype.card S)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : Times V, NonnegTimes T t → δ ≤ Length T t →
      (∑ g, FittedLaw P F T t (fun _ => g)) ≤ 1 - c := by
  let : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hs
  have ha : ∀ᶠ u in RightZero, ∀ g h, 0 < Transition F.Q u g h :=
    eventually_all.mpr (fun g => eventually_all.mpr (fit_short_pos P F g))
  have hd : 0 < (T.arcs.card : ℝ) + 1 := by positivity
  obtain ⟨u,hu,hp,hub⟩ := (right_pos.and (ha.and
    (right_tends.eventually (gt_mem_nhds (div_pos hδ hd))))).exists
  have hsmall : u * ((T.arcs.card : ℝ) + 1) < δ := (lt_div_iff₀ hd).mp hub
  let f := fun p : S × S => Transition F.Q u p.1 p.2 / P.pi p.2
  let c := univ.inf' univ_nonempty f
  have hc : 0 < c := (lt_inf'_iff _).mpr fun i _ => div_pos (hp _ _) (P.positive _)
  have hbase (g h) : c * P.pi h ≤ Transition F.Q u g h :=
    (le_div_iff₀ (P.positive h)).mp (inf'_le f (mem_univ (g,h)))
  refine ⟨c * (1 - ∑ g, P.pi g ^ 2), mul_pos hc (sub_pos.mpr (collision_lt_one P hs)), ?_⟩
  intro t ht hlen
  have hex : ∃ e ∈ T.arcs, u ≤ t e := by
    by_contra! h
    have he : Length T t ≤ (T.arcs.card : ℝ) * u := by
      rw [Length,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun e he => (h e he).le
    linarith
  obtain ⟨e,he,hue⟩ := hex
  exact tree_const_gap P T (fitMatrix F.Q t)
    (fun b _ => transition_row _ F.rate (t b))
    (fun b hb => transition_nonneg _ F.rate _ (ht b hb))
    (fun b _ => transition_stationary _ _ (fit_stationary P F) (t b))
    e he c hc (long_edge_bound P F u c hbase _ hue)

end RareLandscapeProof
