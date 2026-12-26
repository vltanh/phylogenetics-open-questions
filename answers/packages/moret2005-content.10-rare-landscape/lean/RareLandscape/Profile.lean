module

public import RareLandscape.Cluster
public import RareLandscape.ScalingPos

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V I : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable [Fintype X] [DecidableEq X]
variable (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
variable {l : Filter I} {ε β : I → ℝ} {r : ℝ}
open Real

omit [Fintype V] [Fintype X] [DecidableEq X] [DecidableEq S] in
include P in
lemma truth_nontrivial : 2 ≤ Fintype.card S := by
  classical
  obtain ⟨e,he⟩ := tree_arcs P.topology
  by_contra! hh
  have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hz (g : S) : P.generator e g g = 0 := by
    have t := (P.rate e he).2 g
    rw [sum_eq_single_of_mem g (mem_univ g)] at t
    · exact t
    exact fun i _ hi => False.elim (hi (Subsingleton.elim _ _))
  have h := P.exits_pos e he
  simp [ExitRate,hz] at h

/-- Attainment of the order-ε maximum, including possible boundary points. -/
theorem maximizer_exists : ∃ z : Times V, Maximizer P F T z := by
  obtain ⟨t,ht⟩ := near_exists P F T
  obtain ⟨C,hC,hb⟩ := near_bound P F T (truth_nontrivial P) t ht
  have hh (n : ℕ) := (right_pos.and
    ((right_tends.eventually_lt_const (by positivity : (0:ℝ) < 1/((n:ℝ)+1))).and hb)).exists
  choose x hx hx' h₀ using hh
  have he := small_seq hx (fun n => (hx' n).le)
  obtain ⟨w,hw,φ,hφ,hz⟩ := compact_subseq T (fun n => ratio (x n) (t (x n))) C hC h₀
  exact ⟨w,cluster_maximum P F T t ht (he.comp hφ.tendsto_atTop) w hw hz⟩

lemma profile_limit :
    Tendsto (ProfileTerm P F T) RightZero (𝓝 (C1 P + CoeffMax P F T)) := by
  obtain ⟨t,ht⟩ := near_exists P F T
  obtain ⟨C,hC,hb⟩ := near_bound P F T (truth_nontrivial P) t ht
  refine ray_criterion _ hb _ _ ?_
  intro x hx hx'
  obtain ⟨w,hw,φ,hφ,hz⟩ := compact_subseq T (fun n => ratio (x n) (t (x n))) C hC hx'
  exact ⟨φ,cluster_limit P F T _ (near_family P F T t ht
    (hx.comp hφ.tendsto_atTop)) (hx.comp hφ.tendsto_atTop) w hw hz⟩

/-- The full order-ε coefficient of the population profile. -/
theorem profile_expansion :
    Tendsto (fun ε =>
      (Profile P F T ε - C0 P - ε * K P F T * Real.log ε) / ε)
      RightZero (𝓝 (C1 P + CoeffMax P F T)) := by
  simp_rw [← sub_add_eq_sub_sub]
  exact profile_limit P F T

lemma near_optimal_map (t : ℝ → Times V) (ht : NearOptimal P F T t)
    (f : Times V → ℝ) (hf : Continuous f)
    (hdep : ∀ z w, (∀ e ∈ T.arcs, z e = w e) → f z = f w) (c : ℝ)
    (hmax : ∀ z, Maximizer P F T z → f z = c) :
    Tendsto (fun ε => f (fun e => t ε e / ε)) RightZero (𝓝 c) := by
  obtain ⟨C,hC,hb⟩ := near_bound P F T (truth_nontrivial P) t ht
  refine ray_criterion _ hb _ _ ?_
  intro x hx hx'
  obtain ⟨w,hw,φ,hφ,hz⟩ := compact_subseq T (fun n => ratio (x n) (t (x n))) C hC hx'
  have h₀ := cluster_maximum P F T t ht (hx.comp hφ.tendsto_atTop) w hw hz
  let z (n : ℕ) (e : V × V) :=
    if e ∈ T.arcs then ratio (x (φ n)) (t (x (φ n))) e else w e
  have hh : Tendsto z atTop (𝓝 w) := by
    refine tendsto_pi_nhds.mpr fun e => ?_
    by_cases h : e ∈ T.arcs
    · simpa [z,h] using hz e h
    simp [z,h]
  rw [← hmax w h₀]
  refine ⟨φ,((hf.tendsto _).comp hh).congr' (Eventually.of_forall fun n => ?_)⟩
  exact hdep _ _ fun e he => by simp [z,he,ratio]

/-- Total fitted time at a near-optimal score. -/
theorem total_length (t : ℝ → Times V) (ht : NearOptimal P F T t) :
    Tendsto (fun ε => Length T (t ε) / ε)
      RightZero (𝓝 (K P F T / ExitRate P.pi F.Q)) := by
  have hf : Continuous (Length T) := by unfold Length; fun_prop
  have hh := near_optimal_map P F T t ht (Length T) hf (fun z w he => sum_congr rfl he)
    _ (maximizer_length P F T (exit_pos P F (truth_nontrivial P)))
  simpa only [Length,sum_div] using hh

/-- Every coordinatewise limit of normalized near-optimal fits attains the coefficient. -/
theorem cluster_sequence (x : ℕ → ℝ) (hx : Tendsto x atTop RightZero)
    (t : ℕ → Times V) (hv : ∀ᶠ i in atTop, ValidTime P F T (x i) (t i))
    (hg : Tendsto (fun i => (Profile P F T (x i) - FitScore P F T (x i) (t i)) / x i)
      atTop (𝓝 0)) (w : Times V)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => t i e / x i) atTop (𝓝 (w e))) :
    NonnegTimes T w ∧ (∀ y ∈ SinglePatterns P, 0 < LeadingPoly T P.pi F.Q w y) ∧
      CoeffMax P F T = CoeffScore P F T w ∧
      Length T w = K P F T / ExitRate P.pi F.Q := by
  have he : Ray atTop x := ⟨right_tends.comp hx,hx.eventually right_pos⟩
  have hw : NonnegTimes T w := by
    intro e he'
    apply ge_of_tendsto (hz e he')
    filter_upwards [he.pos,hv] with i hi hi' using div_nonneg (hi'.1 _ he') hi.le
  have h := family_maximum P F T t ⟨hv,hg⟩ he w hw hz
  exact ⟨hw,h.1.2,coeff_value P F T _ h,maximizer_length P F T
    (exit_pos P F (truth_nontrivial P)) _ h⟩

end RareLandscapeProof
