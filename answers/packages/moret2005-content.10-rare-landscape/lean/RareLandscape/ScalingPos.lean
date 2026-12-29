module

public import RareLandscape.Scaling

@[expose] public noncomputable section

open RareLandscape Finset

namespace RareLandscapeProof

variable {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable [Fintype X] [DecidableEq X]

omit [Fintype V] in
lemma weighted_marks (P : Truth S X V) (u : Pattern X S → ℝ) :
    (∑ y ∈ SinglePatterns P, Weight P y * u y) =
    ∑ e ∈ P.topology.arcs, ∑ g, ∑ h,
      if g ≠ h then P.scale e * P.pi g * P.generator e g h * u (EdgePattern P.topology e g h)
      else 0 := by
  classical
  have all : (∑ y ∈ SinglePatterns P, Weight P y * u y) =
      ∑ y, Weight P y * u y := by
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    have p : ¬ 0 < Weight P y := fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mul_eq_zero_of_left (le_antisymm (le_of_not_gt p) (weight_nonneg P y)) _
  rw [all]
  simp only [Weight,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  by_cases hgh : g = h
  · simp [hgh]
  simp [hgh,ite_mul]

omit [Fintype V] in
lemma sum_weights (P : Truth S X V) :
    (∑ y ∈ SinglePatterns P, Weight P y) =
      ∑ e ∈ P.topology.arcs, P.scale e * ExitRate P.pi (P.generator e) := by
  classical
  have q := weighted_marks P (fun _ => 1)
  simp only [mul_one] at q
  rw [q]
  refine sum_congr rfl fun e he => ?_
  rw [ExitRate,mul_neg,mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun g _ => ?_
  have t : ∑ h, P.scale e * P.pi g * P.generator e g h = 0 := by
    rw [← mul_sum,(P.rate e he).2,mul_zero]
  rw [← sum_erase_add _ _ (mem_univ g)] at t ⊢
  have s : (∑ h ∈ univ.erase g, if g ≠ h then P.scale e * P.pi g * P.generator e g h else 0) =
      ∑ h ∈ univ.erase g, P.scale e * P.pi g * P.generator e g h := by
    exact sum_congr rfl fun h hh => ite_eq_left (Ne.symm (mem_erase.mp hh).1)
  rw [s,ite_eq_right (not_not.mpr rfl)]
  linarith

lemma supported_min_pos (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (y : Pattern X S) (hy : y ∈ SinglePatterns P) :
    0 < MinCount T F.Q y := by
  obtain ⟨η,hη,hm⟩ := min_witness T F.Q y
  by_contra! h
  have z := Nat.eq_zero_of_le_zero h
  rw [hm,HistCount] at z
  have same : ∀ e ∈ T.arcs, η e.1 = η e.2 := by
    intro e he
    apply ((jump_metric P F).2.1 _ _).mp
    exact Nat.cast_eq_zero.mpr ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z e he)
  apply single_variable P y hy (η T.root)
  funext x
  exact (hη x).symm.trans (tree_flat T η same (T.leaf x))

lemma K_lower (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) :
    (∑ e ∈ P.topology.arcs, P.scale e * ExitRate P.pi (P.generator e)) ≤ K P F T := by
  rw [← sum_weights P,K]
  refine sum_le_sum fun y hy => ?_
  apply le_mul_of_one_le_right (weight_nonneg P y)
  exact_mod_cast (show 1 ≤ MinCount T F.Q y from supported_min_pos P F T y hy)

lemma K_pos (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) : 0 < K P F T :=
  lt_of_lt_of_le (sum_pos (fun e he => mul_pos (P.scales_pos e he) (P.exits_pos e he))
    (tree_arcs _)) (K_lower P F T)

lemma K_cut (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) :
    K P F T = ∑ e ∈ P.topology.arcs, P.scale e *
      (∑ g, ∑ h, P.pi g * P.generator e g h * (JumpDistance F.Q g h : ℝ)) * EdgeCut P T e := by
  classical
  rw [K,weighted_marks]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
  rw [min_as_metric,metric_edge P T _ (jump_metric P F)]
  by_cases p : g = h
  · simp [p,jump_zero]
  rw [ite_eq_left p]
  ring

lemma K_sub_truth (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) :
    K P F T - K P F P.topology =
      ParsimonySlope P T (fun g h => (JumpDistance F.Q g h : ℝ)) := by
  rw [K_cut,K_cut,← sum_sub_distrib,ParsimonySlope]
  refine sum_congr rfl fun e he => ?_
  rw [edge_cut_one P e he,Nat.cast_one,mul_sub]

omit [Fintype X] [DecidableEq X] [DecidableEq S] in
lemma edge_cut_pos (P : Truth S X V) (T : Tree X V)
    (e : V × V) (he : e ∈ P.topology.arcs) : 0 < EdgeCut P T e := by
  classical
  let side := fun x => decide (IsBelow P.topology e.2 x)
  change 0 < CutCost T side
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := edge_leaves _ e he
  exact cut_pos T side ⟨x,y,by simp [side,hx,hy]⟩ (leaf_extend T side false)

omit [Fintype V] [Fintype X] [DecidableEq X] [DecidableEq S] in
lemma edge_metric_pos (P : Truth S X V) (d : S → S → ℝ) (hd : IsDistance d)
    (e : V × V) (he : e ∈ P.topology.arcs) :
    0 < P.scale e * ∑ g, ∑ h, P.pi g * P.generator e g h * d g h := by
  classical
  have r := P.rate e he
  have ex : ∃ g h, g ≠ h ∧ 0 < P.generator e g h := by
    by_contra! h
    have z (g : S) : P.generator e g g = 0 := by
      have t := r.2 g
      rw [sum_eq_single_of_mem g (mem_univ g)] at t
      · exact t
      intro u _ hu
      exact le_antisymm (h g u (Ne.symm hu)) (r.1 g u (Ne.symm hu))
    have k := P.exits_pos e he
    simp [ExitRate,z] at k
  have nn (g h : S) : 0 ≤ P.pi g * P.generator e g h * d g h := by
    by_cases eq : g = h
    · rw [(hd.2.1 g h).mpr eq,mul_zero]
    exact mul_nonneg (mul_nonneg (P.positive g).le (r.1 g h eq)) (hd.1 g h)
  obtain ⟨g,h,p,q⟩ := ex
  refine mul_pos (P.scales_pos e he) (sum_pos' (fun i _ => sum_nonneg fun j _ => nn i j)
    ⟨g,mem_univ _,sum_pos' (fun j _ => nn g j) ⟨h,mem_univ _,?_⟩⟩)
  exact mul_pos (mul_pos (P.positive g) q)
    (lt_of_le_of_ne (hd.1 g h) (Ne.symm fun t => p ((hd.2.1 g h).mp t)))

omit [Fintype X] [DecidableEq X] [DecidableEq S] in
lemma slope_pos_of_cut (P : Truth S X V) (T : Tree X V)
    (d : S → S → ℝ) (hd : IsDistance d)
    (hm : ∃ e ∈ P.topology.arcs, 1 < EdgeCut P T e) : 0 < ParsimonySlope P T d := by
  obtain ⟨e,he,h⟩ := hm
  refine sum_pos' (fun f hf => mul_nonneg (edge_metric_pos P d hd f hf).le
    (sub_nonneg.mpr ?_)) ⟨e,he,mul_pos (edge_metric_pos P d hd e he) (sub_pos.mpr ?_)⟩
  · exact_mod_cast (show 1 ≤ EdgeCut P T f from edge_cut_pos P T f hf)
  exact_mod_cast h

lemma K_strict_of_cut (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (hm : ∃ e ∈ P.topology.arcs, 1 < EdgeCut P T e) : K P F P.topology < K P F T := by
  rw [← sub_pos,K_sub_truth]
  exact slope_pos_of_cut P T _ (jump_metric P F) hm

end RareLandscapeProof
