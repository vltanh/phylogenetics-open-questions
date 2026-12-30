module

public import QuartetErrors.FourCycle

@[expose] public section

namespace QuartetErrors

set_option maxRecDepth 100000
set_option maxHeartbeats 0

lemma apply_prob {M : Channel} {p : Vec} (hM : Stochastic M) (hp : Prob p) :
    Prob (applyChannel M p) := by
  constructor
  · intro j
    exact add_nonneg (add_nonneg (mul_nonneg (hp.1 0) ((hM 0).1 j))
      (mul_nonneg (hp.1 1) ((hM 1).1 j))) (mul_nonneg (hp.1 2) ((hM 2).1 j))
  · have hs := hp.2
    have h0 := (hM 0).2
    have h1 := (hM 1).2
    have h2 := (hM 2).2
    unfold total at hs h0 h1 h2 ⊢
    have hw0 := congrArg (fun x : ℝ => p 0 * x) h0
    have hw1 := congrArg (fun x : ℝ => p 1 * x) h1
    have hw2 := congrArg (fun x : ℝ => p 2 * x) h2
    unfold applyChannel
    nlinarith

lemma rayPoint_prob (i : Fin 3) {a : ℝ} (ha : -(1 / 2) ≤ a) (ha1 : a ≤ 1) :
    Prob (rayPoint i a) := by
  constructor
  · intro j
    unfold rayPoint
    split_ifs <;> linarith
  · fin_cases i <;> norm_num [total, rayPoint] <;> ring

lemma rayPoint_tree (i : Fin 3) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    TreePoint (rayPoint i a) := by
  refine ⟨rayPoint_prob i (by linarith) ha1, i, ?_, ?_⟩
  · fin_cases i <;> simp [OnLine, rayPoint]
  · intro j
    fin_cases i <;> fin_cases j <;> norm_num [rayPoint] <;> linarith

lemma treePoint_cut {p : Vec} (hp : TreePoint p) : CutPoint p :=
  ⟨hp.1, hp.2.choose, hp.2.choose_spec.1⟩

lemma apply_rayPoint (M : Channel) (i : Fin 3) (a : ℝ) :
    applyChannel M (rayPoint i a) = fun j => (1 - a) * center M j + a * M i j := by
  funext j
  fin_cases i <;> simp [applyChannel, rayPoint, center, uniform] <;> ring

lemma apply_vertex (M : Channel) (i : Fin 3) : applyChannel M (rayPoint i 1) = M i := by
  rw [apply_rayPoint]
  funext j
  ring

lemma apply_uniform (M : Channel) (i : Fin 3) :
    applyChannel M (rayPoint i 0) = center M := by
  rw [apply_rayPoint]
  funext j
  ring

/-- Four distinct parameter values on one affine segment in a union of three lines force a common line. -/
lemma four_samples_line {c r : Vec}
    (h0 : ∃ k, OnLine k c)
    (h1 : ∃ k, OnLine k (fun j => (2 * c j + r j) / 3))
    (h2 : ∃ k, OnLine k (fun j => (c j + 2 * r j) / 3))
    (h3 : ∃ k, OnLine k r) :
    ∃ k, OnLine k c ∧ OnLine k r := by
  rcases h0 with ⟨a, h0⟩
  rcases h1 with ⟨b, h1⟩
  rcases h2 with ⟨d, h2⟩
  rcases h3 with ⟨e, h3⟩
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e
  all_goals simp [OnLine] at h0 h1 h2 h3
  all_goals first
    | (refine ⟨0, ?_, ?_⟩ <;> simp [OnLine] <;> linarith)
    | (refine ⟨1, ?_, ?_⟩ <;> simp [OnLine] <;> linarith)
    | (refine ⟨2, ?_, ?_⟩ <;> simp [OnLine] <;> linarith)

lemma assignment_of_probes {M : Channel} (h : ProbePasses CutPoint M) :
    ∀ i, ∃ k, OnLine k (center M) ∧ OnLine k (M i) := by
  intro i
  have h0 := (h i 0).2
  have h1 := (h i 1).2
  have h2 := (h i 2).2
  have h3 := (h i 3).2
  norm_num at h0 h1 h2 h3
  rw [apply_uniform] at h0
  rw [apply_vertex] at h3
  have e1 : applyChannel M (rayPoint i (1 / 3)) =
      fun j => (2 * center M j + M i j) / 3 := by
    rw [apply_rayPoint]
    funext j
    ring
  have e2 : applyChannel M (rayPoint i (2 / 3)) =
      fun j => (center M j + 2 * M i j) / 3 := by
    rw [apply_rayPoint]
    funext j
    ring
  rw [e1] at h1
  rw [e2] at h2
  exact four_samples_line h0 h1 h2 h3

lemma probes_of_cut_preserving {M : Channel} (h : CutPreserving M) : ProbePasses CutPoint M := by
  intro i n
  apply h
  apply treePoint_cut
  apply rayPoint_tree
  · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · fin_cases n <;> norm_num

lemma probes_of_tree_preserving {M : Channel} (h : TreePreserving M) : ProbePasses TreePoint M := by
  intro i n
  apply h
  apply rayPoint_tree
  · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · fin_cases n <;> norm_num

lemma tree_probes_cut {M : Channel} (h : ProbePasses TreePoint M) : ProbePasses CutPoint M :=
  fun i n => treePoint_cut (h i n)

lemma tree_probe_rows {M : Channel} (h : ProbePasses TreePoint M) : ∀ i, TreePoint (M i) := by
  intro i
  have hi := h i 3
  norm_num at hi
  rwa [apply_vertex] at hi

/-- The 27 assignments are either a repeated output line or one of six permutations. -/
lemma assignment_classification {M : Channel} (hM : Stochastic M)
    (h : ∀ i, ∃ k, OnLine k (center M) ∧ OnLine k (M i)) :
    CutCollapse M ∨ ∃ a s, M = scaledPerm a s := by
  rcases h 0 with ⟨a, ha, h0⟩
  rcases h 1 with ⟨b, hb, h1⟩
  rcases h 2 with ⟨c, hc, h2⟩
  have hs0 := (hM 0).2
  have hs1 := (hM 1).2
  have hs2 := (hM 2).2
  unfold total at hs0 hs1 hs2
  fin_cases a
  · fin_cases b
    · fin_cases c
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨0, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨0, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨0, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
    · fin_cases c
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨0, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨1, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inr ⟨1 - 3 * M 0 1, 0, ?_⟩
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [scaledPerm, permIndex, rayPoint] <;> linarith
    · fin_cases c
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨0, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inr ⟨1 - 3 * M 0 1, 1, ?_⟩
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [scaledPerm, permIndex, rayPoint] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨2, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
  · fin_cases b
    · fin_cases c
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨0, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨1, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inr ⟨1 - 3 * M 0 2, 2, ?_⟩
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [scaledPerm, permIndex, rayPoint] <;> linarith
    · fin_cases c
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨1, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨1, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨1, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
    · fin_cases c
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inr ⟨1 - 3 * M 0 2, 3, ?_⟩
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [scaledPerm, permIndex, rayPoint] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨1, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨2, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
  · fin_cases b
    · fin_cases c
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨0, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inr ⟨1 - 3 * M 0 0, 4, ?_⟩
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [scaledPerm, permIndex, rayPoint] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨2, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
    · fin_cases c
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inr ⟨1 - 3 * M 0 0, 5, ?_⟩
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [scaledPerm, permIndex, rayPoint] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨1, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨2, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
    · fin_cases c
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨2, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨2, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith
      · norm_num [OnLine, center, applyChannel, uniform] at ha hb hc h0 h1 h2
        refine Or.inl ⟨2, ?_⟩
        intro i
        fin_cases i <;> simp [OnLine] <;> linarith

lemma rayPoint_bounds (i : Fin 3) {a : ℝ} (hp : Prob (rayPoint i a)) :
    -(1 / 2) ≤ a ∧ a ≤ 1 := by
  have h0 := hp.1 0
  have h1 := hp.1 1
  have h2 := hp.1 2
  fin_cases i <;> norm_num [rayPoint] at h0 h1 h2 <;> constructor <;> linarith

lemma rayPoint_tree_nonneg (i : Fin 3) {a : ℝ} (hp : TreePoint (rayPoint i a)) : 0 ≤ a := by
  rcases hp.2 with ⟨k, he, hm⟩
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  fin_cases i <;> fin_cases k <;>
    norm_num [OnLine, rayPoint] at he h0 h1 h2 <;> linarith

lemma tree_on_line {p : Vec} {k : Fin 3} (hp : TreePoint p) (hk : OnLine k p) :
    OnRay k p := by
  rcases hp.2 with ⟨a, he, hm⟩
  refine ⟨hk, ?_⟩
  intro j
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  rcases fin_three a with rfl | rfl | rfl <;>
    rcases fin_three k with rfl | rfl | rfl <;>
    rcases fin_three j with rfl | rfl | rfl <;>
    simp [OnLine] at he hk <;> linarith

lemma apply_line {M : Channel} {p : Vec} {k : Fin 3}
    (h : ∀ i, OnLine k (M i)) : OnLine k (applyChannel M p) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases k <;> simp [OnLine, applyChannel] at h0 h1 h2 ⊢ <;> rw [h0, h1, h2]

lemma apply_ray {M : Channel} {p : Vec} {k : Fin 3}
    (hp : Prob p) (h : ∀ i, OnRay k (M i)) : OnRay k (applyChannel M p) := by
  refine ⟨apply_line (fun i => (h i).1), ?_⟩
  intro j
  have h0 := mul_le_mul_of_nonneg_left ((h 0).2 j) (hp.1 0)
  have h1 := mul_le_mul_of_nonneg_left ((h 1).2 j) (hp.1 1)
  have h2 := mul_le_mul_of_nonneg_left ((h 2).2 j) (hp.1 2)
  unfold applyChannel
  linarith

lemma cutCollapse_preserving {M : Channel} (hM : Stochastic M) (h : CutCollapse M) :
    CutPreserving M := by
  rcases h with ⟨k, hk⟩
  intro p hp
  exact ⟨apply_prob hM hp.1, k, apply_line hk⟩

lemma treeCollapse_preserving {M : Channel} (hM : Stochastic M) (h : TreeCollapse M) :
    TreePreserving M := by
  rcases h with ⟨k, hk⟩
  intro p hp
  exact ⟨apply_prob hM hp.1, k, apply_ray hp.1 hk⟩

lemma scaled_line (a : ℝ) (s : Fin 6) {p : Vec} {k : Fin 3} (hk : OnLine k p) :
    OnLine (permIndex s k) (applyChannel (scaledPerm a s) p) := by
  fin_cases s <;> fin_cases k <;>
    simp [OnLine, permIndex, applyChannel, scaledPerm, rayPoint] at hk ⊢
  all_goals
    have hs := congrArg (fun x : ℝ => a * x) hk
    nlinarith

lemma scaled_ray {a : ℝ} (ha : 0 ≤ a) (s : Fin 6) {p : Vec} {k : Fin 3}
    (hk : OnRay k p) : OnRay (permIndex s k) (applyChannel (scaledPerm a s) p) := by
  refine ⟨scaled_line a s hk.1, ?_⟩
  intro j
  have h0 := mul_le_mul_of_nonneg_left (hk.2 0) ha
  have h1 := mul_le_mul_of_nonneg_left (hk.2 1) ha
  have h2 := mul_le_mul_of_nonneg_left (hk.2 2) ha
  fin_cases s <;>
    rcases fin_three k with rfl | rfl | rfl <;>
    rcases fin_three j with rfl | rfl | rfl <;>
    simp [applyChannel, scaledPerm, rayPoint, permIndex] <;> nlinarith

lemma scaled_cut_preserving {a : ℝ} {s : Fin 6} (hM : Stochastic (scaledPerm a s)) :
    CutPreserving (scaledPerm a s) := by
  intro p hp
  rcases hp.2 with ⟨k, hk⟩
  exact ⟨apply_prob hM hp.1, permIndex s k, scaled_line a s hk⟩

lemma scaled_tree_preserving {a : ℝ} {s : Fin 6}
    (ha : 0 ≤ a) (hM : Stochastic (scaledPerm a s)) :
    TreePreserving (scaledPerm a s) := by
  intro p hp
  rcases hp.2 with ⟨k, hk⟩
  exact ⟨apply_prob hM hp.1, permIndex s k, scaled_ray ha s hk⟩

lemma cut_preserving_of_probes {M : Channel} (hM : Stochastic M)
    (h : ProbePasses CutPoint M) : CutPreserving M := by
  rcases assignment_classification hM (assignment_of_probes h) with hc | ⟨a, s, rfl⟩
  · exact cutCollapse_preserving hM hc
  · exact scaled_cut_preserving hM

lemma tree_preserving_of_probes {M : Channel} (hM : Stochastic M)
    (h : ProbePasses TreePoint M) : TreePreserving M := by
  have hr := tree_probe_rows h
  rcases assignment_classification hM (assignment_of_probes (tree_probes_cut h)) with hc | ⟨a, s, hMs⟩
  · rcases hc with ⟨k, hk⟩
    exact treeCollapse_preserving hM ⟨k, fun i => tree_on_line (hr i) (hk i)⟩
  · rw [hMs] at hr hM ⊢
    have ha : 0 ≤ a := rayPoint_tree_nonneg (permIndex s 0) (hr 0)
    exact scaled_tree_preserving ha hM

/-- Paper Theorem 9a: complete cut-CF preserver classification, including singular matrices. -/
theorem cut_preserver_iff {M : Channel} (hM : Stochastic M) :
    CutPreserving M ↔ CutCollapse M ∨
      ∃ a s, -(1 / 2) ≤ a ∧ a ≤ 1 ∧ M = scaledPerm a s := by
  constructor
  · intro h
    rcases assignment_classification hM (assignment_of_probes (probes_of_cut_preserving h)) with
      hc | ⟨a, s, hMs⟩
    · exact Or.inl hc
    · have hrow : Prob (rayPoint (permIndex s 0) a) := by
        simpa [hMs, scaledPerm] using hM 0
      have hb := rayPoint_bounds (permIndex s 0) hrow
      exact Or.inr ⟨a, s, hb.1, hb.2, hMs⟩
  · rintro (hc | ⟨a, s, ha, ha1, hMs⟩)
    · exact cutCollapse_preserving hM hc
    · rw [hMs] at hM ⊢
      exact scaled_cut_preserving hM

/-- Paper Theorem 9b: complete tree-CF preserver classification, including singular matrices. -/
theorem tree_preserver_iff {M : Channel} (hM : Stochastic M) :
    TreePreserving M ↔ TreeCollapse M ∨
      ∃ a s, 0 ≤ a ∧ a ≤ 1 ∧ M = scaledPerm a s := by
  constructor
  · intro h
    have hp := probes_of_tree_preserving h
    have hr := tree_probe_rows hp
    rcases assignment_classification hM (assignment_of_probes (tree_probes_cut hp)) with
      hc | ⟨a, s, hMs⟩
    · rcases hc with ⟨k, hk⟩
      exact Or.inl ⟨k, fun i => tree_on_line (hr i) (hk i)⟩
    · have hrow : TreePoint (rayPoint (permIndex s 0) a) := by
        simpa [hMs, scaledPerm] using hr 0
      have hb := rayPoint_bounds (permIndex s 0) hrow.1
      exact Or.inr ⟨a, s, rayPoint_tree_nonneg (permIndex s 0) hrow, hb.2, hMs⟩
  · rintro (hc | ⟨a, s, ha, ha1, hMs⟩)
    · exact treeCollapse_preserving hM hc
    · rw [hMs] at hM ⊢
      exact scaled_tree_preserving ha hM

/-- Paper Theorem 10a: ten distinct true-tree probes exactly certify cut preservation. -/
theorem cut_preserver_probes_iff {M : Channel} (hM : Stochastic M) :
    CutPreserving M ↔ ProbePasses CutPoint M := by
  exact ⟨probes_of_cut_preserving, cut_preserving_of_probes hM⟩

/-- Paper Theorem 10b: the same probes exactly certify tree preservation. -/
theorem tree_preserver_probes_iff {M : Channel} (hM : Stochastic M) :
    TreePreserving M ↔ ProbePasses TreePoint M := by
  exact ⟨probes_of_tree_preserving, tree_preserving_of_probes hM⟩


lemma cutCollapse_diagonal {M : Channel} (hM : Stochastic M) (h : CutCollapse M) :
    ∃ i, M i i ≤ 1 / 2 := by
  rcases h with ⟨k, hk⟩
  fin_cases k
  · have he := hk 1
    have hs := (hM 1).2
    have hn := (hM 1).1 0
    simp [OnLine, total] at he hs
    exact ⟨1, by linarith⟩
  · have he := hk 0
    have hs := (hM 0).2
    have hn := (hM 0).1 1
    simp [OnLine, total] at he hs
    exact ⟨0, by linarith⟩
  · have he := hk 0
    have hs := (hM 0).2
    have hn := (hM 0).1 2
    simp [OnLine, total] at he hs
    exact ⟨0, by linarith⟩

lemma treeCollapse_diagonal {M : Channel} (hM : Stochastic M) (h : TreeCollapse M) :
    ∃ i, M i i ≤ 1 / 3 := by
  rcases h with ⟨k, hk⟩
  rcases fin_three k with rfl | rfl | rfl
  · have he := (hk 1).1
    have hm := (hk 1).2 1
    have hs := (hM 1).2
    simp [OnLine, total] at he hs
    exact ⟨1, by linarith⟩
  · have he := (hk 0).1
    have hm := (hk 0).2 0
    have hs := (hM 0).2
    simp [OnLine, total] at he hs
    exact ⟨0, by linarith⟩
  · have he := (hk 0).1
    have hm := (hk 0).2 0
    have hs := (hM 0).2
    simp [OnLine, total] at he hs
    exact ⟨0, by linarith⟩

lemma scaled_moved_diagonal (a : ℝ) (s : Fin 6) (hs : s ≠ 0) :
    ∃ i, scaledPerm a s i i = (1 - a) / 3 := by
  fin_cases s
  · exact False.elim (hs rfl)
  · exact ⟨1, by simp [scaledPerm, permIndex, rayPoint]⟩
  · exact ⟨0, by simp [scaledPerm, permIndex, rayPoint]⟩
  · exact ⟨0, by simp [scaledPerm, permIndex, rayPoint]⟩
  · exact ⟨0, by simp [scaledPerm, permIndex, rayPoint]⟩
  · exact ⟨0, by simp [scaledPerm, permIndex, rayPoint]⟩

/-- Paper Corollary 11a: below the sharp 2/3 error cutoff, only symmetric channels preserve T. -/
theorem tree_preserver_small_error_iff {M : Channel} {e : ℝ}
    (hM : Stochastic M) (_he : 0 ≤ e) (he2 : e < 2 / 3) (hb : ErrorBound e M) :
    TreePreserving M ↔ ∃ a, 1 - 3 * e / 2 ≤ a ∧ a ≤ 1 ∧ M = scaledPerm a 0 := by
  constructor
  · intro h
    rcases (tree_preserver_iff hM).mp h with hc | ⟨a, s, ha, ha1, hMs⟩
    · rcases treeCollapse_diagonal hM hc with ⟨i, hi⟩
      have hd := hb i
      exfalso
      linarith
    · have hB : ErrorBound e (scaledPerm a s) := by simpa [hMs] using hb
      have hs : s = 0 := by
        by_contra hne
        rcases scaled_moved_diagonal a s hne with ⟨i, hi⟩
        have hd := hB i
        rw [hi] at hd
        linarith
      subst s
      have hd := hB 0
      norm_num [scaledPerm, permIndex, rayPoint] at hd
      exact ⟨a, by linarith, ha1, hMs⟩
  · rintro ⟨a, ha, ha1, hMs⟩
    apply (tree_preserver_iff hM).mpr
    exact Or.inr ⟨a, 0, by linarith, ha1, hMs⟩

/-- Paper Corollary 11b: below the sharp 1/2 cutoff, only symmetric channels preserve C. -/
theorem cut_preserver_small_error_iff {M : Channel} {e : ℝ}
    (hM : Stochastic M) (_he : 0 ≤ e) (he2 : e < 1 / 2) (hb : ErrorBound e M) :
    CutPreserving M ↔ ∃ a, 1 - 3 * e / 2 ≤ a ∧ a ≤ 1 ∧ M = scaledPerm a 0 := by
  constructor
  · intro h
    rcases (cut_preserver_iff hM).mp h with hc | ⟨a, s, ha, ha1, hMs⟩
    · rcases cutCollapse_diagonal hM hc with ⟨i, hi⟩
      have hd := hb i
      exfalso
      linarith
    · have hB : ErrorBound e (scaledPerm a s) := by simpa [hMs] using hb
      have hs : s = 0 := by
        by_contra hne
        rcases scaled_moved_diagonal a s hne with ⟨i, hi⟩
        have hd := hB i
        rw [hi] at hd
        linarith
      subst s
      have hd := hB 0
      norm_num [scaledPerm, permIndex, rayPoint] at hd
      exact ⟨a, by linarith, ha1, hMs⟩
  · rintro ⟨a, ha, ha1, hMs⟩
    apply (cut_preserver_iff hM).mpr
    exact Or.inr ⟨a, 0, by linarith, ha1, hMs⟩

/-- Paper Proposition 12a: the strict tree cutoff cannot be increased to include 2/3. -/
theorem tree_preserver_cutoff_sharp :
    Stochastic treeCutoffChannel ∧ ErrorBound (2 / 3) treeCutoffChannel ∧
    TreePreserving treeCutoffChannel ∧ ¬ ∃ a, treeCutoffChannel = scaledPerm a 0 := by
  have hM : Stochastic treeCutoffChannel := by
    intro i
    constructor
    · intro j
      fin_cases i <;> fin_cases j <;> norm_num [treeCutoffChannel, uniform]
    · fin_cases i <;> norm_num [total, treeCutoffChannel, uniform]
  have hB : ErrorBound (2 / 3) treeCutoffChannel := by
    intro i
    fin_cases i <;> norm_num [treeCutoffChannel, uniform]
  have hC : TreeCollapse treeCutoffChannel := by
    refine ⟨0, ?_⟩
    intro i
    constructor
    · fin_cases i <;> simp [OnLine, treeCutoffChannel, uniform]
    · intro j
      fin_cases i <;> fin_cases j <;> norm_num [treeCutoffChannel, uniform]
  refine ⟨hM, hB, treeCollapse_preserving hM hC, ?_⟩
  rintro ⟨a, ha⟩
  have h0 := congrFun (congrFun ha 0) 0
  have h1 := congrFun (congrFun ha 1) 1
  norm_num [treeCutoffChannel, uniform, scaledPerm, permIndex, rayPoint] at h0 h1
  linarith

/-- Paper Proposition 12b: a negative 3-cycle attains the cut-preservation cutoff 1/2. -/
theorem cut_preserver_cutoff_sharp :
    Stochastic (scaledPerm (-(1 / 2)) 3) ∧ ErrorBound (1 / 2) (scaledPerm (-(1 / 2)) 3) ∧
    CutPreserving (scaledPerm (-(1 / 2)) 3) ∧
    ¬ ∃ a, scaledPerm (-(1 / 2)) 3 = scaledPerm a 0 := by
  have hM : Stochastic (scaledPerm (-(1 / 2)) 3) := by
    intro i
    exact rayPoint_prob (permIndex 3 i) (by norm_num) (by norm_num)
  have hB : ErrorBound (1 / 2) (scaledPerm (-(1 / 2)) 3) := by
    intro i
    fin_cases i <;> norm_num [scaledPerm, permIndex, rayPoint]
  refine ⟨hM, hB, scaled_cut_preserving hM, ?_⟩
  rintro ⟨a, ha⟩
  have h0 := congrFun (congrFun ha 0) 0
  have h1 := congrFun (congrFun ha 0) 1
  norm_num [scaledPerm, permIndex, rayPoint] at h0 h1
  linarith

end QuartetErrors
