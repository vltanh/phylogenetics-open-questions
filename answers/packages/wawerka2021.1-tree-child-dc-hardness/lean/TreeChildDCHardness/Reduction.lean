import TreeChildDCHardness.Cost

namespace TreeChildDCHardness

variable {n L : ℕ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem lca_sum_bounds (s : Switching n) (es : List (Label n × Label n)) :
    L * uncut s es ≤ (es.map fun e => lcaDepth (L := L) s e.1 e.2).sum ∧
    (es.map fun e => lcaDepth (L := L) s e.1 e.2).sum ≤
      L * uncut s es + es.length*(n+6) := by
  induction es with
  | nil => simp [uncut]
  | cons e es ih =>
      by_cases he : color s e.1 = color s e.2
      · have hh := same_arm_lca (L := L) s e.1 e.2 he
        simp only [List.map_cons, List.sum_cons, uncut, List.filter_cons,
          he, decide_true, Bool.true_eq, ↓reduceIte, List.length_cons] at *
        constructor <;> nlinarith
      · have hh := different_arm_lca (L := L) s e.1 e.2 he
        simp only [List.map_cons, List.sum_cons, uncut, List.filter_cons,
          he, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] at *
        constructor <;> nlinarith

theorem uncut_le_length (s : Switching n) (es : List (Label n × Label n)) :
    uncut s es ≤ es.length := List.length_filter_le _ _

theorem switch_cut_partition (s : Switching n) (es : List (Label n × Label n)) :
    uncut s es + cut (variableArm s) es = es.length := by
  induction es with
  | nil => simp [uncut,cut]
  | cons e es ih =>
      have hc : ∀ v : Label n, colorOf (variableArm s) v = color s v := by
        intro v; cases v <;> rfl
      by_cases he : color s e.1 = color s e.2 <;>
        simp [uncut,cut,hc,he] at * <;> omega

theorem lift_color (c : Coloring n) (j : Fin n) : variableArm (liftColoring c) j = c j := by
  generalize h : c j = a
  fin_cases a <;> simp [variableArm, liftColoring, abArm, h]

theorem coloring_lift_surjective (c : Coloring n) : variableArm (liftColoring c) = c := by
  funext j
  exact lift_color c j

/-- The reduction has a gap of at least three integer cost units. -/
theorem arithmetic_gap (m n D L B d S u k : ℤ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hD : 0 ≤ D)
    (hL : L = m*(n+6)+D+3) (hd₀ : 0 ≤ d) (hd₁ : d ≤ D)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ m) (hk₀ : 0 ≤ k) (hk₁ : k ≤ m)
    (hs₀ : L*u ≤ S) (hs₁ : S ≤ L*u+m*(n+6)) :
    (m-u ≤ k → B+d-S ≤ B+D-L*(m-k)) ∧
    (k < m-u → B+D-L*(m-k)+3 ≤ B+d-S) := by
  have hLpos : 0 < L := by nlinarith
  constructor
  · intro h
    have hmulk : L*(m-k) ≤ L*u :=
      mul_le_mul_of_nonneg_left (by omega) (le_of_lt hLpos)
    linarith
  · intro h
    have hub : u ≤ m-k-1 := by omega
    have hmulk : L*u ≤ L*(m-k-1) :=
      mul_le_mul_of_nonneg_left hub (le_of_lt hLpos)
    nlinarith

theorem threshold_gap (s : Switching n) (es : List (Label n × Label n))
    (k : ℕ) (hk : k ≤ es.length) :
    (cut (variableArm s) es ≤ k →
      cost (L := armLength n es.length) s es ≤ threshold es k) ∧
    (k < cut (variableArm s) es →
      threshold es k + 3 ≤ cost (L := armLength n es.length) s es) := by
  let L := armLength n es.length
  have hd := delta_bound (L := L) s es
  have hs := lca_sum_bounds (L := L) s es
  have hu := uncut_le_length s es
  have hp := switch_cut_partition s es
  have h := arithmetic_gap
    (es.length:ℤ) n (errorBound n es.length) L
    (baseOffset (L := L) es) (delta (L := L) s es)
    ((es.map fun e => lcaDepth (L := L) s e.1 e.2).sum)
    (uncut s es) k
    (by positivity) (by positivity) (by positivity)
    (by simp [L,armLength] <;> ring)
    (by positivity) (by exact_mod_cast hd)
    (by positivity) (by exact_mod_cast hu)
    (by positivity) (by exact_mod_cast hk)
    (by exact_mod_cast hs.1) (by exact_mod_cast hs.2)
  rw [exact_cost_identity]
  unfold threshold
  constructor
  · intro hc
    apply h.1
    have hp' : (uncut s es : ℤ) + cut (variableArm s) es = es.length := by
      exact_mod_cast hp
    have hc' : (cut (variableArm s) es : ℤ) ≤ k := by exact_mod_cast hc
    omega
  · intro hc
    apply h.2
    have hp' : (uncut s es : ℤ) + cut (variableArm s) es = es.length := by
      exact_mod_cast hp
    have hc' : (k:ℤ) < cut (variableArm s) es := by exact_mod_cast hc
    omega

theorem switching_threshold_iff (s : Switching n)
    (es : List (Label n × Label n)) (k : ℕ) (hk : k ≤ es.length) :
    cost (L := armLength n es.length) s es ≤ threshold es k ↔
      cut (variableArm s) es ≤ k := by
  have hg := threshold_gap s es k hk
  constructor
  · intro h
    by_contra hc
    have hgap := hg.2 (Nat.lt_of_not_ge hc)
    omega
  · exact hg.1

/-- A concrete many-one reduction. `ConstructedODT` evaluates the actual
    constructed gene against the explicitly unrolled network switchings. -/
theorem reduction_iff (es : List (Label n × Label n)) (k : ℕ)
    (hk : k ≤ es.length) :
    ThreeTerminalCut es k ↔ ConstructedODT es k := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨liftColoring c, ?_⟩
    apply (switching_threshold_iff _ es k hk).2
    simpa [coloring_lift_surjective] using hc
  · rintro ⟨s,hs⟩
    exact ⟨variableArm s, (switching_threshold_iff s es k hk).1 hs⟩

theorem armLength_polynomial (n m : ℕ) :
    armLength n m = n*m + 8*m + 4*n + 3 := by
  simp [armLength,errorBound] <;> ring

theorem armLength_positive (n m : ℕ) : 3 ≤ armLength n m := by
  simp [armLength,errorBound] <;> omega

theorem list_sum_lower (xs : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ x ∈ xs, b ≤ f x) : xs.length*b ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (by intro y hy; exact h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith

theorem graph_label_base_lower (v : Label n) : L+3 ≤ baseDepth (L := L) (taxonOf (L := L) v) := by
  cases v with
  | inl j => simp [taxonOf,baseDepth]; omega
  | inr a => fin_cases a <;> simp [taxonOf,baseDepth,armBase] <;> omega

theorem species_base_lower (x : Taxon n L) (hx : x ≠ .outgroup) : 3 ≤ baseDepth x := by
  cases x <;> simp_all [baseDepth,armBase]
  all_goals split_ifs <;> omega

theorem baseOffset_lower (es : List (Label n × Label n)) :
    (es.length:ℤ)*(2*L+1)+2 ≤ baseOffset (L := L) es := by
  have he := list_sum_lower es
    (fun e => baseDepth (L := L) (taxonOf (L := L) e.1) + baseDepth (L := L) (taxonOf e.2) + 1)
    (2*L+7) (by intro e _; have := graph_label_base_lower (L := L) e.1
                have := graph_label_base_lower (L := L) e.2; omega)
  have hc := list_sum_lower (nonOutgroupTaxa (n := n) (L := L))
    (fun x => baseDepth x+1) 4
    (by intro x hx; have := species_base_lower x ((coverage_mem x).1 hx); omega)
  rw [coverage_length] at hc
  have he' : (es.length:ℤ)*(2*L+7) ≤
      ((es.map fun e => baseDepth (L := L) (taxonOf (L := L) e.1) +
        baseDepth (L := L) (taxonOf e.2) + 1).sum : ℕ) := by exact_mod_cast he
  have hc' : ((6+3*L+5*n:ℕ):ℤ)*4 ≤
      ((nonOutgroupTaxa.map fun x : Taxon n L => baseDepth x+1).sum : ℕ) := by
    exact_mod_cast hc
  unfold baseOffset
  rw [gene_edges_count]
  push_cast at *
  nlinarith

theorem nonnegative_threshold (es : List (Label n × Label n)) (k : ℕ) :
    0 ≤ threshold es k := by
  have hB := baseOffset_lower (L := armLength n es.length) es
  have hL : 0 ≤ (armLength n es.length:ℤ) := by positivity
  have hm : 0 ≤ (es.length:ℤ) := by positivity
  have hk : 0 ≤ (k:ℤ) := by positivity
  have hD : 0 ≤ (errorBound n es.length:ℤ) := by positivity
  unfold threshold
  nlinarith [mul_nonneg hL hk, mul_nonneg hL hm]

end TreeChildDCHardness
