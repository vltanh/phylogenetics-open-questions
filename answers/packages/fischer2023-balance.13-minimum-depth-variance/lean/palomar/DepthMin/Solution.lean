module
public import Mathlib

@[expose] public section
namespace DepthMin

inductive BinaryTree
  | leaf
  | join (left right : BinaryTree)
  deriving DecidableEq

def BinaryTree.perfect : ℕ → BinaryTree
  | 0 => .leaf
  | h+1 => .join (.perfect h) (.perfect h)

def BinaryTree.depths : BinaryTree → List ℕ
  | .leaf => [0]
  | .join a b => (a.depths ++ b.depths).map Nat.succ

def BinaryTree.height : BinaryTree → ℕ
  | .leaf => 0
  | .join a b => max a.height b.height + 1

def BinaryTree.leaves (t : BinaryTree) : ℕ := t.depths.length

theorem leaves_positive (t : BinaryTree) : 0 < t.leaves := by
  induction t with
  | leaf => simp [BinaryTree.leaves, BinaryTree.depths]
  | join a b ha hb => simpa [BinaryTree.leaves, BinaryTree.depths] using Nat.add_pos_left ha b.leaves

/-- The exact binary Kraft mass, measured in slots at level h. -/
theorem kraft_mass (t : BinaryTree) (h : ℕ) (bound : t.height ≤ h) :
    (t.depths.map (fun d => (2 : ℕ)^(h-d))).sum = 2^h := by
  induction t generalizing h with
  | leaf => simp [BinaryTree.depths]
  | join a b ia ib =>
    cases h with
    | zero => simp [BinaryTree.height] at bound
    | succ h =>
      have hh : max a.height b.height ≤ h := by simpa [BinaryTree.height] using bound
      have ha := ia h ((le_max_left _ _).trans hh)
      have hb := ib h ((le_max_right _ _).trans hh)
      simp only [BinaryTree.depths, List.map_map, Function.comp_def,
        Nat.succ_sub_succ_eq_sub, List.map_append, List.sum_append, ha, hb, pow_succ]
      omega

/-- A full binary tree with a common leaf depth is the corresponding perfect tree. -/
theorem common_depth_iff_perfect (t : BinaryTree) (h : ℕ) :
    (∀ d ∈ t.depths, d = h) ↔ t = .perfect h := by
  induction h generalizing t with
  | zero =>
    cases t with
    | leaf => simp [BinaryTree.depths, BinaryTree.perfect]
    | join a b =>
      have ha := leaves_positive a
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil a.depths (List.ne_nil_of_length_pos ha)
      constructor
      · intro hall
        have hz := hall (d+1) (by simpa [BinaryTree.depths, List.mem_map] using
          (show ∃ i, (i ∈ a.depths ∨ i ∈ b.depths) ∧ i+1 = d+1 from ⟨d, Or.inl hd, rfl⟩))
        omega
      · intro he
        cases he
  | succ h ih =>
    cases t with
    | leaf => simp [BinaryTree.depths, BinaryTree.perfect]
    | join a b =>
      have hf : (∀ d ∈ (a.depths ++ b.depths).map Nat.succ, d = h+1) ↔
          ((∀ d ∈ a.depths, d = h) ∧ ∀ d ∈ b.depths, d = h) := by
        simp only [List.mem_map, List.mem_append]
        constructor
        · intro hall
          constructor
          · intro d hd
            exact Nat.succ.inj (hall (d+1) ⟨d, Or.inl hd, rfl⟩)
          · intro d hd
            exact Nat.succ.inj (hall (d+1) ⟨d, Or.inr hd, rfl⟩)
        · rintro ⟨ha, hb⟩ _ ⟨d, hd | hd, rfl⟩
          · rw [ha d hd]
          · rw [hb d hd]
      rw [BinaryTree.depths, hf, ih a, ih b]
      simp [BinaryTree.perfect]

theorem perfect_leaves (h : ℕ) : (BinaryTree.perfect h).leaves = 2^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [BinaryTree.perfect, BinaryTree.leaves, BinaryTree.depths, List.length_map,
      List.length_append, pow_succ]
    change (BinaryTree.perfect h).leaves + (BinaryTree.perfect h).leaves = _
    rw [ih]
    omega

/-- The ordered-pair sum is twice the integer variance numerator. -/
theorem variance_pairwise {α : Type} (s : Finset α) (x w : α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i - x j)^2) =
      2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * x i^2) - (∑ i ∈ s, w i * x i)^2) := by
  have expand (i j : α) : w i * w j * (x i - x j)^2 =
      (w i * x i^2) * w j - (2 * (w i * x i)) * (w j * x j) + w i * (w j * x j^2) := by ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Zero pairwise depth dispersion is exactly a common depth. The normalized
leaf-depth variance is this pairwise sum divided by twice the square of the leaf count. -/
def depthDispersion (depths : List ℕ) : ℤ :=
  ∑ a ∈ depths.toFinset, ∑ b ∈ depths.toFinset,
    (depths.count a : ℤ) * depths.count b * ((a : ℤ) - b)^2

theorem zero_dispersion_iff (depths : List ℕ) :
    depthDispersion depths = 0 ↔ ∀ a ∈ depths, ∀ b ∈ depths, a = b := by
  classical
  have nonneg (a b : ℕ) : 0 ≤ (depths.count a : ℤ) * depths.count b * ((a : ℤ) - b)^2 := by positivity
  constructor
  · intro h a ha b hb
    have hl : (depths.count a : ℤ) * depths.count b * ((a : ℤ) - b)^2 ≤ depthDispersion depths := by
      apply le_trans (Finset.single_le_sum (f := fun d => (depths.count a : ℤ) * depths.count d *
        ((a : ℤ)-d)^2) (fun d _ => nonneg a d) (List.mem_toFinset.mpr hb))
      exact Finset.single_le_sum (fun d _ => Finset.sum_nonneg (fun e _ => nonneg d e))
        (List.mem_toFinset.mpr ha)
    by_contra hne
    have hsub : (a : ℤ) - b ≠ 0 := by omega
    have hca : (0 : ℤ) < depths.count a := by exact_mod_cast List.count_pos_iff.mpr ha
    have hcb : (0 : ℤ) < depths.count b := by exact_mod_cast List.count_pos_iff.mpr hb
    rw [h] at hl
    exact (not_lt_of_ge hl) (mul_pos (mul_pos hca hcb) (sq_pos_of_ne_zero hsub))
  · intro h
    unfold depthDispersion
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    rw [h a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb), sub_self, zero_pow (by decide), mul_zero]

/-- The perfect tree is the unique zero-variance binary tree at its leaf count. -/
theorem zero_variance_at_power (t : BinaryTree) (h : ℕ)
    (count : t.leaves = 2^h) : depthDispersion t.depths = 0 ↔ t = .perfect h := by
  constructor
  · intro hz
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil t.depths (List.ne_nil_of_length_pos (leaves_positive t))
    have hp := (common_depth_iff_perfect t d).mp
      (fun e he => (zero_dispersion_iff t.depths).mp hz e he d hd)
    have heq : (2 : ℕ)^d = 2^h := by rw [← perfect_leaves d, ← hp, count]
    have hd' : d = h := (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) heq
    simpa [hd'] using hp
  · intro ht
    exact (zero_dispersion_iff t.depths).mpr (fun a ha b hb => by
      have hc := (common_depth_iff_perfect t h).mpr ht
      exact (hc a ha).trans (hc b hb).symm)


open scoped BigOperators

/-- A height and the distinct exceptional deficits below its top two levels. -/
structure Candidate where
  height : ℕ
  offsets : List ℕ
  deriving DecidableEq

def Candidate.capacity (t : Candidate) : ℤ :=
  (2 : ℤ)^t.height - (t.offsets.map fun r => (2 : ℤ)^r - 1).sum

def Candidate.offsetSum (t : Candidate) : ℤ :=
  (t.offsets.map Int.ofNat).sum

def Candidate.offsetSquare (t : Candidate) : ℤ :=
  (t.offsets.map fun r => (r : ℤ)^2).sum

def Candidate.penultimate (t : Candidate) (n : ℤ) : ℤ := t.capacity - n

def Candidate.deepest (t : Candidate) (n : ℤ) : ℤ :=
  2*n - t.capacity - t.offsets.length

def Candidate.feasible (t : Candidate) (n : ℤ) : Prop :=
  0 ≤ t.penultimate n ∧ 0 < t.deepest n

instance (t : Candidate) (n : ℤ) : Decidable (t.feasible n) :=
  inferInstanceAs (Decidable (0 ≤ t.penultimate n ∧ 0 < t.deepest n))

def Candidate.slope (t : Candidate) : ℤ := 3*t.capacity + t.offsetSquare + 2*t.offsetSum

def Candidate.intercept (t : Candidate) : ℤ := (t.capacity + t.offsetSum)^2

def Candidate.score (t : Candidate) (n : ℤ) : ℤ := t.slope*n - t.intercept - 2*n^2

def Candidate.deficitScore (t : Candidate) (n : ℤ) : ℤ :=
  n*(t.penultimate n + t.offsetSquare) - (t.penultimate n + t.offsetSum)^2

/-- Kraft's identity and the leaf count recover the two remaining multiplicities. -/
theorem remaining_multiplicities (t : Candidate) (n u v : ℤ)
    (leaves : u + v + t.offsets.length = n)
    (kraft : 2*u + v + t.offsets.length = t.capacity) :
    u = t.penultimate n ∧ v = t.deepest n := by
  unfold Candidate.penultimate Candidate.deepest
  omega

theorem feasibility_interval (t : Candidate) (n : ℤ) :
    t.feasible n ↔ (t.capacity + t.offsets.length) / 2 + 1 ≤ n ∧ n ≤ t.capacity := by
  unfold Candidate.feasible Candidate.penultimate Candidate.deepest
  omega

theorem affine_score (t : Candidate) (n : ℤ) : t.deficitScore n = t.score n := by
  unfold Candidate.deficitScore Candidate.penultimate Candidate.score Candidate.slope Candidate.intercept
  ring

theorem strict_competitor (s t : Candidate) (n : ℤ) :
    s.score n < t.score n ↔ (s.slope - t.slope)*n < s.intercept - t.intercept := by
  unfold Candidate.score
  rw [sub_mul]
  omega

/-- Integer half-lines cut out every strictly better affine competitor. -/
theorem competitor_halfline (a b n : ℤ) :
    a*n < b ↔
      if 0 < a then n ≤ (b-1)/a
      else if a < 0 then (-b)/(-a)+1 ≤ n
      else 0 < b := by
  by_cases ha : 0 < a
  · rw [if_pos ha, Int.le_ediv_iff_mul_le ha, mul_comm n a]
    omega
  · rw [if_neg ha]
    by_cases hn : a < 0
    · rw [if_pos hn]
      have hdiv := Int.ediv_lt_iff_lt_mul (a := -b) (b := n) (c := -a) (by omega)
      rw [mul_comm n (-a), neg_mul] at hdiv
      omega
    · have hz : a = 0 := by omega
      simp [hz]

/-- The list keeps every feasible type whose score has no strict competitor. -/
def activeTypes (types : List Candidate) (n : ℤ) : List Candidate :=
  types.filter fun t => decide (t.feasible n) &&
    types.all (fun s => !decide (s.feasible n ∧ s.score n < t.score n))

theorem active_types_spec (types : List Candidate) (n : ℤ) (t : Candidate) :
    t ∈ activeTypes types n ↔ t ∈ types ∧ t.feasible n ∧
      ∀ s ∈ types, s.feasible n → t.score n ≤ s.score n := by
  simp only [activeTypes, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_lt]

theorem least_type_exists (types : List Candidate) (n : ℤ)
    (h : ∃ t ∈ types, t.feasible n) : activeTypes types n ≠ [] := by
  let available := types.toFinset.filter (·.feasible n)
  obtain ⟨t, ht, hf⟩ := h
  have hm : t ∈ available := by simp [available, ht, hf]
  obtain ⟨u, hu, hmin⟩ := available.exists_min_image (·.score n) ⟨t, hm⟩
  have hu' : u ∈ types ∧ u.feasible n := by simpa [available] using hu
  exact List.ne_nil_of_mem ((active_types_spec types n u).mpr
    ⟨hu'.1, hu'.2, fun s hs hs' => hmin s (by simp [available, hs, hs'])⟩)

/-- No tied type is lost when pruning at a strict competitor boundary. -/
theorem active_types_tie (types : List Candidate) (n : ℤ) (a b : Candidate)
    (ha : a ∈ activeTypes types n) (hb : b ∈ types) (hf : b.feasible n) :
    b ∈ activeTypes types n ↔ b.score n = a.score n := by
  have ha := (active_types_spec types n a).mp ha
  rw [active_types_spec]
  constructor
  · intro h
    exact le_antisymm (h.2.2 a ha.1 ha.2.1) (ha.2.2 b hb hf)
  · intro h
    exact ⟨hb,hf,fun t ht hf => h ▸ ha.2.2 t ht hf⟩

/-- Enumerate all subsets of the given list, keeping its input order within them. -/
def subsets {A : Type} : List A → List (List A)
  | [] => [[]]
  | x :: xs => let tail := subsets xs; tail ++ tail.map (x :: ·)

def typesInBlock (m : ℕ) : List Candidate :=
  [m+1, m+2].flatMap fun h =>
    (subsets (List.range' 5 (h-6))).map fun offsets => ⟨h, offsets⟩

theorem minimum_184_active :
    (activeTypes (typesInBlock 7) 184).map
      (fun t => (t.height, t.offsets, t.penultimate 184, t.deepest 184, t.score 184)) =
        [(8, [6], 9, 174, 8055)] := by decide


/-- One site can be plain or marked. Each higher level consists of an
unordered pair of patterns below the two interchangeable daughters. -/
def MarkedPattern : ℕ → Type
  | 0 => Bool
  | h+1 => Sym2 (MarkedPattern h)

noncomputable instance (h : ℕ) : Fintype (MarkedPattern h) := by
  classical
  induction h with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ h ih =>
    letI : Fintype (MarkedPattern h) := ih
    exact inferInstanceAs (Fintype (Sym2 (MarkedPattern h)))

def markWeight : (h : ℕ) → MarkedPattern h → ℕ
  | 0, b => b.toNat
  | h+1, ab => Sym2.lift ⟨fun x y => markWeight h x + markWeight h y,
      fun _ _ => Nat.add_comm _ _⟩ ab

theorem marks_at_root (h : ℕ) (left right : MarkedPattern h) :
    markWeight (h+1) (Sym2.mk left right) = markWeight h left + markWeight h right := by rfl

/-- Root pairs whose unordered daughter profiles are the requested pair. -/
def profilePair {α β : Type} [DecidableEq α] [DecidableEq β]
    (trees : Finset α) (profile : α → β) (a b : β) : Finset (Sym2 α) :=
  trees.sym2.filter (fun children => children.map profile = Sym2.mk a b)

/-- An equal-profile root fiber consists of unordered pairs with repetition. -/
theorem equal_profile_root_count {α β : Type} [DecidableEq α] [DecidableEq β]
    (trees : Finset α) (profile : α → β) (a : β) :
    (profilePair trees profile a a).card =
      ((trees.filter (fun t => profile t = a)).card+1).choose 2 := by
  have hf : profilePair trees profile a a = (trees.filter (fun t => profile t = a)).sym2 := by
    ext children
    induction children using Sym2.ind with
    | _ x y =>
      simp only [profilePair, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.map_mk, Sym2.eq_iff,
        or_self]
      tauto
  rw [hf, Finset.card_sym2]

/-- For distinct profiles the children are distinguished by their profiles. -/
theorem distinct_profile_root_count {α β : Type} [DecidableEq α] [DecidableEq β]
    (trees : Finset α) (profile : α → β) (a b : β) (hab : a ≠ b) :
    (profilePair trees profile a b).card =
      (trees.filter (fun t => profile t = a)).card * (trees.filter (fun t => profile t = b)).card := by
  let left := trees.filter (fun t => profile t = a)
  let right := trees.filter (fun t => profile t = b)
  let mk : α × α → Sym2 α := fun t => Sym2.mk t.1 t.2
  have image_eq : profilePair trees profile a b = (left ×ˢ right).image mk := by
    ext children
    induction children using Sym2.ind with
    | _ x y =>
      simp only [profilePair, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.map_mk, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨hx, hy⟩, ha | hb⟩
        · exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hx,ha.1⟩, Finset.mem_filter.mpr ⟨hy,ha.2⟩⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(y,x), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hy,hb.2⟩, Finset.mem_filter.mpr ⟨hx,hb.1⟩⟩, Sym2.eq_swap⟩
      · intro h
        obtain ⟨⟨u,v⟩, hm, hm'⟩ := Finset.mem_image.mp h
        obtain ⟨hu,hv⟩ := Finset.mem_product.mp hm
        obtain ⟨hut,hua⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvt,hvb⟩ := Finset.mem_filter.mp hv
        rcases Sym2.eq_iff.mp hm' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨⟨hut,hvt⟩, Or.inl ⟨hua,hvb⟩⟩
        · exact ⟨⟨hvt,hut⟩, Or.inr ⟨hvb,hua⟩⟩
  have inj : Set.InjOn mk (↑(left ×ˢ right) : Set (α × α)) := by
    rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · obtain ⟨hx,hy⟩ := Finset.mem_product.mp hx
      obtain ⟨hy',hx'⟩ := Finset.mem_product.mp hu
      exact (hab ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx').2)).elim
  rw [image_eq, Finset.card_image_of_injOn inj, Finset.card_product]

def nextMarkRow (k : ℕ) (previous : List ℕ) : List ℕ :=
  (List.range (k+1)).map fun j =>
    ((List.range (j+1)).foldl
      (fun n i => n + (previous.getD i 0) * (previous.getD (j-i) 0)) 0 +
      if j % 2 = 0 then previous.getD (j/2) 0 else 0) / 2

/-- Burnside's two-daughter recurrence, truncated to at most k marked sites. -/
def markRow (k h : ℕ) : List ℕ :=
  Nat.rec ((List.range (k+1)).map (fun j => if j ≤ 1 then 1 else 0))
    (fun _ previous => nextMarkRow k previous) h

/-- The depth-two leaf distinguishes one height-five subtree, leaving an
unordered height-six pair of the other two. -/
def firstNonbalancedCount : ℕ :=
  let left := markRow 9 5
  let right := markRow 9 6
  (List.range 10).foldl (fun n i => n + (left.getD i 0) * (right.getD (9-i) 0)) 0

theorem marking_example_184 : firstNonbalancedCount = 26463 := by decide

end DepthMin
