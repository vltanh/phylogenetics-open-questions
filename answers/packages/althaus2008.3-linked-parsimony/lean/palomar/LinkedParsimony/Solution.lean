import Mathlib

/-! Finite, rational semantics for site-linked parsimony. -/
namespace LinkedParsimonyChallenge

open scoped BigOperators

-- The original quantified finite-function domains need a classical domain equality.
noncomputable instance (priority := low) functionFintype {I A : Type*}
    [Fintype I] [Fintype A] : Fintype (I → A) := by
  classical
  exact Pi.instFintype

noncomputable def minimum {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℚ) : ℚ := by
  classical
  exact (Finset.univ.image f).min' (Finset.univ_nonempty.image f)

def Cube : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

instance cubeFintype (n : ℕ) : Fintype (Cube n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
      letI : Fintype (Cube n) := ih
      exact inferInstanceAs (Fintype (Bool × Cube n))

instance cubeNonempty (n : ℕ) : Nonempty (Cube n) := by
  induction n with
  | zero => exact inferInstanceAs (Nonempty Unit)
  | succ n ih =>
      letI : Nonempty (Cube n) := ih
      exact inferInstanceAs (Nonempty (Bool × Cube n))

abbrev CoordinateCost := Bool → Bool → ℚ

def kernel : (cs : List CoordinateCost) → Cube cs.length → Cube cs.length → ℚ
  | [], _, _ => 0
  | c :: cs, (a, x), (b, y) => c a b + kernel cs x y

def transform : (cs : List CoordinateCost) →
    (Cube cs.length → ℚ) → Cube cs.length → ℚ
  | [], f, _ => f ()
  | c :: cs, f, (b, y) =>
      min (c false b + transform cs (fun x => f (false, x)) y)
          (c true b + transform cs (fun x => f (true, x)) y)

def transformWork : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * transformWork n + 2 ^ (n + 1)

structure Step (S : Type*) where
  transition : S → S → ℚ
  emission : S → ℚ

noncomputable def forward {S : Type*} [Fintype S] [Nonempty S]
    (initial : S → ℚ) : List (Step S) → S → ℚ
  | [], x => initial x
  | t :: ts, x =>
      minimum (fun y => forward initial ts y + t.transition y x) + t.emission x

/- The head is the latest step. The list order is explicitly reversed time. -/
def HasTrace {S : Type*} (initial : S → ℚ) : List (Step S) → S → ℚ → Prop
  | [], x, z => z = initial x
  | t :: ts, x, z =>
      ∃ y w, HasTrace initial ts y w ∧
        z = w + t.transition y x + t.emission x

def emissionBound {S : Type*} (initialBound : ℚ) (b : Step S → ℚ) :
    List (Step S) → ℚ
  | [] => initialBound
  | t :: ts => emissionBound initialBound b ts + b t

def Triangle {A : Type*} (c : A → A → ℚ) : Prop :=
  ∀ a b d, c a d ≤ c a b + c b d

def walkCost {A : Type*} (c : A → A → ℚ) : A → List A → ℚ
  | _, [] => 0
  | a, b :: bs => c a b + walkCost c b bs

def parentEdge (p : ℕ → ℕ) (a b : ℕ) : Prop := 0 < a ∧ p a = b

def badCost (a b : Fin 3) : ℚ :=
  if a = b then 0 else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 3 else 1

/- A literal rooted subtree after selecting one parent per reticulation.
   `free` retains an unobserved sink. Edges carry their directed cost matrix. -/
inductive Tree (A : Type*) where
  | fixed : A → Tree A
  | free : Tree A
  | unary : (A → A → ℚ) → Tree A → Tree A
  | fork : (A → A → ℚ) → Tree A → (A → A → ℚ) → Tree A → Tree A

noncomputable def message {A : Type*} [Fintype A] [Nonempty A] :
    Tree A → (A → A → ℚ) → A → ℚ
  | .fixed b, incoming, a => incoming a b
  | .free, incoming, a => minimum (incoming a)
  | .unary c t, incoming, a =>
      minimum (fun b => incoming a b + message t c b)
  | .fork c₁ t₁ c₂ t₂, incoming, a =>
      minimum (fun b => incoming a b + message t₁ c₁ b + message t₂ c₂ b)

def HasTreeCost {A : Type*} : Tree A → (A → A → ℚ) → A → ℚ → Prop
  | .fixed b, incoming, a, z => z = incoming a b
  | .free, incoming, a, z => ∃ b, z = incoming a b
  | .unary c t, incoming, a, z =>
      ∃ b w, HasTreeCost t c b w ∧ z = incoming a b + w
  | .fork c₁ t₁ c₂ t₂, incoming, a, z =>
      ∃ b w₁ w₂, HasTreeCost t₁ c₁ b w₁ ∧ HasTreeCost t₂ c₂ b w₂ ∧
        z = incoming a b + w₁ + w₂

end LinkedParsimonyChallenge


namespace LinkedParsimonyChallenge
open scoped BigOperators

variable {A B I : Type*}

theorem minimum_le [Fintype A] [Nonempty A] (f : A → ℚ) (a : A) :
    minimum f ≤ f a := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)

theorem minimum_attained [Fintype A] [Nonempty A] (f : A → ℚ) :
    ∃ a, f a = minimum f := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image f) (Finset.univ_nonempty.image f))
  exact ⟨a, ha⟩

theorem le_minimum [Fintype A] [Nonempty A] (f : A → ℚ) (z : ℚ)
    (h : ∀ a, z ≤ f a) : z ≤ minimum f := by
  obtain ⟨a, ha⟩ := minimum_attained f
  rw [← ha]
  exact h a

theorem minimum_congr [Fintype A] [Nonempty A] (f g : A → ℚ)
    (h : ∀ a, f a = g a) : minimum f = minimum g := by
  congr 1
  exact funext h

theorem minimum_add [Fintype A] [Nonempty A] (f : A → ℚ) (z : ℚ) :
    minimum (fun a => f a + z) = minimum f + z := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := minimum_attained f
    have h := minimum_le (fun a => f a + z) a
    simpa [ha] using h
  · apply le_minimum
    intro a
    exact add_le_add_left (minimum_le f a) z

theorem minimum_bool (f : Bool → ℚ) :
    minimum f = min (f false) (f true) := by
  apply le_antisymm
  · exact le_min (minimum_le f false) (minimum_le f true)
  · apply le_minimum
    intro a
    cases a
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem minimum_pair [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f : A → B → ℚ) :
    minimum (fun p : A × B => f p.1 p.2) = minimum (fun a => minimum (f a)) := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := minimum_attained (fun a => minimum (f a))
    obtain ⟨b, hb⟩ := minimum_attained (f a)
    have h := minimum_le (fun p : A × B => f p.1 p.2) (a, b)
    simpa [hb, ha] using h
  · apply le_minimum
    intro p
    exact (minimum_le (fun a => minimum (f a)) p.1).trans (minimum_le (f p.1) p.2)

theorem minimum_sum [Fintype I] [Fintype A] [Nonempty A]
    (f : I → A → ℚ) :
    minimum (fun x : I → A => ∑ i, f i (x i)) = ∑ i, minimum (f i) := by
  classical
  apply le_antisymm
  · choose a ha using fun i => minimum_attained (f i)
    have h := minimum_le (fun x : I → A => ∑ i, f i (x i)) a
    have hs : (∑ i, f i (a i)) = ∑ i, minimum (f i) :=
      Finset.sum_congr rfl (fun i _ => ha i)
    exact hs ▸ h
  · apply le_minimum
    intro x
    exact Finset.sum_le_sum (fun i _ => minimum_le (f i) (x i))

/-- Eliminate every ancestral state, retaining the complete switching history. -/
theorem column_elimination [Fintype I] [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (f : I → B → A → ℚ)
    (penalty : (I → B) → ℚ) :
    minimum (fun p : (I → B) × (I → A) =>
      (∑ i, f i (p.1 i) (p.2 i)) + penalty p.1) =
    minimum (fun s : I → B => (∑ i, minimum (f i (s i))) + penalty s) := by
  rw [minimum_pair (fun (s : I → B) (x : I → A) => (∑ i, f i (s i) (x i)) + penalty s)]
  apply minimum_congr
  intro s
  rw [minimum_add, minimum_sum]

/-- All topology choices and all their feasible finite histories are optimized. -/
theorem finite_global_optimum [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (score : A → B → ℚ) :
    ∃ a b, score a b = minimum (fun x => minimum (score x)) ∧
      ∀ a' b', score a b ≤ score a' b' := by
  obtain ⟨a, ha⟩ := minimum_attained (fun x => minimum (score x))
  obtain ⟨b, hb⟩ := minimum_attained (score a)
  refine ⟨a, b, hb.trans ha, ?_⟩
  intro a' b'
  rw [hb, ha]
  exact (minimum_le (fun x => minimum (score x)) a').trans (minimum_le (score a') b')

end LinkedParsimonyChallenge


namespace LinkedParsimonyChallenge
set_option maxHeartbeats 1200000

/-- A sequence of two-state transforms equals the dense min-plus product. -/
theorem transform_exact (cs : List CoordinateCost) (f : Cube cs.length → ℚ)
    (y : Cube cs.length) :
    transform cs f y = minimum (fun x => f x + kernel cs x y) := by
  induction cs with
  | nil =>
      apply le_antisymm
      · apply le_minimum
        intro x
        cases x
        simp [transform, kernel]
      · simpa [transform, kernel] using
          (minimum_le (fun x : Cube [].length => f x + kernel [] x y) ())
  | cons c cs ih =>
      rcases y with ⟨b, y⟩
      have h (a : Bool) :
          c a b + transform cs (fun x => f (a, x)) y =
          minimum (fun x => f (a, x) + kernel (c :: cs) (a, x) (b, y)) := by
        rw [ih]
        calc
          c a b + minimum (fun x => f (a, x) + kernel cs x y) =
              minimum (fun x => (f (a, x) + kernel cs x y) + c a b) := by
                rw [minimum_add]
                ring
          _ = minimum (fun x => f (a, x) + kernel (c :: cs) (a, x) (b, y)) := by
            apply minimum_congr
            intro x
            simp only [kernel]
            ring
      calc
        transform (c :: cs) f (b, y) =
            min (minimum (fun x => f (false, x) + kernel (c :: cs) (false, x) (b, y)))
                (minimum (fun x => f (true, x) + kernel (c :: cs) (true, x) (b, y))) := by
          exact congrArg₂ min (h false) (h true)
        _ = minimum (fun a =>
            minimum (fun x => f (a, x) + kernel (c :: cs) (a, x) (b, y))) :=
          (minimum_bool (fun a : Bool =>
            minimum (fun x : Cube cs.length => f (a, x) + kernel (c :: cs) (a, x) (b, y)))).symm
        _ = minimum (fun x => f x + kernel (c :: cs) x (b, y)) :=
          (minimum_pair (fun (a : Bool) (x : Cube cs.length) =>
            f (a, x) + kernel (c :: cs) (a, x) (b, y))).symm

theorem transform_work_exact (r : ℕ) : transformWork r = r * 2 ^ r := by
  induction r with
  | zero => simp [transformWork]
  | succ r ih =>
      simp only [transformWork, ih, Nat.pow_succ]
      ring

theorem fast_step_exact (cs : List CoordinateCost)
    (f e : Cube cs.length → ℚ) (x : Cube cs.length) :
    transform cs f x + e x =
      minimum (fun y => f y + kernel cs y x) + e x := by
  rw [transform_exact]

end LinkedParsimonyChallenge


namespace LinkedParsimonyChallenge

variable {S : Type*}

theorem forward_le_trace [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S))
    (x : S) (z : ℚ) (h : HasTrace initial ts x z) :
    forward initial ts x ≤ z := by
  induction ts generalizing x z with
  | nil => simpa only [HasTrace, forward] using h.ge
  | cons t ts ih =>
      rcases h with ⟨y, w, hw, rfl⟩
      change minimum (fun y => forward initial ts y + t.transition y x) +
        t.emission x ≤ w + t.transition y x + t.emission x
      apply add_le_add_left
      exact (minimum_le _ y).trans (add_le_add_left (ih y w hw) _)

theorem forward_attained [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S)) (x : S) :
    HasTrace initial ts x (forward initial ts x) := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
      obtain ⟨y, hy⟩ := minimum_attained
        (fun y => forward initial ts y + t.transition y x)
      refine ⟨y, forward initial ts y, ih y, ?_⟩
      change minimum (fun y => forward initial ts y + t.transition y x) +
        t.emission x = forward initial ts y + t.transition y x + t.emission x
      rw [hy]

theorem forward_characterization [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S))
    (x : S) (z : ℚ) :
    forward initial ts x = z ↔
      HasTrace initial ts x z ∧
      ∀ w, HasTrace initial ts x w → z ≤ w := by
  constructor
  · intro h
    subst z
    exact ⟨forward_attained initial ts x, fun w hw => forward_le_trace initial ts x w hw⟩
  · rintro ⟨hz, hmin⟩
    exact le_antisymm (forward_le_trace initial ts x z hz)
      (hmin _ (forward_attained initial ts x))

theorem all_histories_optimum [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S)) :
    ∃ x, HasTrace initial ts x (minimum (forward initial ts)) ∧
      ∀ y z, HasTrace initial ts y z → minimum (forward initial ts) ≤ z := by
  obtain ⟨x, hx⟩ := minimum_attained (forward initial ts)
  refine ⟨x, ?_, ?_⟩
  · rw [← hx]
    exact forward_attained initial ts x
  · intro y z hz
    exact (minimum_le _ y).trans (forward_le_trace initial ts y z hz)

theorem trace_lower_bound (initial : S → ℚ) (ts : List (Step S))
    (a : ℚ) (b : Step S → ℚ)
    (ha : ∀ x, a ≤ initial x)
    (hb : ∀ t ∈ ts, ∀ x, b t ≤ t.emission x)
    (ht : ∀ t ∈ ts, ∀ x y, 0 ≤ t.transition x y)
    (x : S) (z : ℚ) (hz : HasTrace initial ts x z) :
    emissionBound a b ts ≤ z := by
  revert hb ht hz
  induction ts generalizing x z with
  | nil =>
      intro hb ht hz
      change z = initial x at hz
      simpa [emissionBound, hz] using ha x
  | cons t ts ih =>
      intro hb ht hz
      rcases hz with ⟨y, w, hw, rfl⟩
      have hprev := ih y w
        (fun u hu => hb u (List.mem_cons_of_mem t hu))
        (fun u hu => ht u (List.mem_cons_of_mem t hu)) hw
      have hem := hb t (List.mem_cons_self) x
      have htrans := ht t (List.mem_cons_self) y x
      simp only [emissionBound]
      linarith

theorem safe_pruning (initial : S → ℚ) (ts : List (Step S))
    (a : ℚ) (b : Step S → ℚ)
    (ha : ∀ x, a ≤ initial x)
    (hb : ∀ t ∈ ts, ∀ x, b t ≤ t.emission x)
    (ht : ∀ t ∈ ts, ∀ x y, 0 ≤ t.transition x y)
    (incumbent : ℚ) (hcut : incumbent < emissionBound a b ts)
    (x : S) (z : ℚ) (hz : HasTrace initial ts x z) : incumbent < z := by
  exact hcut.trans_le (trace_lower_bound initial ts a b ha hb ht x z hz)

end LinkedParsimonyChallenge


namespace LinkedParsimonyChallenge

/-- Every selected predecessor chain reaches the root, without suppressing vertices. -/
theorem selected_parent_reaches_root (p : ℕ → ℕ)
    (hp : ∀ n, 0 < n → p n < n) (n : ℕ) :
    Relation.ReflTransGen (parentEdge p) n 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n = 0
      · subst n
        exact Relation.ReflTransGen.refl
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hstep : parentEdge p n (p n) := ⟨hnpos, rfl⟩
        exact (Relation.ReflTransGen.single hstep).trans (ih (p n) (hp n hnpos))

/-- The vertex formula from the binary network's incoming/outgoing degree identity. -/
theorem binary_vertex_count (n r t : ℕ)
    (degree_balance : n + 2 * r + t = 2 + r + 2 * t) :
    n + r + t + 1 = 2 * n + 2 * r - 1 := by
  omega

theorem direct_le_walk {A : Type*} (c : A → A → ℚ) (hc : Triangle c)
    (a b : A) (xs : List A) : c a b ≤ walkCost c a (xs ++ [b]) := by
  induction xs generalizing a with
  | nil => simp [walkCost]
  | cons x xs ih =>
      have htri := hc a x b
      have htail := ih x
      simp only [List.cons_append, walkCost]
      linarith

/-- Universal dominance under subdivision is exactly the directed triangle law. -/
theorem subdivision_iff_triangle {A : Type*} (c : A → A → ℚ) :
    (∀ a b xs, c a b ≤ walkCost c a (xs ++ [b])) ↔ Triangle c := by
  constructor
  · intro h a b d
    have htwo := h a d [b]
    simpa [walkCost] using htwo
  · intro h a b xs
    exact direct_le_walk c h a b xs

theorem nonmetric_subdivision_counterexample :
    badCost 0 1 = 3 ∧ walkCost badCost 0 [2, 1] = 2 ∧ ¬Triangle badCost := by
  refine ⟨by norm_num [badCost], by norm_num [walkCost, badCost], ?_⟩
  intro h
  have hbad := h 0 2 1
  norm_num [badCost] at hbad

end LinkedParsimonyChallenge


namespace LinkedParsimonyChallenge

variable {A : Type*}

theorem message_le_cost [Fintype A] [Nonempty A] (t : Tree A) (incoming : A → A → ℚ)
    (a : A) (z : ℚ) (hz : HasTreeCost t incoming a z) :
    message t incoming a ≤ z := by
  induction t generalizing incoming a z with
  | fixed b =>
      change z = incoming a b at hz
      simpa only [message] using hz.ge
  | free =>
      rcases hz with ⟨b, rfl⟩
      exact minimum_le (incoming a) b
  | unary c t ih =>
      rcases hz with ⟨b, w, hw, rfl⟩
      exact (minimum_le (fun b => incoming a b + message t c b) b).trans
        (add_le_add_right (ih c b w hw) _)
  | fork c₁ t₁ c₂ t₂ ih₁ ih₂ =>
      rcases hz with ⟨b, w₁, w₂, hw₁, hw₂, rfl⟩
      exact (minimum_le
        (fun b => incoming a b + message t₁ c₁ b + message t₂ c₂ b) b).trans
        (add_le_add (add_le_add_right (ih₁ c₁ b w₁ hw₁) _) (ih₂ c₂ b w₂ hw₂))

theorem message_attained [Fintype A] [Nonempty A] (t : Tree A) (incoming : A → A → ℚ) (a : A) :
    HasTreeCost t incoming a (message t incoming a) := by
  induction t generalizing incoming a with
  | fixed b => rfl
  | free =>
      obtain ⟨b, hb⟩ := minimum_attained (incoming a)
      exact ⟨b, hb.symm⟩
  | unary c t ih =>
      obtain ⟨b, hb⟩ := minimum_attained (fun b => incoming a b + message t c b)
      exact ⟨b, message t c b, ih c b, hb.symm⟩
  | fork c₁ t₁ c₂ t₂ ih₁ ih₂ =>
      obtain ⟨b, hb⟩ := minimum_attained
        (fun b => incoming a b + message t₁ c₁ b + message t₂ c₂ b)
      exact ⟨b, message t₁ c₁ b, message t₂ c₂ b, ih₁ c₁ b, ih₂ c₂ b, hb.symm⟩

theorem message_characterization [Fintype A] [Nonempty A] (t : Tree A) (incoming : A → A → ℚ)
    (a : A) (z : ℚ) :
    message t incoming a = z ↔
      HasTreeCost t incoming a z ∧
      ∀ w, HasTreeCost t incoming a w → z ≤ w := by
  constructor
  · intro h
    subst z
    exact ⟨message_attained t incoming a, fun w hw => message_le_cost t incoming a w hw⟩
  · rintro ⟨hz, hmin⟩
    exact le_antisymm (message_le_cost t incoming a z hz)
      (hmin _ (message_attained t incoming a))

end LinkedParsimonyChallenge


namespace LinkedParsimonyChallenge

variable {A : Type*}

theorem walkCost_nonnegative (c : A → A → ℚ) (hc : ∀ a b, 0 ≤ c a b)
    (a : A) (xs : List A) : 0 ≤ walkCost c a xs := by
  induction xs generalizing a with
  | nil => simp [walkCost]
  | cons b xs ih => exact add_nonneg (hc a b) (ih b)

theorem walkCost_split (c : A → A → ℚ) (a b : A) (xs ys : List A) :
    walkCost c a (xs ++ b :: ys) =
      walkCost c a (xs ++ [b]) + walkCost c b ys := by
  induction xs generalizing a with
  | nil => simp [walkCost]
  | cons x xs ih => simp only [List.cons_append, walkCost, ih, add_assoc]

/-- Delete cycles while preserving both endpoints and not increasing mutation cost. -/
theorem simple_walk_replacement (c : A → A → ℚ)
    (hc : ∀ a b, 0 ≤ c a b) (a : A) (xs : List A) :
    ∃ ys, (a :: ys).Nodup ∧
      (∀ z ∈ ys, z ∈ xs) ∧
      (a :: ys).getLast? = (a :: xs).getLast? ∧
      walkCost c a ys ≤ walkCost c a xs := by
  classical
  have main : ∀ n : ℕ, ∀ xs : List A, xs.length = n → ∀ a : A,
      ∃ ys, (a :: ys).Nodup ∧
        (∀ z ∈ ys, z ∈ xs) ∧
        (a :: ys).getLast? = (a :: xs).getLast? ∧
        walkCost c a ys ≤ walkCost c a xs := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro xs hlen a
        by_cases ha : a ∈ xs
        · obtain ⟨left, right, hx⟩ := List.mem_iff_append.mp ha
          subst xs
          have hshort : right.length < n := by
            simp only [List.length_append, List.length_cons] at hlen
            omega
          obtain ⟨ys, hnd, hsub, hend, hcost⟩ := ih right.length hshort right rfl a
          refine ⟨ys, hnd, ?_, ?_, ?_⟩
          · intro z hz
            have hr := hsub z hz
            simp only [List.mem_append, List.mem_cons]
            exact Or.inr (Or.inr hr)
          · have hfull : (a :: (left ++ a :: right)).getLast? =
                (a :: right).getLast? := by
              simpa only [List.cons_append] using
                List.getLast?_append_cons (a :: left) a right
            exact hend.trans hfull.symm
          · rw [walkCost_split]
            have hcycle := walkCost_nonnegative c hc a (left ++ [a])
            linarith
        · cases xs with
          | nil => exact ⟨[], by simp, by simp, rfl, le_rfl⟩
          | cons b tail =>
              have hshort : tail.length < n := by
                simp only [List.length_cons] at hlen
                omega
              obtain ⟨ys, hnd, hsub, hend, hcost⟩ :=
                ih tail.length hshort tail rfl b
              have hsub' : ∀ z ∈ b :: ys, z ∈ b :: tail := by
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem b (hsub z hz)
              refine ⟨b :: ys, ?_, hsub', ?_, ?_⟩
              · exact List.nodup_cons.mpr ⟨fun hmem => ha (hsub' a hmem), hnd⟩
              · simpa only [List.getLast?_cons_cons] using hend
              · simpa only [walkCost] using add_le_add_right hcost (c a b)
  exact main xs.length xs rfl a

/-- Arbitrarily long mutation histories reduce to at most q-1 edges. -/
theorem bounded_subdivision (c : A → A → ℚ) [Fintype A]
    (hc : ∀ a b, 0 ≤ c a b) (a : A) (xs : List A) :
    ∃ ys, ys.length + 1 ≤ Fintype.card A ∧
      (a :: ys).getLast? = (a :: xs).getLast? ∧
      walkCost c a ys ≤ walkCost c a xs := by
  obtain ⟨ys, hnd, _, hend, hcost⟩ := simple_walk_replacement c hc a xs
  refine ⟨ys, ?_, hend, hcost⟩
  exact hnd.length_le_card

theorem constant_padding_zero (c : A → A → ℚ) (hc : ∀ a, c a a = 0)
    (a : A) (k : ℕ) : walkCost c a (List.replicate k a) = 0 := by
  induction k with
  | zero => simp [walkCost]
  | succ k ih => simp only [List.replicate_succ, walkCost, hc, ih, zero_add]

end LinkedParsimonyChallenge
