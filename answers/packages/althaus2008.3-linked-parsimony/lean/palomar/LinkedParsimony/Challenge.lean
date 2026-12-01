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

section


theorem selected_parent_reaches_root (p : ℕ → ℕ)
    (hp : ∀ n, 0 < n → p n < n) (n : ℕ) :
    Relation.ReflTransGen (parentEdge p) n 0 := by
  sorry
end

section


theorem binary_vertex_count (n r t : ℕ)
    (degree_balance : n + 2 * r + t = 2 + r + 2 * t) :
    n + r + t + 1 = 2 * n + 2 * r - 1 := by
  sorry
end

section
variable {A : Type*}

theorem message_characterization [Fintype A] [Nonempty A] (t : Tree A) (incoming : A → A → ℚ)
    (a : A) (z : ℚ) :
    message t incoming a = z ↔
      HasTreeCost t incoming a z ∧
      ∀ w, HasTreeCost t incoming a w → z ≤ w := by
  sorry
end

section
variable {A B I : Type*}

theorem column_elimination [Fintype I] [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (f : I → B → A → ℚ)
    (penalty : (I → B) → ℚ) :
    minimum (fun p : (I → B) × (I → A) =>
      (∑ i, f i (p.1 i) (p.2 i)) + penalty p.1) =
    minimum (fun s : I → B => (∑ i, minimum (f i (s i))) + penalty s) := by
  sorry
end

section


theorem transform_exact (cs : List CoordinateCost) (f : Cube cs.length → ℚ)
    (y : Cube cs.length) :
    transform cs f y = minimum (fun x => f x + kernel cs x y) := by
  sorry
end

section


theorem transform_work_exact (r : ℕ) : transformWork r = r * 2 ^ r := by
  sorry
end

section


theorem fast_step_exact (cs : List CoordinateCost)
    (f e : Cube cs.length → ℚ) (x : Cube cs.length) :
    transform cs f x + e x =
      minimum (fun y => f y + kernel cs y x) + e x := by
  sorry
end

section
variable {S : Type*}

theorem forward_characterization [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S))
    (x : S) (z : ℚ) :
    forward initial ts x = z ↔
      HasTrace initial ts x z ∧
      ∀ w, HasTrace initial ts x w → z ≤ w := by
  sorry
end

section
variable {S : Type*}

theorem all_histories_optimum [Fintype S] [Nonempty S] (initial : S → ℚ) (ts : List (Step S)) :
    ∃ x, HasTrace initial ts x (minimum (forward initial ts)) ∧
      ∀ y z, HasTrace initial ts y z → minimum (forward initial ts) ≤ z := by
  sorry
end

section
variable {S : Type*}

theorem trace_lower_bound (initial : S → ℚ) (ts : List (Step S))
    (a : ℚ) (b : Step S → ℚ)
    (ha : ∀ x, a ≤ initial x)
    (hb : ∀ t ∈ ts, ∀ x, b t ≤ t.emission x)
    (ht : ∀ t ∈ ts, ∀ x y, 0 ≤ t.transition x y)
    (x : S) (z : ℚ) (hz : HasTrace initial ts x z) :
    emissionBound a b ts ≤ z := by
  sorry
end

section
variable {S : Type*}

theorem safe_pruning (initial : S → ℚ) (ts : List (Step S))
    (a : ℚ) (b : Step S → ℚ)
    (ha : ∀ x, a ≤ initial x)
    (hb : ∀ t ∈ ts, ∀ x, b t ≤ t.emission x)
    (ht : ∀ t ∈ ts, ∀ x y, 0 ≤ t.transition x y)
    (incumbent : ℚ) (hcut : incumbent < emissionBound a b ts)
    (x : S) (z : ℚ) (hz : HasTrace initial ts x z) : incumbent < z := by
  sorry
end

section


theorem subdivision_iff_triangle {A : Type*} (c : A → A → ℚ) :
    (∀ a b xs, c a b ≤ walkCost c a (xs ++ [b])) ↔ Triangle c := by
  sorry
end

section


theorem nonmetric_subdivision_counterexample :
    badCost 0 1 = 3 ∧ walkCost badCost 0 [2, 1] = 2 ∧ ¬Triangle badCost := by
  sorry
end

section
variable {A : Type*}

theorem simple_walk_replacement (c : A → A → ℚ)
    (hc : ∀ a b, 0 ≤ c a b) (a : A) (xs : List A) :
    ∃ ys, (a :: ys).Nodup ∧
      (∀ z ∈ ys, z ∈ xs) ∧
      (a :: ys).getLast? = (a :: xs).getLast? ∧
      walkCost c a ys ≤ walkCost c a xs := by
  sorry
end

section
variable {A : Type*}

theorem bounded_subdivision (c : A → A → ℚ) [Fintype A]
    (hc : ∀ a b, 0 ≤ c a b) (a : A) (xs : List A) :
    ∃ ys, ys.length + 1 ≤ Fintype.card A ∧
      (a :: ys).getLast? = (a :: xs).getLast? ∧
      walkCost c a ys ≤ walkCost c a xs := by
  sorry
end

section
variable {A : Type*}

theorem constant_padding_zero (c : A → A → ℚ) (hc : ∀ a, c a a = 0)
    (a : A) (k : ℕ) : walkCost c a (List.replicate k a) = 0 := by
  sorry
end

end LinkedParsimonyChallenge
