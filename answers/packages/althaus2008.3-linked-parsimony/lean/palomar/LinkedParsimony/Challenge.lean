module

public import LinkedParsimony.Interface

set_option autoImplicit false

@[expose] public section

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

section
variable {A B I : Type*}

theorem finite_global_optimum [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (score : A → B → ℚ) :
    ∃ a b, score a b = minimum (fun x => minimum (score x)) ∧
      ∀ a' b', score a b ≤ score a' b' := by
  sorry
end

section
variable {A : Type*}

theorem linked_optimum [Fintype A] [Nonempty A] {r : ℕ} (a : A)
    (first : Cube r → Tree A) (sites : List (LinkedSite A r)) :
    ∃ x, realized a first sites x (minimum (linkedValue a first sites)) ∧
      ∀ y z, realized a first sites y z → minimum (linkedValue a first sites) ≤ z := by
  sorry
end

section
variable {A : Type*}

theorem uniform_chain [Fintype A] (c : A → A → ℚ) (hc : ∀ a b, 0 ≤ c a b)
    (zero : ∀ a, c a a = 0) (a b : A) (on : Bool) (xs : List A) :
    ∃ ys : List A, ys.length = Fintype.card A - 2 ∧
      chainCharge c a b on ys ≤ chainCharge c a b on xs := by
  sorry
end

section
variable {A : Type*}

theorem common_multiple (q : ℕ) :
    0 < (Finset.Icc 1 q).lcm id ∧
      ∀ d ∈ Finset.Icc 1 q, d ∣ (Finset.Icc 1 q).lcm id := by
  sorry
end

section
variable {A : Type*}

theorem remove_period [Fintype A] (P : ℕ)
    (multiple : ∀ d ∈ Finset.Icc 1 (Fintype.card A), d ∣ P)
    (c : A → A → ℚ) (hc : ∀ a b, 0 ≤ c a b) (a : A) (xs : List A)
    (p : chainBound (Fintype.card A) P ≤ xs.length) :
    ∃ ys : List A, ys.length + P = xs.length ∧
      endpoint a ys = endpoint a xs ∧ walkCost c a ys ≤ walkCost c a xs := by
  sorry
end

section
variable {A : Type*}

theorem shared_length [Fintype A] [Nonempty A] {I : Type*} (P : ℕ) (pos : 0 < P)
    (multiple : ∀ d ∈ Finset.Icc 1 (Fintype.card A), d ∣ P)
    (c : I → A → A → ℚ) (hc : ∀ i a b, 0 ≤ c i a b)
    (a b : I → A) (active : I → Bool) (m : ℕ)
    (xs : I → List A) (h : ∀ i, (xs i).length = m) :
    ∃ n < chainBound (Fintype.card A) P, ∃ ys : I → List A,
      (∀ i, (ys i).length = n) ∧ ∀ i,
        chainCharge (c i) (a i) (b i) (active i) (ys i) ≤
        chainCharge (c i) (a i) (b i) (active i) (xs i) := by
  sorry
end

section
variable {A : Type*}

theorem global_chains [Fintype A] [Nonempty A] {E I H : Type*}
    [Fintype E] [Fintype I] [Fintype H] [Nonempty H]
    (P : ℕ) (pos : 0 < P) (multiple : ∀ d ∈ Finset.Icc 1 (Fintype.card A), d ∣ P)
    (c : H → E → I → A → A → ℚ) (hc : ∀ h e i a b, 0 ≤ c h e i a b)
    (a b : H → E → I → A) (active : H → E → I → Bool) (fee : H → ℚ) :
    ∃ h m xs, compatibleChains m xs ∧ (∀ e, m e < chainBound (Fintype.card A) P) ∧
      ∀ h' m' ys, compatibleChains m' ys →
        historyCost c a b active fee h xs ≤ historyCost c a b active fee h' ys := by
  sorry
end

section
variable {A : Type*}

theorem forced_length (q : ℕ) [NeZero q] (m : ℕ) :
    (∀ d ∈ Finset.Icc 1 q, ∃ xs : List (Fin q), xs.length = m ∧
      chainCharge (cycleCharge d) 0 0 true xs = 0) ↔ (Finset.Icc 1 q).lcm id ∣ m+1 := by
  sorry
end

section
variable {A : Type*}

theorem length_cutoff {I : Type*} (c : I → A → A → ℚ) (s t : ℕ) (lt : s < t)
    (d : dominatesLength c s t) (m : ℕ) : ∃ n < t, dominatesLength c n m := by
  sorry
end

end LinkedParsimonyChallenge
