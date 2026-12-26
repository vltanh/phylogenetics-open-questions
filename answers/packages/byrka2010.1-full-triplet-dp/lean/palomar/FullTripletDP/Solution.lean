import FullTripletDP.Main

namespace FullTripletDPChallenge

open FullTripletDP

theorem choose2_add (m n : ℕ) :
    choose2 (m + n) = choose2 m + choose2 n + m * n := by
  exact FullTripletDP.choose2_add (m := m) (n := n)

theorem choose3_add (m n : ℕ) :
    choose3 (m + n) = choose3 m + choose3 n + choose2 m * n + m * choose2 n := by
  exact FullTripletDP.choose3_add (m := m) (n := n)

theorem pairs_partition (xs : List ℕ) :
    choose2 xs.sum = (xs.map choose2).sum + pairMass xs := by
  exact FullTripletDP.pairs_partition (xs := xs)

theorem compositional_count (c : Multiplicities) (xs : List Side) :
    rawCount c xs = choose3 (massTotal xs) + extraCount c xs := by
  exact FullTripletDP.compositional_count (c := c) (xs := xs)

theorem sides_separate (c : Multiplicities) (diagonal : ∀ a, c.two a a = 0)
    (xs : List Side) :
    extraCount c xs = sideSum Side.gain xs + rowTerm c xs + thirdExtra c xs := by
  exact FullTripletDP.sides_separate (c := c) (diagonal := diagonal) (xs := xs)

theorem side_score_moment (E : ℕ → ℕ) (B : ℕ) (xs : List ℕ) :
    sideScore E B xs = (xs.map E).sum + B * pairMass xs := by
  exact FullTripletDP.side_score_moment (E := E) (B := B) (xs := xs)

theorem compositions_exact (n : ℕ) (xs : List ℕ) :
    xs ∈ compositions n ↔ ValidComposition n xs := by
  exact FullTripletDP.compositions_exact (n := n) (xs := xs)

theorem side_dp_upper (E : ℕ → ℕ) (B n : ℕ) (xs : List ℕ)
    (valid : ValidComposition n xs) : sideScore E B xs ≤ sideDP E B n := by
  exact FullTripletDP.side_dp_upper (E := E) (B := B) (n := n) (xs := xs) (valid := valid)

theorem side_dp_attains (E : ℕ → ℕ) (B n : ℕ) :
    ∃ xs, ValidComposition n xs ∧ sideDP E B n = sideScore E B xs := by
  exact FullTripletDP.side_dp_attains (E := E) (B := B) (n := n)

theorem side_dp_zero (E : ℕ → ℕ) (B : ℕ) : sideDP E B 0 = 0 := by
  exact FullTripletDP.side_dp_zero (E := E) (B := B)

theorem side_dp_recurrence (E : ℕ → ℕ) (B n : ℕ) :
    sideDP E B (n + 1) = (Finset.range (n + 1)).sup
      (fun k => E (k + 1) + sideDP E B (n - k) + B * (k + 1) * (n - k)) := by
  exact FullTripletDP.side_dp_recurrence (E := E) (B := B) (n := n)

theorem independent_sides (d : ℕ) (E : ℕ → ℕ) (S B : Fin d → ℕ) (K : ℕ) :
    (∀ xs : Fin d → List ℕ, (∀ i, ValidComposition (S i) (xs i)) →
      K + ∑ i, sideScore E (B i) (xs i) ≤ K + ∑ i, sideDP E (B i) (S i)) ∧
    ∃ xs : Fin d → List ℕ, (∀ i, ValidComposition (S i) (xs i)) ∧
      K + ∑ i, sideScore E (B i) (xs i) = K + ∑ i, sideDP E (B i) (S i) := by
  exact FullTripletDP.independent_sides (d := d) (E := E) (S := S) (B := B) (K := K)

theorem side_order_invariant (E : ℕ → ℕ) (B : ℕ) (xs ys : List ℕ)
    (perm : xs.Perm ys) : sideScore E B xs = sideScore E B ys := by
  exact FullTripletDP.side_order_invariant (E := E) (B := B) (xs := xs) (ys := ys) (perm := perm)

theorem optimum_bellman (F : RecipeFamily) (n : ℕ) :
    optimum F n = bellman F (optimum F) n := by
  exact FullTripletDP.optimum_bellman (F := F) (n := n)

theorem representation_optimum (F : RecipeFamily) (n : ℕ) :
    Derives F n (optimum F n) ∧ ∀ g, Derives F n g → g ≤ optimum F n := by
  exact FullTripletDP.representation_optimum (F := F) (n := n)

theorem side_children_smaller (n S : ℕ) (xs : List ℕ)
    (valid : ValidComposition S xs) (small : S < n) :
    ∀ a ∈ xs, 0 < a ∧ a < n := by
  exact FullTripletDP.side_children_smaller (n := n) (S := S) (xs := xs) (valid := valid) (small := small)

theorem side_coefficient_bound (d n : ℕ) (S δ : Fin d → ℕ)
    (total : (∑ i, S i) ≤ n) (bounds : ∀ i, δ i ≤ 2) :
    (∑ i, δ i * S i) ≤ 2 * n := by
  exact FullTripletDP.side_coefficient_bound (d := d) (n := n) (S := S) (δ := δ) (total := total) (bounds := bounds)

theorem generator_side_bound (m k s e : ℕ)
    (sinks : s ≤ k)
    (balance : 2 + 2 * m + (k - s) = m + 2 * k)
    (edges : e = 2 + 2 * m + (k - s)) :
    e + s + 2 ≤ 5 * k := by
  exact FullTripletDP.generator_side_bound (m := m) (k := k) (s := s) (e := e) (sinks := sinks) (balance := balance) (edges := edges)

theorem vector_count_bound (d N : ℕ) :
    (boundedVectors d N).card ≤ (N + 1) ^ d := by
  exact FullTripletDP.vector_count_bound (d := d) (N := N)

theorem side_transition_bound (N : ℕ) :
    (sideTransitions N).card ≤ (N + 1) ^ 2 * (2 * N + 1) := by
  exact FullTripletDP.side_transition_bound (N := N)

theorem probe_graph_certificate :
    probes.all probeShape = true ∧ probes.all probeSwitchings = true := by
  exact FullTripletDP.probe_graph_certificate

theorem coefficient_certificate : probes.map probeTable = expectedTables := by
  exact FullTripletDP.coefficient_certificate

end FullTripletDPChallenge
