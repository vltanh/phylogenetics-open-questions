module

public import SideProfiles.WitnessDefs

@[expose] public section

namespace SideProfiles

/-- Distance layers are certified by unit edge changes and a descending predecessor. -/
theorem dist_from_layers {V : Type} (G : SimpleGraph V) (s : V) (level : V → ℕ)
    (root : level s = 0)
    (step : ∀ u v, G.Adj u v → level v ≤ level u + 1)
    (prev : ∀ v, v ≠ s → ∃ u, G.Adj u v ∧ level u + 1 = level v)
    (v : V) : G.dist s v = level v := by
  have lower {a b : V} (w : G.Walk a b) : level b ≤ level a + w.length := by
    induction w with
    | nil => simp
    | cons edge w ih =>
      have h := step _ _ edge
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have shortest (k : ℕ) (x : V) (hx : level x = k) :
      ∃ w : G.Walk s x, w.length = level x := by
    induction k using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      by_cases same : x = s
      · subst x
        exact ⟨.nil, by simp [root]⟩
      · obtain ⟨u, edge, depth⟩ := prev x same
        obtain ⟨w, hw⟩ := ih (level u) (by omega) u rfl
        exact ⟨w.concat edge, by simpa [hw] using depth⟩
  obtain ⟨w, hw⟩ := shortest (level v) v rfl
  have upper := G.dist_le w
  obtain ⟨p, hp⟩ := (show G.Reachable s v from ⟨w⟩).exists_walk_length_eq_dist
  have bound := lower p
  omega

/-- Check a proposed distance matrix for a finite edge list and labelled vertices. -/
theorem certify_matrix {m n : ℕ} (edges : List (Fin m × Fin m)) (leaf : Fin n → Fin m)
    (layers : Fin n → Fin m → ℕ) (pred : Fin n → Fin m → Fin m)
    (root : ∀ i, layers i (leaf i) = 0)
    (step : ∀ i, edges.all (fun e => decide
      (layers i e.1 ≤ layers i e.2 + 1 ∧ layers i e.2 ≤ layers i e.1 + 1)) = true)
    (prev : ∀ i v, v ≠ leaf i → (listedGraph edges).Adj (pred i v) v ∧
      layers i (pred i v) + 1 = layers i v)
    (i j : Fin n) : (listedGraph edges).dist (leaf i) (leaf j) = layers i (leaf j) := by
  apply dist_from_layers _ _ _ (root i) _ _
  · intro u v uv
    rcases uv.2 with huv | hvu
    · exact (of_decide_eq_true (List.all_eq_true.mp (step i) (u, v) huv)).2
    · exact (of_decide_eq_true (List.all_eq_true.mp (step i) (v, u) hvu)).1
  · exact fun v h => ⟨pred i v, prev i v h⟩

end SideProfiles
