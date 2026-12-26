module

public import PathRealization.Defs

@[expose] public section

namespace PathRealization

/-- Every position of a selected path is in the component of its initial vertex. -/
theorem reachable_along_path {m : ℕ} {G : SimpleGraph (Fin m)} {s t : Fin m}
    {d : ℕ} {p : Fin (d + 1) ↪ Fin m} (hp : IsPath G s t d p) (i : Fin (d + 1)) :
    G.Reachable s (p i) := by
  induction i using Fin.induction with
  | zero => rw [hp.1]
  | succ i ih => exact ih.trans (hp.2.2 i).reachable

/-- A strict internal position of a simple path has at least two neighbors. -/
theorem internal_position_degree {m : ℕ} {G : SimpleGraph (Fin m)} {s t : Fin m}
    {d : ℕ} {p : Fin (d + 1) ↪ Fin m} (hp : IsPath G s t d p)
    (i : Fin (d + 1)) (hfirst : i ≠ 0) (hlast : i ≠ Fin.last d) :
    2 ≤ degree G (p i) := by
  have hi : i.val ≠ 0 := fun h => hfirst (Fin.ext h)
  have hj : i.val ≠ d := fun h => hlast (Fin.ext h)
  let left : Fin d := ⟨i.val - 1, by omega⟩
  let right : Fin d := ⟨i.val, by omega⟩
  have hl : left.succ = i := Fin.ext (by dsimp [left]; omega)
  have hr : right.castSucc = i := Fin.ext rfl
  have hne : p left.castSucc ≠ p right.succ := by
    intro h
    have heq := congrArg Fin.val (p.injective h)
    simp only [Fin.val_castSucc, Fin.val_succ] at heq
    dsimp [left,right] at heq
    omega
  have hleft : p left.castSucc ∈ G.neighborSet (p i) := by
    rw [← hl]
    exact (hp.2.2 left).symm
  have hright : p right.succ ∈ G.neighborSet (p i) := by
    rw [← hr]
    exact hp.2.2 right
  have hsub : ({p left.castSucc, p right.succ} : Set (Fin m)) ⊆ G.neighborSet (p i) := by
    rintro u (heq | heq)
    · rwa [heq]
    · rwa [heq]
  simpa only [Set.ncard_pair hne, degree] using Set.ncard_le_ncard hsub

/-- The selected-path union is connected and its unlabelled vertices have degree two or three. -/
theorem admissible_core_structure {n : ℕ} (hn : 2 ≤ n) (D : Demand n) (hD : Admissible D) :
    ∃ m, m ≤ n + positions D ∧ ∃ H : LabeledGraph n m,
      H.graph.Preconnected ∧ Fits D H ∧ (∀ x, degree H.graph (H.leaf x) = 1) ∧
        ∀ v, (∀ x, H.leaf x ≠ v) → degree H.graph v = 2 ∨ degree H.graph v = 3 := by
  obtain ⟨m, hm, H, paths, hp, covered, _, degreeLeaf, degreeInternal⟩ := hD
  let first : Fin n := ⟨0, by omega⟩
  have linked (x : Fin n) : H.graph.Reachable (H.leaf first) (H.leaf x) := by
    by_cases eq : x = first
    · subst x; rfl
    · have lt : first < x := by
        change 0 < x.val
        have : x.val ≠ 0 := fun heq => eq (Fin.ext heq)
        omega
      have reach := reachable_along_path (hp first x lt) (Fin.last (D.dist first x))
      rwa [(hp first x lt).2.1] at reach
  have connected (v : Fin m) : H.graph.Reachable (H.leaf first) v := by
    rcases covered v with ⟨x, rfl⟩ | ⟨x, y, h, j, rfl⟩
    · exact linked x
    · exact (linked x).trans (reachable_along_path (hp x y h) j)
  refine ⟨m, hm, H, fun u v => (connected u).symm.trans (connected v),
    fun x y h => ⟨paths x y h, hp x y h⟩, degreeLeaf, ?_⟩
  intro v unlabelled
  rcases covered v with ⟨x, hx⟩ | ⟨x, y, h, j, rfl⟩
  · exact (unlabelled x hx).elim
  · have hfirst : j ≠ 0 := fun hj => unlabelled x (by rw [hj, (hp x y h).1])
    have hlast : j ≠ Fin.last (D.dist x y) := fun hj => unlabelled y (by rw [hj, (hp x y h).2.1])
    have lower := internal_position_degree (hp x y h) j hfirst hlast
    have upper := degreeInternal _ unlabelled
    omega

end PathRealization
