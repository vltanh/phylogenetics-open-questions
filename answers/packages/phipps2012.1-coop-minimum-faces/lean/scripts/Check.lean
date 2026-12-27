import CoopMinimumFaces.Solution

open CoopMinimumFaces

example (g : PlaneMap) (h : normalized g) :
    hiddenCount g + 2 ≤ g.terminals.length + 2 * rank g ∧
    g.edges.length + 3 ≤ 2 * g.terminals.length + 3 * rank g := by
  exact normalized_size_bounds g h

example (g : PlaneMap) (d : MetricTable)
    (h : isCOOP g) (dist : realizes g d) :
    ∃ small, normalized small ∧ realizes small d ∧
      small.terminals.length = g.terminals.length ∧ rank small ≤ rank g ∧
      small.vertices.card ≤ g.terminals.length + 2 * Nat.choose (Nat.choose g.terminals.length 2) 2 := by
  exact small_realization g d h dist

example (g : PlaneMap) (d : MetricTable) (c : connected g) (w : nonnegative g)
    (terms : ∀ t ∈ g.terminals, t ∈ g.vertices) :
    realizes g d ↔ ∃ p, satisfiesPotential g d p := by
  exact certificate_exact g d c w terms

example (g : PlaneMap) (w : nonnegative g)
    (allGaps : g.terminals.toFinset ⊆ g.vertices)
    {a b : Finset ℕ} (ab : a ⊆ b) (bgaps : b ⊆ g.terminals.toFinset) :
    (∃ u, minimalCheapest g a u) ∧ (∃ v, minimalCheapest g b v) ∧
    ∀ u v, minimalCheapest g a u → minimalCheapest g b v → u ⊆ v := by
  exact cheapest_sides_are_nested g w allGaps ab bgaps

example (n cap : ℕ) (d : MetricTable)
    (nt : 3 ≤ n) (dist : wellFormedTable n d) :
    (∃ g, isCOOP g ∧ g.terminals.length = n ∧ realizes g d ∧ rank g ≤ cap) ↔
    ∃ dual, diskEmbedded dual ∧ dual.terminals.length = n ∧
      cutRealizes dual d ∧ hiddenCount dual ≤ cap := by
  exact bounded_faces_iff_bounded_hidden n cap d nt dist

example (n lower : ℕ) (d : MetricTable)
    (bound : ∀ g, diskEmbedded g → g.terminals.length = n → realizes g d →
      lower ≤ g.edges.length)
    (g : PlaneMap) (coop : isCOOP g) (nTaxa : g.terminals.length = n) (values : realizes g d) :
    lower + 3 ≤ 2 * n + 3 * rank g := by
  exact faces_lower_from_edges n lower d bound g coop nTaxa values


example : twin 5 = 4 := by decide +kernel

def cornerExample : PlaneMap :=
  ⟨{0,1,2}, [⟨0,1,2⟩,⟨1,2,1⟩],
    fun v => if v = 0 then [0] else if v = 1 then [1,2] else [3], [0,2]⟩

example : faceOrbit cornerExample 0 = [0,2,3,1] := by decide +kernel
example : cutCost cornerExample {1,2} = 2 := by decide +kernel
example : gapInterval cornerExample 0 1 = {0} := by decide +kernel
