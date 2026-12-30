import RootedArcAddition.OrderedAntichains

namespace RootedArcAddition

/-- Map a path when each edge maps to a directed path. -/
theorem reach_map {V W : Type*} {E : V → V → Prop} {F : W → W → Prop}
    (f : V → W) (hmap : ∀ {u v}, E u v → Reach F (f u) (f v))
    {u v : V} (p : Reach E u v) : Reach F (f u) (f v) := by
  induction p with
  | refl => exact .refl
  | tail p e ih => exact ih.trans (hmap e)

/-- Every old path lifts through an edge subdivision. -/
theorem reach_subdivide_lift {V : Type*} (E : V → V → Prop) (a b s : V)
    {u v : V} (p : Reach E u v) : Reach (Subdivided E a b s) u v := by
  apply reach_map id (E := E) (F := Subdivided E a b s) ?_ p
  intro x y hxy
  by_cases hpair : x = a ∧ y = b
  · rcases hpair with ⟨hxa, hyb⟩
    subst x
    subst y
    have before : Subdivided E a b s a s := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have after : Subdivided E a b s s b := Or.inr (Or.inr ⟨rfl, rfl⟩)
    exact (Relation.ReflTransGen.single before).trans (Relation.ReflTransGen.single after)
  · exact Relation.ReflTransGen.single (Or.inl ⟨hxy, hpair⟩)

/-- Subdivision preserves reachability between vertices other than the fresh one. -/
theorem reach_subdivide_iff {V : Type*} [DecidableEq V]
    (E : V → V → Prop) (a b s : V) (hab : E a b)
    (fresh : ∀ x, ¬E s x ∧ ¬E x s) {u v : V} (hus : u ≠ s) (hvs : v ≠ s) :
    Reach (Subdivided E a b s) u v ↔ Reach E u v := by
  constructor
  · intro p
    let collapse : V → V := fun x => if x = s then a else x
    have has : a ≠ s := by intro h; subst a; exact (fresh b).1 hab
    have hbs : b ≠ s := by intro h; subst b; exact (fresh a).2 hab
    have edge_map : ∀ {x y}, Subdivided E a b s x y →
        Reach E (collapse x) (collapse y) := by
      intro x y hxy
      rcases hxy with ⟨he, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hxs : x ≠ s := by intro h; subst x; exact (fresh y).1 he
        have hys : y ≠ s := by intro h; subst y; exact (fresh x).2 he
        simpa [collapse, hxs, hys] using (Relation.ReflTransGen.single he)
      · simp only [collapse, has, if_false, if_true]
        exact .refl
      · simpa [collapse, hbs] using (Relation.ReflTransGen.single hab)
    have hp := reach_map collapse edge_map p
    simpa [collapse, hus, hvs] using hp
  · exact reach_subdivide_lift E a b s

/- A raw legal arc addition on a graph with vertices numbered below `count`.
No phylogenetic restriction is required for the obstruction, so this includes
all legal additions to rooted phylogenetic networks. -/
/-- The abstract one-insertion certificate follows from the actual graph operation. -/
def RawStep.certified {I : Type*} {E F : ℕ → ℕ → Prop} {count : ℕ}
    (step : RawStep E F count) (sets : I → Set ℕ)
    (hbound : ∀ i {v}, v ∈ sets i → v < count) :
    CertifiedStep sets (Reach E) (Reach F) := by
  let E₁ := Subdivided E step.sourceTail step.sourceHead count
  let E₂ := Subdivided E₁ step.targetTail step.targetHead (count+1)
  have old_fresh : ∀ x, ¬E count x ∧ ¬E x count := by
    intro x
    constructor <;> intro h
    · have := (step.bounded h).1; omega
    · have := (step.bounded h).2; omega
  have hsource := step.bounded step.source
  have htarget := step.bounded step.target
  have target₁ : E₁ step.targetTail step.targetHead := by
    refine Or.inl ⟨step.target, ?_⟩
    rintro ⟨h₁, h₂⟩
    apply step.different
    exact Prod.ext h₁.symm h₂.symm
  have bound₁ : ∀ {u v}, E₁ u v → u < count+1 ∧ v < count+1 := by
    intro u v h
    rcases h with ⟨he, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := step.bounded he; omega
    · omega
    · omega
  have fresh₁ : ∀ x, ¬E₁ (count+1) x ∧ ¬E₁ x (count+1) := by
    intro x
    constructor <;> intro h
    · have := (bound₁ h).1; omega
    · have := (bound₁ h).2; omega
  have middle_iff {u v} (hu : u < count) (hv : v < count) :
      Reach E₂ u v ↔ Reach E u v := by
    calc
      Reach E₂ u v ↔ Reach E₁ u v :=
        reach_subdivide_iff E₁ step.targetTail step.targetHead (count+1)
          target₁ fresh₁ (by omega) (by omega)
      _ ↔ Reach E u v :=
        reach_subdivide_iff E step.sourceTail step.sourceHead count
          step.source old_fresh (by omega) (by omega)
  have final_iff {u v} : Reach F u v ↔ Reach (AddArc E₂ count (count+1)) u v := by
    constructor
    · exact reach_mono (fun {_ _} h => (step.result _ _).mp h)
    · exact reach_mono (fun {_ _} h => (step.result _ _).mpr h)
  have no_reverse : ¬Reach E₂ (count+1) count := by
    apply no_reverse_of_antisymmetric E₂ count (count+1) (by omega)
    intro u v huv hvu
    exact step.acyclic (final_iff.mpr huv) (final_iff.mpr hvu)
  refine ⟨Reach E₂, count, count+1, ?_, no_reverse, ?_, ?_⟩
  · intro u v w huv hvw; exact huv.trans hvw
  · intro i j u v hu hv
    exact middle_iff (hbound i hu) (hbound j hv)
  · intro i j u v hu hv
    exact final_iff.trans (reach_add_arc_iff E₂ count (count+1) u v)

/-- Every original directed path survives a raw arc addition. -/
theorem RawStep.reach_lift {E F : ℕ → ℕ → Prop} {count : ℕ}
    (step : RawStep E F count) {u v : ℕ} (h : Reach E u v) : Reach F u v := by
  let E₁ := Subdivided E step.sourceTail step.sourceHead count
  let E₂ := Subdivided E₁ step.targetTail step.targetHead (count+1)
  have h₁ : Reach E₁ u v :=
    reach_subdivide_lift E step.sourceTail step.sourceHead count h
  have h₂ : Reach E₂ u v :=
    reach_subdivide_lift E₁ step.targetTail step.targetHead (count+1) h₁
  have h₃ : Reach (AddArc E₂ count (count+1)) u v :=
    reach_mono (fun {_ _} h => Or.inl h) h₂
  exact reach_mono (fun {_ _} h => (step.result _ _).mpr h) h₃

/-- The universal lower bound stated directly for sequential raw graph operations.
The final leaf assignment is obtained by choosing descendant leaves in a support
arborescence; vertices assigned to the same leaf lie on one directed root-to-leaf path. -/
theorem raw_sequence_lower_bound {base q n k : ℕ}
    (A : Fin q → Finset ℕ) (stage : ℕ → ℕ → ℕ → Prop)
    (hbound : ∀ i {v}, v ∈ A i → v < base)
    (hsize : ∀ i, n < (A i).card)
    (hinitial : ∀ i, Antichain (Reach (stage 0)) (A i : Set ℕ))
    (hordered : ∀ i j, i < j →
      Ordered (Reach (stage 0)) (A i : Set ℕ) (A j : Set ℕ))
    (steps : ∀ t < k, RawStep (stage t) (stage (t+1)) (base+2*t))
    (leaf : ℕ → Fin n)
    (hchain : ∀ i, ∀ u ∈ A i, ∀ v ∈ A i,
      leaf u = leaf v → Reach (stage k) u v ∨ Reach (stage k) v u) : q ≤ k := by
  have persist : ∀ t, t ≤ k → ∀ {u v}, Reach (stage 0) u v → Reach (stage t) u v := by
    intro t
    induction t with
    | zero => intro _ u v h; exact h
    | succ t ih =>
      intro ht u v h
      exact (steps t (by omega)).reach_lift (ih (by omega) h)
  apply ordered_antichain_lower_bound A (fun t => Reach (stage t))
    hsize hinitial ?_ ?_ leaf hchain
  · intro t ht i j hij u hu v hv
    exact persist t (by omega) (hordered i j hij hu hv)
  · intro t ht
    exact (steps t ht).certified (fun i => (A i : Set ℕ))
      (by intro i v hv; have := hbound i hv; omega)

end RootedArcAddition
