module
public import LocalParameterBox.Defs
public section
noncomputable section
namespace LocalParameterBox

theorem perturb_value (s : Plane) (m p : V) (t : ℝ) :
    val s (pert m p t) = val s p + t * dot s.slope (m-p) +
      s.slope 0*t^2 + s.slope 1*t^3 + s.slope 2*t^4 := by
  simp [val, pert, dot, Fin.sum_univ_succ, Pi.sub_apply]
  ring

theorem oracle_robust (D A : Finset Plane) (m p : V) (hmi : m ∈ interior (domain D))
    (hp : p ∈ domain D) (s : Plane) (hw : wins m p A s) :
    optimal A s p ∧ robust (domain D) A s := by
  -- For each competing plane, the first nonzero coefficient of the
  -- difference along pert has positive sign. Intersect finitely many
  -- right-neighbourhoods; active domain constraints have positive inward
  -- derivative unless the constraint vanishes identically.
  sorry

theorem grid_oracle (d : α → α → ℝ) (x y : List α) (m p : V) (T : Plane → Plane)
    (hzero : T zero = zero) (hadd : ∀ s t, T (plus s t) = plus (T s) (T t)) :
    ∃ s, oracle d x y m p T = some s ∧ wins m p (scores d x y T) s := by
  -- Induct on i+j. Each nonempty path has a final step and predecessor
  -- state. A zero reset is available at every grid coordinate. Lexicographic
  -- ordering is unchanged by adding the transformed increment.
  sorry

theorem vertices_span (D S : Finset Plane) (s : Plane) (compact : IsCompact (domain D)) :
    convexHull ℝ {p | extreme (cell (domain D) S s) p} = cell (domain D) S s := by
  -- A bounded intersection of finitely many closed affine halfspaces is a
  -- polytope, including when empty or of smaller affine dimension.
  sorry

theorem vertex_certificate (D A S : Finset Plane) (compact : IsCompact (domain D))
    (hs : S ⊆ A) (hne : S.Nonempty)
    (certificate : ∀ p, cellVertex (domain D) S p → agrees A S p) :
    ∀ p ∈ domain D, agrees A S p := by
  -- Choose a best known plane s at p. Every true plane is below s at each
  -- vertex of its cell, and the affine inequality persists on vertices_span.
  sorry

theorem extreme_subset {X : Type} [AddCommGroup X] [Module ℝ X] (K L : Set X)
    (p : X) (hl : L ⊆ K) (hp : p ∈ L) (h : extreme K p) : extreme L p := by
  exact ⟨hp,fun x hx y hy he => h.2 x (hl hx) y (hl hy) he⟩

theorem success_vertex (B : Set V) (A S : Finset Plane) (p : V)
    (hs : S ⊆ A) (hv : cellVertex B S p) (ha : agrees A S p) :
    p ∈ graphVertices B A := by
  -- A cell graph is an exposed face of epi B S. Its extreme point lies
  -- in the true epigraph at the same height by agreement. Use extreme_subset.
  sorry

theorem run_charges (B : Set V) (m : V) (A S : Finset Plane) (C : Finset V) (n : Nat)
    (h : Run B m A S C n) : n = S.card + C.card := by
  induction h with
  | start s _ => simp
  | success old p hv fresh ok ih => simp [Finset.card_insert_of_notMem fresh,ih] <;> omega
  | cut old p s hv fresh win viol ih =>
    have hnew : s ∉ _ := fun hs => (lt_irrefl _ (viol s hs))
    simp [Finset.card_insert_of_notMem hnew,ih] <;> omega

theorem run_invariant (D A S : Finset Plane) (m : V) (C : Finset V) (n : Nat)
    (hmi : m ∈ interior (domain D)) (h : Run (domain D) m A S C n) :
    (∀ s ∈ S, robust (domain D) A s) ∧
    (∀ p ∈ C, p ∈ graphVertices (domain D) A ∧ agrees A S p) := by
  -- Induct on h. Cut adds a robust feasible plane, hence preserves agreement
  -- at earlier successes. Success uses success_vertex with the old invariant.
  sorry

theorem finite_graph (D A : Finset Plane) (compact : IsCompact (domain D)) :
    (graphVertices (domain D) A).Finite := by
  -- Take the union of the vertices of the finitely many bounded polyhedral
  -- cells. Every graph vertex belongs to this union.
  sorry

theorem query_bound (D A S : Finset Plane) (m : V) (C : Finset V) (n : Nat)
    (hmi : m ∈ interior (domain D)) (hcomp : IsCompact (domain D))
    (h : Run (domain D) m A S C n) :
    n ≤ ({s : Plane | robust (domain D) A s} : Set Plane).ncard +
      (graphVertices (domain D) A).ncard := by
  obtain ⟨hs,hc⟩ := run_invariant D A S m C n hmi h
  have hf : ({s : Plane | robust (domain D) A s} : Set Plane).Finite :=
    A.finite_toSet.subset (fun s h => h.1)
  rw [run_charges _ _ _ _ _ _ h]
  apply Nat.add_le_add
  · simpa using Set.ncard_le_ncard (show (S : Set Plane) ⊆ _ from hs) hf
  · simpa using Set.ncard_le_ncard (show (C : Set V) ⊆ _ from fun p hp => (hc p hp).1)
      (finite_graph D A hcomp)

theorem output (D A S : Finset Plane) (m : V) (C : Finset V) (n : Nat)
    (hmi : m ∈ interior (domain D)) (hcomp : IsCompact (domain D))
    (h : Run (domain D) m A S C n) (stop : done (domain D) S C) :
    (∀ p ∈ domain D, agrees A S p) ∧ (∀ s, s ∈ S ↔ robust (domain D) A s) := by
  obtain ⟨hs,hc⟩ := run_invariant D A S m C n hmi h
  have hne : S.Nonempty := by
    induction h with
    | start s win => exact ⟨s, by simp⟩
    | success old p hv fresh ok ih => exact ih
    | cut old p s hv fresh win viol ih => exact ⟨s, by simp⟩
  have all := vertex_certificate D A S hcomp (fun s h => (hs s h).1) hne
    (fun p hv => (hc p (stop p hv)).2)
  refine ⟨all,fun s => ⟨hs s,?_⟩⟩
  rintro ⟨hsa,U,_,⟨p,hp⟩,hUB,strict⟩
  obtain ⟨t,ht,_,hopt⟩ := all p (hUB hp)
  by_contra hmiss
  have hne' : t ≠ s := fun he => hmiss (he ▸ ht)
  exact (not_lt_of_ge (hopt s hsa)) (strict p hp t (hs t ht).1 hne')

theorem progress (D A S : Finset Plane) (m : V) (C : Finset V) (n : Nat)
    (hmi : m ∈ interior (domain D)) (h : Run (domain D) m A S C n)
    (unfinished : ¬ done (domain D) S C) :
    ∃ S' C', Run (domain D) m A S' C' (n+1) := by
  -- Pick an uncertified vertex, then a lexicographic maximum in finite A.
  -- Agreement gives success; otherwise every stored plane strictly loses.
  sorry

theorem bary_relative (Q : Finset V) (h : Q.Nonempty) :
    relativePoint (convexHull ℝ (Q : Set V)) (bary Q) := by
  -- The strictly positive uniform coefficients put the barycenter in the
  -- relative interior of a finite hull, even for a singleton Q.
  sorry

theorem face_ties (A : Finset Plane) (s : Plane) (G : Set V) (p q : V)
    (hs : ∀ z ∈ G, optimal A s z) (hp : relativePoint G p) (hq : relativePoint G q) :
    ∀ f ∈ A, optimal A f p ↔ optimal A f q := by
  -- s-f is affine and nonnegative on G. If zero at p, apply relativePoint
  -- to extend the segment q,p inside G. Then swap p,q for the converse.
  sorry

theorem path_face_ties (d : α → α → ℝ) (x y : List α) (T : Plane → Plane)
    (s : Plane) (G : Set V) (p q : V) (path : Path) (hpath : path ∈ paths x.length y.length)
    (hs : ∀ z ∈ G, optimal (scores d x y T) s z)
    (hp : relativePoint G p) (hq : relativePoint G q) :
    optimal (scores d x y T) (T (summary d x y path)) p ↔
    optimal (scores d x y T) (T (summary d x y path)) q := by
  apply face_ties (scores d x y T) s G p q hs hp hq
  simp only [scores, List.mem_toFinset, List.mem_map]
  exact ⟨path,hpath,rfl⟩

theorem chart_identity (s : Plane) (σ q : V) (hq : ∀ i, 0 ≤ q i) :
    chart q ∈ simplex ∧ 0 < mass (chart q) ∧
    val (change σ s) (chart q) = mass (chart q) * val s (signed σ q) := by
  have hsum : 0 ≤ ∑ i, q i := Finset.sum_nonneg (fun i _ => hq i)
  have hden : 0 < 1+∑ i, q i := by linarith
  have ht : mass (chart q) = 1/(1+∑ i, q i) := by
    simp only [mass,chart,← Finset.sum_div]
    field_simp
    ring
  refine ⟨⟨fun i => div_nonneg (hq i) hden.le,?_⟩,?_,?_⟩
  · have := (show 0 < mass (chart q) by rw [ht]; positivity)
    simpa [mass] using (by linarith : ∑ i, chart q i ≤ 1)
  · rw [ht]; positivity
  · rw [ht]
    simp [val,dot,chart,change,signed,Fin.sum_univ_succ] at *
    field_simp <;> ring

theorem chart_inverse (z : V) (hz : z ∈ simplex) (ht : 0 < mass z) :
    (∀ i, 0 ≤ z i / mass z) ∧ chart (fun i => z i / mass z) = z := by
  refine ⟨fun i => div_nonneg (hz.1 i) ht.le,?_⟩
  funext i
  simp only [chart,← Finset.sum_div]
  unfold mass at *
  field_simp <;> ring

theorem chart_ties (A : Finset Plane) (σ q : V) (hq : ∀ i, 0 ≤ q i) (s : Plane)
    (hs : s ∈ A) : optimal A s (signed σ q) ↔
      optimal (A.image (change σ)) (change σ s) (chart q) := by
  obtain ⟨_,ht,he⟩ := chart_identity s σ q hq
  constructor
  · intro h
    refine ⟨Finset.mem_image_of_mem _ hs,?_⟩
    intro t hmem
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hmem
    rw [(chart_identity u σ q hq).2.2,he]
    exact mul_le_mul_of_nonneg_left (h.2 u hu) ht.le
  · intro h
    refine ⟨hs,?_⟩
    intro t hmem
    have hh := h.2 (change σ t) (Finset.mem_image_of_mem _ hmem)
    rw [(chart_identity t σ q hq).2.2,he] at hh
    exact (mul_le_mul_left ht).mp hh
end LocalParameterBox
