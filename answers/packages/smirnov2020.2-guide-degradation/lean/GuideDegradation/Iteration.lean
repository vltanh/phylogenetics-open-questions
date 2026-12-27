module
public import GuideDegradation.Caterpillar

@[expose] public section
namespace GuideDegradation
open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}

theorem candidate_centroid (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    {k : ℕ} (hUk : U.card = k) (hVk : V.card = k)
    {T : Finset (Split α β)} (hT : T ∈ candidates U V E F)
    (s : Split α β) : Centroid k T s ↔ s = none := by
  obtain ⟨⟨e,f⟩,h,rfl⟩ := mem_image.mp hT
  exact merge_centroid hE hF (mem_product.mp h).1 (mem_product.mp h).2 hUk hVk s

/-- Every allowed tie choice of one exact two-block centroid/GTM step gives
the guide. The restriction and unique-centroid lemmas above justify that the
constraint family really is unchanged by recomputing the decomposition. -/
theorem centroid_step_singleton (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    {k : ℕ} (hUk : U.card = k) (hVk : V.card = k)
    {G T : Finset (Split α β)} (hG : G ∈ candidates U V E F)
    (hT : T ∈ candidates U V E F) :
    stepOutputs k (candidates U V E F) G T = {G} := by
  classical
  have hc : ∀ s, Centroid k T s ↔ s = none := candidate_centroid hE hF hUk hVk hT
  rw [stepOutputs, ite_eq_left hc]
  ext R
  have hopt := feasible_guide_unique hG (candidates_uniform_card hE hF)
    (T := R)
  simp only [mem_filter, mem_singleton, hopt]
  constructor
  · exact fun h => h.2
  · rintro rfl; exact ⟨hG,rfl⟩

/-- The guide is reached after one iteration and then persists forever,
for every allowed sequence of optimizer choices. -/
theorem persistent_fixed_guide (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    {k : ℕ} (hUk : U.card = k) (hVk : V.card = k)
    {G : Finset (Split α β)} (hG : G ∈ candidates U V E F)
    (T : ℕ → Finset (Split α β)) (h0 : T 0 ∈ candidates U V E F)
    (hstep : ∀ n, T (n+1) ∈ stepOutputs k (candidates U V E F) G (T n)) :
    ∀ n, T (n+1) = G := by
  intro n
  induction n with
  | zero =>
    have h := hstep 0
    rw [centroid_step_singleton hE hF hUk hVk hG h0] at h
    exact mem_singleton.mp h
  | succ n ih =>
    have h := hstep (n+1)
    rw [ih, centroid_step_singleton hE hF hUk hVk hG hG] at h
    exact mem_singleton.mp h

/-- Arbitrarily large, exact-input, perfect-start instances attain maximal
two-block error at every positive iteration. -/
theorem caterpillar_iterations {m : ℕ} (hm : 1 ≤ m)
    (T : ℕ → Finset (Split ℕ ℕ))
    (h0 : T 0 = merge (catTaxa m) (catTaxa m) (catEdges m) (catEdges m)
      (catNear m) (catNear m))
    (hstep : ∀ n, T (n+1) ∈ stepOutputs (m+2)
      (candidates (catTaxa m) (catTaxa m) (catEdges m) (catEdges m))
      (merge (catTaxa m) (catTaxa m) (catEdges m) (catEdges m) (catFar m) (catFar m))
      (T n)) :
    ∀ n, loss (T (n+1)) (T 0) = 2*m := by
  have hG := merge_mem_candidates (U := catTaxa m) (V := catTaxa m)
    (catFar_mem m) (catFar_mem m)
  have hT0 : T 0 ∈ candidates (catTaxa m) (catTaxa m) (catEdges m) (catEdges m) := by
    rw [h0]
    exact merge_mem_candidates (catNear_mem hm) (catNear_mem hm)
  have hi := persistent_fixed_guide (catEdges_good m) (catEdges_good m)
    (catTaxa_card m) (catTaxa_card m) hG T hT0 hstep
  intro n
  rw [hi n,h0,sharp_degradation hm hm]
  omega

/-- A concrete infinite execution witnesses non-vacuity of the fixed-point
statement: the true tree at time zero and the wrong guide at every later time. -/
theorem extremalSequence_valid {m : ℕ} (hm : 1 ≤ m) :
    (∀ n, extremalSequence m (n+1) ∈ stepOutputs (m+2)
      (candidates (catTaxa m) (catTaxa m) (catEdges m) (catEdges m))
      (merge (catTaxa m) (catTaxa m) (catEdges m) (catEdges m) (catFar m) (catFar m))
      (extremalSequence m n)) ∧
    (∀ n, loss (extremalSequence m (n+1)) (extremalSequence m 0) = 2*m) := by
  have hG := merge_mem_candidates (U := catTaxa m) (V := catTaxa m)
    (catFar_mem m) (catFar_mem m)
  have hT := merge_mem_candidates (U := catTaxa m) (V := catTaxa m)
    (catNear_mem hm) (catNear_mem hm)
  have hstep : ∀ n, extremalSequence m (n+1) ∈ stepOutputs (m+2)
      (candidates (catTaxa m) (catTaxa m) (catEdges m) (catEdges m))
      (merge (catTaxa m) (catTaxa m) (catEdges m) (catEdges m) (catFar m) (catFar m))
      (extremalSequence m n) := by
    intro n
    cases n with
    | zero =>
      simp only [extremalSequence]
      rw [centroid_step_singleton (catEdges_good m) (catEdges_good m)
        (catTaxa_card m) (catTaxa_card m) hG hT]
      exact mem_singleton_self _
    | succ n =>
      simp only [extremalSequence]
      rw [centroid_step_singleton (catEdges_good m) (catEdges_good m)
        (catTaxa_card m) (catTaxa_card m) hG hG]
      exact mem_singleton_self _
  exact ⟨hstep, caterpillar_iterations hm (extremalSequence m) rfl hstep⟩

end GuideDegradation
