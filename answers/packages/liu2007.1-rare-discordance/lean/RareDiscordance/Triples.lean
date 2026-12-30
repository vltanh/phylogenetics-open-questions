module

public import RareDiscordance.Contamination

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance

variable {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `thm:overlap` Every event difference is bounded by total variation. -/
theorem event_bound (p q : X → K) (hp : ProbabilityVector p) (hq : ProbabilityVector q)
    (A : Finset X) : mass p A - mass q A ≤ distance p q := by
  have h (x : X) : p x - q x ≤ max (p x) (q x) - q x :=
    sub_le_sub (le_max_left _ _) le_rfl
  rw [mass, mass, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ A, (max (p x) (q x) - q x) := Finset.sum_le_sum fun x _ => h x
    _ ≤ ∑ x, (max (p x) (q x) - q x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun _ _ _ => sub_nonneg.mpr (le_max_right _ _))
    _ = _ := by rw [Finset.sum_sub_distrib, max_mass _ _ hp hq, hq.2]; ring

/-- `thm:sharp` A shared mixture component gives an upper bound on variation. -/
theorem common_component (p q c p' q' : X → K) (u : K)
    (hp : ProbabilityVector p) (hq : ProbabilityVector q)
    (hp' : ProbabilityVector p') (hq' : ProbabilityVector q') (hu : u ≤ 1)
    (ep : p = blend (1 - u) c p') (eq : q = blend (1 - u) c q') :
    distance p q ≤ 1 - u := by
  let A := positiveSide p q
  have h (d : X → K) :
      mass (blend (1 - u) c d) A = u * mass c A + (1 - u) * mass d A := by
    simp only [blend, mass, Finset.sum_add_distrib, ← Finset.mul_sum, sub_sub_cancel]
  rw [attaining_side p q hp hq]
  change mass p A - mass q A ≤ 1 - u
  have hp₀ := congrArg (fun t => mass t A) ep
  have hq₀ := congrArg (fun t => mass t A) eq
  change mass p A = _ at hp₀
  change mass q A = _ at hq₀
  rw [hp₀, hq₀, h, h]
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hu) (vector_mass hp' A).2,
    mul_nonneg (sub_nonneg.mpr hu) (vector_mass hq' A).1]

lemma triple_law (i : Fin 3) (u : K) (hu : 0 ≤ u ∧ u ≤ 1) :
    ProbabilityVector (triple i u) := by
  constructor
  · intro j
    unfold triple
    split <;> linarith [hu.1, hu.2]
  · have e (j : Fin 3) : triple i u j = u / 3 + (if j = i then 1 - u else 0) := by
      unfold triple
      split <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.sum_ite_eq', nsmul_eq_mul]
    push_cast
    ring

/-- `thm:sharp` A distinguishing triple gives a lower bound on full variation. -/
theorem restricted_distance (p q : X → K) (hp : ProbabilityVector p)
    (hq : ProbabilityVector q) (f : X → Fin 3) (i j : Fin 3) (hne : i ≠ j)
    (x y u : K) (hx : x ≤ u) (hy : y ≤ u)
    (ep : marginal f p = triple i x) (eq : marginal f q = triple j y) :
    1 - u ≤ distance p q := by
  let A := Finset.univ.filter fun t => f t = i
  have h (w : X → K) : mass w A = marginal f w i := Finset.sum_filter _ _
  have hle := event_bound p q hp hq A
  rw [h, h, ep, eq, triple, triple, ite_eq_left rfl, ite_eq_right hne] at hle
  linarith

/-- `thm:sharp` Distinct rooted triples have sharp minimum variation. -/
theorem triple_distance (i j : Fin 3) (u : K) (hne : i ≠ j) (hu : 0 ≤ u ∧ u ≤ 1) :
    IsLeast {d | ∃ x y, 0 ≤ x ∧ x ≤ u ∧ 0 ≤ y ∧ y ≤ u ∧
      d = distance (triple i x) (triple j y)} (1 - u) := by
  have lo (x y : K) (h₁ : 0 ≤ x) (h₂ : x ≤ u) (h₃ : 0 ≤ y) (h₄ : y ≤ u) :
      1 - u ≤ distance (triple i x) (triple j y) := by
    exact restricted_distance _ _ (triple_law _ _ ⟨h₁,h₂.trans hu.2⟩)
      (triple_law _ _ ⟨h₃,h₄.trans hu.2⟩) id i j hne x y u h₂ h₄
      (by ext; simp [marginal]) (by ext; simp [marginal])
  refine ⟨⟨u,u,hu.1,le_rfl,hu.1,le_rfl,le_antisymm
    (lo _ _ hu.1 le_rfl hu.1 le_rfl) ?_⟩, ?_⟩
  · have h (a : Fin 3) : triple a u = blend (1-u) (fun _ => 1/3) (triple a 0) := by
      funext b
      unfold blend triple
      split <;> ring
    exact common_component _ _ (fun _ => 1/3) _ _ _
      (triple_law i _ hu) (triple_law j _ hu)
      (triple_law i 0 ⟨le_rfl,zero_le_one⟩) (triple_law j 0 ⟨le_rfl,zero_le_one⟩)
      hu.2 (h i) (h j)
  · rintro d ⟨x,y,h₀,h₁,h₂,h₃,rfl⟩
    exact lo x y h₀ h₁ h₂ h₃

/-- `thm:sharp` The common component construction attains the overlap boundary. -/
theorem sharp_threshold (p q c p' q' : X → K) (f : X → Fin 3)
    (i j : Fin 3) (hne : i ≠ j) (u e : K)
    (hp : ProbabilityVector p) (hq : ProbabilityVector q)
    (hp' : ProbabilityVector p') (hq' : ProbabilityVector q')
    (hu : 0 ≤ u ∧ u ≤ 1) (he : 0 ≤ e ∧ e ≤ 1)
    (ep : p = blend (1 - u) c p') (eq : q = blend (1 - u) c q')
    (hi : marginal f p = triple i u) (hj : marginal f q = triple j u) :
    (∃ r, ProbabilityVector r ∧ Compatible e p r ∧ Compatible e q r) ↔
      (1 - u) / (2 - u) ≤ e := by
  have hdist := le_antisymm (common_component _ _ _ _ _ _ hp hq hp' hq' hu.2 ep eq)
    (restricted_distance _ _ hp hq _ _ _ hne _ _ _ le_rfl le_rfl hi hj)
  rw [intersection _ _ _ hp hq he, hdist, div_le_iff₀ (by linarith [hu.2])]
  constructor <;> intro h <;> linarith

end RareDiscordance
