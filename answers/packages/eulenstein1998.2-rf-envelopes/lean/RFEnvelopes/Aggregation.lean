import RFEnvelopes.Padding
namespace RFEnvelopes.Tree
variable {α : Type*} [DecidableEq α]

theorem defect_cast (c : Component α) : (defect c : ℤ) = c.gene.size - 2 := by
  have hn := c.nontrivial
  simp only [defect]
  omega

theorem component_M_defect (c : Component α) :
    2 * intermediates c.species c.gene ≤ (defect c : ℤ) * (defect c + 3) := by
  have h := component_M_bound c
  rw [defect_cast]
  nlinarith

theorem component_C_defect (c : Component α) :
    2 * crossings c.species c.gene ≤ (defect c : ℤ) * (defect c + 3) := by
  have h := component_C_bound c
  rw [defect_cast]
  nlinarith

theorem component_L_defect (c : Component α) :
    2 * loss c.species c.gene ≤ (defect c : ℤ) * (defect c + 5) := by
  have h := component_L_bound c
  rw [defect_cast]
  nlinarith

/-- Strict convex aggregation; no factor depending on total taxon count appears. -/
theorem aggregate_bound (F : Component α → ℤ) (a : ℤ)
    (bound : ∀ c, 2 * F c ≤ (defect c : ℤ) * (defect c + a))
    (cs : List (Component α)) :
    2 * (cs.map F).sum ≤ ((cs.map defect).sum : ℤ) * ((cs.map defect).sum + a) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
      have hc := bound c
      have hp : (0 : ℤ) ≤ (defect c : ℤ) * ((cs.map defect).sum : ℤ) := by positivity
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      nlinarith

theorem aggregate_equality (F : Component α → ℤ) (a : ℤ)
    (P : Component α → Prop)
    (bound : ∀ c, 2 * F c ≤ (defect c : ℤ) * (defect c + a))
    (eqn : ∀ c, 2 * F c = (defect c : ℤ) * (defect c + a) ↔ P c)
    (cs : List (Component α)) (positive : ∀ c ∈ cs, 0 < defect c) :
    2 * (cs.map F).sum = ((cs.map defect).sum : ℤ) * ((cs.map defect).sum + a) ↔
    cs = [] ∨ ∃ c, cs = [c] ∧ P c := by
  cases cs with
  | nil => simp
  | cons c cs =>
      cases cs with
      | nil => simpa using eqn c
      | cons b bs =>
          have hc := bound c
          have ht := aggregate_bound F a bound (b :: bs)
          have pc : (0 : ℤ) < defect c := by
            exact_mod_cast positive c (by simp)
          have pb : (0 : ℤ) < defect b := by
            exact_mod_cast positive b (by simp)
          have pbs : (0 : ℤ) ≤ (bs.map defect).sum := by positivity
          have hp : (0 : ℤ) < (defect c : ℤ) * ((defect b : ℤ) + (bs.map defect).sum) :=
            mul_pos pc (by omega)
          simp only [List.map_cons, List.sum_cons, Nat.cast_add] at ht ⊢
          constructor
          · intro he
            exfalso
            nlinarith
          · rintro (he | ⟨v, he, _⟩) <;> cases he

theorem rf_upper_bounds (g s : Tree α) (d : RFDecomposition g s) :
    2 * intermediates s g ≤ (halfRF g s : ℤ) * (halfRF g s + 3) ∧
    2 * crossings s g ≤ (halfRF g s : ℤ) * (halfRF g s + 3) ∧
    2 * loss s g ≤ (halfRF g s : ℤ) * (halfRF g s + 5) := by
  have hm := aggregate_bound (fun c : Component α => intermediates c.species c.gene)
    3 component_M_defect d.components
  have hc := aggregate_bound (fun c : Component α => crossings c.species c.gene)
    3 component_C_defect d.components
  have hl := aggregate_bound (fun c : Component α => loss c.species c.gene)
    5 component_L_defect d.components
  have hk : (d.components.map defect).sum = halfRF g s := d.rf_sum
  rw [d.intermediate_sum, hk] at hm
  rw [d.crossing_sum, hk] at hc
  rw [d.loss_sum, hk] at hl
  exact ⟨hm, hc, hl⟩

theorem rf_upper_equality (g s : Tree α) (d : RFDecomposition g s)
    (hk : 0 < halfRF g s) :
    (2 * intermediates s g = (halfRF g s : ℤ) * (halfRF g s + 3) ↔ SingleMaximal g s d) ∧
    (2 * crossings s g = (halfRF g s : ℤ) * (halfRF g s + 3) ↔ SingleMaximal g s d) ∧
    (2 * loss s g = (halfRF g s : ℤ) * (halfRF g s + 5) ↔ SingleMaximal g s d) := by
  have positive : ∀ c ∈ d.components, 0 < defect c := by
    intro c hc
    have hh := d.positive c hc
    simp only [defect]
    omega
  have nonempty : d.components ≠ [] := by
    intro he
    have hh := d.rf_sum
    rw [he] at hh
    simp only [List.map_nil, List.sum_nil] at hh
    omega
  have km : (d.components.map defect).sum = halfRF g s := d.rf_sum
  have eqM (c : Component α) :
      2 * intermediates c.species c.gene = (defect c : ℤ) * (defect c + 3) ↔
      MaximalComponent c := by
    rw [defect_cast]
    have hp : ((c.gene.size : ℤ)-2) * ((c.gene.size : ℤ)-2+3) =
        (c.gene.size : ℤ)^2-c.gene.size-2 := by ring
    rw [hp]
    exact component_M_eq_iff c
  have eqC (c : Component α) :
      2 * crossings c.species c.gene = (defect c : ℤ) * (defect c + 3) ↔
      MaximalComponent c := by
    rw [defect_cast]
    have hp : ((c.gene.size : ℤ)-2) * ((c.gene.size : ℤ)-2+3) =
        (c.gene.size : ℤ)^2-c.gene.size-2 := by ring
    rw [hp]
    exact component_C_eq_iff c
  have eqL (c : Component α) :
      2 * loss c.species c.gene = (defect c : ℤ) * (defect c + 5) ↔
      MaximalComponent c := by
    rw [defect_cast]
    have hp : ((c.gene.size : ℤ)-2) * ((c.gene.size : ℤ)-2+5) =
        (c.gene.size : ℤ)^2+c.gene.size-6 := by ring
    rw [hp]
    exact component_L_eq_iff c
  have hm := aggregate_equality (fun c : Component α => intermediates c.species c.gene)
    3 MaximalComponent component_M_defect eqM d.components positive
  have hc := aggregate_equality (fun c : Component α => crossings c.species c.gene)
    3 MaximalComponent component_C_defect eqC d.components positive
  have hl := aggregate_equality (fun c : Component α => loss c.species c.gene)
    5 MaximalComponent component_L_defect eqL d.components positive
  rw [d.intermediate_sum, km] at hm
  rw [d.crossing_sum, km] at hc
  rw [d.loss_sum, km] at hl
  simp only [nonempty, false_or] at hm hc hl
  exact ⟨hm, hc, hl⟩
end RFEnvelopes.Tree
