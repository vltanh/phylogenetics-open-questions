import Collinear.Saturation

/-! Reference-tip symmetry strengthens the saturation lower bound to every
classifier whose inputs are the two complete databases and the raw query.
No raw reference alignment is available to that classifier. -/

-- BEGIN DATABASE_RISK DEFINITIONS
namespace Collinear.JC
noncomputable section
local attribute [instance] Classical.propDecidable

def swapColumn (c : RefColumn) : RefColumn := (c.2.1,c.1,c.2.2)
def swapAlignment (k N : ℕ) (A : Fin N → Fin k → RefColumn) :
    Fin N → Fin k → RefColumn := fun b t => swapColumn (A b t)
def swapObservation (k N : ℕ) :
    ((Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) ≃
    ((Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) where
  toFun z := (swapAlignment k N z.1,z.2)
  invFun z := (swapAlignment k N z.1,z.2)
  left_inv z := by
    rcases z with ⟨A,q⟩
    congr 1
    funext b t
    rcases A b t with ⟨a,b,c⟩
    rfl
  right_inv z := by
    rcases z with ⟨A,q⟩
    congr 1
    funext b t
    rcases A b t with ⟨a,b,c⟩
    rfl

def databaseView (k N : ℕ) (A : Fin N → Fin k → RefColumn)
    (branch : Bool) (w : Fin k → DNA) : ℚ≥0 :=
  fullDatabase branch (N*k) k (flatColumn k N A) w

def databaseQueryDecision (k N : ℕ)
    (rule : (Bool → (Fin k → DNA) → ℚ≥0) → (Fin N → Fin k → DNA) → Bool)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) : Bool :=
  rule (databaseView k N z.1) z.2

end
end Collinear.JC
-- END DATABASE_RISK DEFINITIONS

namespace Collinear.JC
noncomputable section
local attribute [instance] Classical.propDecidable

theorem column_swap_identities (c : RefColumn) :
    swapColumn (swapColumn c) = c ∧ refProb (swapColumn c) = refProb c ∧
    ∀ leaf branch a, colPosterior leaf branch (swapColumn c) a =
      colPosterior leaf (!branch) c a := by
  rcases c with ⟨a,b,c⟩
  refine ⟨rfl,?_,?_⟩
  · exact reference_mass_swap b a c
  · intro leaf branch x
    cases branch <;> rfl

theorem alignment_swap_identities (k N : ℕ) (A : Fin N → Fin k → RefColumn) :
    swapAlignment k N (swapAlignment k N A) = A ∧
    iid (iid refProb k) N (swapAlignment k N A) = iid (iid refProb k) N A := by
  constructor
  · funext b t
    exact (column_swap_identities (A b t)).1
  · unfold iid swapAlignment
    have hr (c : RefColumn) : refProb (swapColumn c) = refProb c :=
      (column_swap_identities c).2.1
    simp_rw [hr]

theorem flat_column_swap (k N : ℕ) (A : Fin N → Fin k → RefColumn) (j : ℕ) :
    flatColumn k N (swapAlignment k N A) j = swapColumn (flatColumn k N A j) := by
  unfold flatColumn
  split_ifs <;> rfl

theorem database_swap (k N : ℕ) (A : Fin N → Fin k → RefColumn)
    (branch : Bool) (w : Fin k → DNA) :
    databaseView k N (swapAlignment k N A) branch w = databaseView k N A (!branch) w := by
  unfold databaseView fullDatabase
  have hc (leaf branch : Bool) (c : RefColumn) (a : DNA) :
      colPosterior leaf branch (swapColumn c) a = colPosterior leaf (!branch) c a :=
    (column_swap_identities c).2.2 leaf branch a
  simp_rw [flat_column_swap,hc]

theorem saturation_swap (k N : ℕ) (A : Fin N → Fin k → RefColumn) :
    saturated k N (swapAlignment k N A) ↔ saturated k N A := by
  have hforward : ∀ A, saturated k N A → saturated k N (swapAlignment k N A) := by
    intro B hB branch w
    change databaseView k N (swapAlignment k N B) branch w = _
    rw [database_swap]
    exact hB (!branch) w
  constructor
  · intro h
    have hh := hforward (swapAlignment k N A) h
    rw [(alignment_swap_identities k N A).1] at hh
    exact hh
  · exact hforward A

theorem joint_read_swap (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) (branch : Bool) :
    jointRead branch k N (swapObservation k N z) = jointRead (!branch) k N z := by
  change iid (iid refProb k) N (swapAlignment k N z.1) *
    conditionalRead branch k N (swapAlignment k N z.1) z.2 = _
  rw [(alignment_swap_identities k N z.1).2]
  unfold jointRead conditionalRead swapAlignment
  have hc (leaf branch : Bool) (c : RefColumn) (a : DNA) :
      colPosterior leaf branch (swapColumn c) a = colPosterior leaf (!branch) c a :=
    (column_swap_identities c).2.2 leaf branch a
  simp_rw [hc]

/-- A finite symmetry argument. The classifier may depend arbitrarily on the
query; it need only be invariant under the law-exchanging symmetry on E. -/
theorem invariant_event_risk {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω)
    (p q : Ω → ℚ≥0) (E : Ω → Prop) (decision : Ω → Bool)
    (hp : ∀ x, p (e x) = q x) (hq : ∀ x, q (e x) = p x)
    (hE : ∀ x, E (e x) ↔ E x)
    (hd : ∀ x, E x → decision (e x) = decision x) :
    eventMass p E / 2 ≤ decisionRisk p q decision := by
  classical
  let loss (x : Ω) : ℚ≥0 := if E x then (if decision x then q x else p x) else 0
  have hsum : (∑ x : Ω, loss (e x)) = ∑ x : Ω, loss x := e.sum_comp loss
  have hpq : eventMass q E = eventMass p E := by
    unfold eventMass
    simpa only [hE,hp] using e.sum_comp (fun x => if E x then p x else 0)
  have hpoint (x : Ω) : loss x + loss (e x) = if E x then p x + q x else 0 := by
    by_cases hx : E x
    · have hex : E (e x) := (hE x).2 hx
      cases hdecision : decision x <;>
        simp [loss,hx,hex,hd x hx,hp x,hq x,hdecision,add_comm]
    · have hex : ¬ E (e x) := fun h => hx ((hE x).1 h)
      simp [loss,hx,hex]
  have hadd : (∑ x : Ω, loss x) + (∑ x : Ω, loss x) = eventMass p E + eventMass q E := by
    calc
      _ = (∑ x : Ω, loss x) + (∑ x : Ω, loss (e x)) := by rw [hsum]
      _ = ∑ x : Ω, (loss x + loss (e x)) := by rw [Finset.sum_add_distrib]
      _ = ∑ x : Ω, if E x then p x + q x else 0 := Finset.sum_congr rfl (fun x _ => hpoint x)
      _ = _ := by
        unfold eventMass
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : E x <;> simp [hx]
  rw [hpq] at hadd
  have heq : (∑ x : Ω, loss x) = eventMass p E := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℚ≥0) ≠ 0)
    simpa only [two_mul] using hadd
  unfold decisionRisk
  rw [← heq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : E x <;> simp [loss,hx]

theorem swap_invariant_saturation_risk (k N : ℕ) (hk : 0 < k)
    (decision : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA) → Bool)
    (hd : ∀ z, saturated k N z.1 → decision (swapObservation k N z) = decision z) :
    1 ≤ 2 * decisionRisk (jointRead false k N) (jointRead true k N) decision + failureBound k N := by
  have hl := invariant_event_risk (swapObservation k N)
    (jointRead false k N) (jointRead true k N) (fun z => saturated k N z.1) decision
    (fun z => joint_read_swap k N z false) (fun z => joint_read_swap k N z true)
    (fun z => saturation_swap k N z.1) hd
  have hm : eventMass (jointRead false k N) (fun z => saturated k N z.1) =
      eventMass (iid (iid refProb k) N) (saturated k N) := by
    unfold eventMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hA : saturated k N A <;> simp [hA,joint_reference_marginal]
  rw [hm] at hl
  have hdouble : eventMass (iid (iid refProb k) N) (saturated k N) ≤
      2 * decisionRisk (jointRead false k N) (jointRead true k N) decision := by
    simpa [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℚ≥0) < 2)).mp hl
  have hs := event_complement (iid (iid refProb k) N) (saturated k N)
  rw [reference_sample_total] at hs
  calc
    1 = eventMass (iid (iid refProb k) N) (saturated k N) +
        eventMass (iid (iid refProb k) N) (fun A => ¬ saturated k N A) := hs.symm
    _ ≤ eventMass (iid (iid refProb k) N) (saturated k N) + failureBound k N :=
      add_le_add_left (saturation_probability k N hk) _
    _ ≤ _ := add_le_add_right hdouble _

/-- The rule receives both full branch databases and the raw query, but no raw
reference alignment. Arbitrary query-dependent decisions are permitted. -/
theorem database_query_risk (k N : ℕ) (hk : 0 < k)
    (rule : (Bool → (Fin k → DNA) → ℚ≥0) → (Fin N → Fin k → DNA) → Bool) :
    1 ≤ 2 * decisionRisk (jointRead false k N) (jointRead true k N)
      (databaseQueryDecision k N rule) + failureBound k N := by
  apply swap_invariant_saturation_risk k N hk
  intro z hz
  have hv : databaseView k N (swapAlignment k N z.1) = databaseView k N z.1 := by
    funext branch w
    rw [database_swap]
    change fullDatabase (!branch) (N*k) k (flatColumn k N z.1) w =
      fullDatabase branch (N*k) k (flatColumn k N z.1) w
    rw [hz (!branch) w,hz branch w]
  change rule (databaseView k N (swapAlignment k N z.1)) z.2 =
    rule (databaseView k N z.1) z.2
  rw [hv]

end
end Collinear.JC
