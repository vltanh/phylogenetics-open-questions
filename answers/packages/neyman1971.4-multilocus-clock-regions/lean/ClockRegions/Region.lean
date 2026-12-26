module
public import ClockRegions.Patches
public import ClockRegions.Testing
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {I : Type} [Fintype I]
variable {X : Type} [Fintype X]

theorem monotone_mass (p : X → ℝ) (hp : law p) (E F : X → Prop)
    (sub : ∀ x, E x → F x) : eventMass p E ≤ eventMass p F := by
  exact sum_le_sum_of_subset_of_nonneg (fun {x} hx =>
    mem_filter.mpr ⟨mem_univ x, sub x (mem_filter.mp hx).2⟩) fun x _ _ => hp.1 x

theorem finite_union (p : X → ℝ) (hp : law p) (E : I → X → Prop) (r : ℝ)
    (bound : ∀ i, eventMass p (E i) ≤ r) :
    eventMass p (fun x => ∃ i, E i x) ≤ Fintype.card I * r := by
  have lo : eventMass p (fun x => ∃ i, E i x) ≤ ∑ i, eventMass p (E i) := by
    simp only [eventMass, sum_filter]
    rw [sum_comm (s := (univ : Finset I))]
    apply sum_le_sum
    intro x _
    have nn : ∀ i ∈ (univ : Finset I), 0 ≤ if E i x then p x else 0 :=
      fun i _ => ite_nonneg (hp.1 x) le_rfl
    split
    · next h =>
      obtain ⟨i,hi⟩ := h
      exact (ite_eq_left hi).symm.le.trans (single_le_sum nn (mem_univ i))
    · exact sum_nonneg nn
  apply lo.trans
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => bound i))

omit [Fintype I] in
theorem necessary_regions (A : I → Family X) (far : I → I → Prop) (r : ℝ)
    (h : admits A far r) : apart A far (2 * Real.sqrt r) := by
  obtain ⟨keep,good,size⟩ := h
  intro i j hij
  apply necessary _ _ _ (fun x => keep j x)
  exact ⟨fun p hp => (monotone_mass p ((A i).valid _ hp) _ _
      (fun x hj hi => good i j hij x hi hj)).trans (size i p hp),size j⟩

theorem build_regions [LinearOrder I] (A : I → Family X) (far : I → I → Prop)
    (sym : ∀ i j, far i j → far j i) (irrefl : ∀ i, ¬ far i i)
    (r : ℝ) (nn : 0 ≤ r) (h : apart A far r) : admits A far (Fintype.card I * r) := by
  have get (i j : I) : ∃ E, far i j → errors (A i) (A j) r E := by
    by_cases h' : far i j
    · obtain ⟨E,good⟩ := separate _ _ _ (h i j h')
      exact ⟨E,fun _ => good⟩
    exact ⟨fun _ => False,fun hf => (h' hf).elim⟩
  choose E spec using get
  let loss := fun i j x => far i j ∧ (if i < j then E i j x else ¬ E j i x)
  refine ⟨fun i x => ¬ ∃ j, loss i j x,?_,?_⟩
  · intro i j hij x ki kj
    rcases lt_trichotomy i j with lt | eq | gt
    · have no : ¬ E i j x := fun he => ki ⟨j,hij,by simpa [lt] using he⟩
      exact kj ⟨i,sym i j hij,by simpa [lt.asymm] using no⟩
    · exact irrefl j (eq ▸ hij)
    · have no : ¬ E j i x := fun he => kj ⟨i,sym i j hij,by simpa [gt] using he⟩
      exact ki ⟨j,hij,by simpa [gt.asymm] using no⟩
  intro i p hp
  simp only [not_not]
  apply finite_union p ((A i).valid _ hp) (loss i) r
  intro j
  by_cases hij : far i j
  · by_cases lt : i < j
    · simpa only [loss,hij, true_and,ite_eq_left lt] using (spec i j hij).1 p hp
    · simpa only [loss,hij,true_and,ite_eq_right lt] using (spec j i (sym i j hij)).2 p hp
  · simpa [eventMass,loss,hij] using nn


theorem criterion [LinearOrder I] (D : ℕ → Type) [∀ n, Fintype (D n)]
    (A : ∀ n, I → Family (D n)) (far : I → I → Prop)
    (sym : ∀ i j, far i j → far j i) (irrefl : ∀ i, ¬ far i i) :
    existsRegions D A far ↔ identifiable D A far := by
  constructor
  · intro reg ε hε
    filter_upwards [reg ((ε/2)^2) (by positivity)] with n hn
    have h := necessary_regions _ _ _ hn
    rw [Real.sqrt_sq (by positivity : 0 ≤ ε/2), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    exact h
  · intro sep ε hε
    let r := ε / ((Fintype.card I:ℝ)+1)
    have pos : 0 < r := by unfold r; positivity
    have lim : (Fintype.card I:ℝ) * r ≤ ε := by
      have eq : ((Fintype.card I:ℝ)+1)*r = ε := mul_div_cancel₀ _ (by positivity)
      linarith
    filter_upwards [sep r pos] with n hn
    obtain ⟨keep,good,small⟩ := build_regions (A n) far sym irrefl r pos.le hn
    exact ⟨keep, good, fun i p hp => (small i p hp).trans lim⟩

omit [Fintype I] [Fintype X] in
theorem diameter {Θ : Type} [PseudoMetricSpace Θ] (S : I → Set Θ) (far : I → I → Prop)
    (keep : I → X → Prop) (good : compatible far keep) (δ : ℝ)
    (small : ∀ i j, ¬ far i j → ∀ a ∈ S i, ∀ b ∈ S j, dist a b ≤ δ)
    (x : X) (a b : Θ) (ha : ∃ i, keep i x ∧ a ∈ S i) (hb : ∃ j, keep j x ∧ b ∈ S j) :
    dist a b ≤ δ := by
  obtain ⟨i,ki,ai⟩ := ha
  obtain ⟨j,kj,bj⟩ := hb
  exact small i j (fun h => good i j h x ki kj) a ai b bj

end ClockRegions
