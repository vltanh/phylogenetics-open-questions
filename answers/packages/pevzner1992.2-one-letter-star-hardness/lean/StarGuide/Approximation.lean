module

public import StarGuide.Boundary
public import StarGuide.Panels

@[expose] public section
namespace StarGuide

noncomputable section

open Finset

open scoped Classical

variable {σ : Type} {δ : Option σ → Option σ → ℤ} {t r : ℕ}

theorem within_bound (hδ : metricCost δ) (p : Guide t r) (A : Panel (Node t r) σ) :
    withinSum p (panelCost δ A) ≤ 2 * ((r : ℤ) - 1) * spokeSum p (panelCost δ A) := by
  unfold spokeSum
  rw [← endpoint_incidence (fun v : Vertex t r => panelCost δ A (p none) (p (some v)))]
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right hij,ite_eq_right hij]
    exact (panel_properties hδ A _ _ _).2

theorem guide_sandwich (hδ : metricCost δ) (p : Guide t r) (A : Panel (Node t r) σ) :
    2 * communicationWeight t r * spokeSum p (panelCost δ A) ≤ guideScore p (panelCost δ A) ∧
    guideScore p (panelCost δ A) ≤ 2 * leafCount t r * spokeSum p (panelCost δ A) := by
  have h₁ := within_nonneg p (fun x y => (panel_properties hδ A x y x).1)
  have h₂ := within_bound hδ p A
  unfold guideScore communicationWeight
  constructor <;> linarith

theorem spoke_total (p : Guide t r) (d : Node t r → Node t r → ℤ)
    (hd : d (p none) (p none) = 0) :
    spokeSum p d = ∑ u, d (p none) u := by
  rw [← Equiv.sum_comp p (d (p none)),Fintype.sum_option,hd,zero_add]
  rfl

theorem guide_ratio (hδ : metricCost δ) (ht : 2 ≤ t) (hr : 3 ≤ r)
    (p q : Guide t r) (A B : Panel (Node t r) σ)
    (hs : spokeSum p (panelCost δ A) ≤ spokeSum q (panelCost δ B)) :
    communicationWeight t r * guideScore p (panelCost δ A) ≤
      leafCount t r * guideScore q (panelCost δ B) := by
  have h₁ := (guide_sandwich hδ p A).2
  have h₂ := (guide_sandwich hδ q B).1
  have hN := (parameter_bounds ht hr).1
  have hwt := positive_weight ht hr
  calc
    _ ≤ communicationWeight t r * (2 * leafCount t r * spokeSum q (panelCost δ B)) :=
      mul_le_mul_of_nonneg_left
        (h₁.trans (mul_le_mul_of_nonneg_left hs (by positivity))) hwt.le
    _ = leafCount t r * (2 * communicationWeight t r * spokeSum q (panelCost δ B)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hN.le

theorem median_bound (hδ : metricCost δ) (ht : 2 ≤ t) (hr : 3 ≤ r)
    (words : Node t r → List σ) (d : Node t r → Node t r → ℤ) (hd : ∀ x, d x x = 0)
    (attain : ∀ x y, ∃ A : Panel (Node t r) σ, raw A x = words x ∧ raw A y = words y ∧
      panelCost δ A x y = d x y)
    (lower : ∀ B : Panel (Node t r) σ, raw B = words → ∀ x y, d x y ≤ panelCost δ B x y)
    (p : Guide t r) (hp : ∀ c, ∑ x, d (p none) x ≤ ∑ x, d c x) :
    ∃ A : Panel (Node t r) σ, raw A = words ∧ (∀ x, panelCost δ A (p none) x = d (p none) x) ∧
      ∀ (q : Guide t r) (B : Panel (Node t r) σ), raw B = words →
        communicationWeight t r * guideScore p (panelCost δ A) ≤
          leafCount t r * guideScore q (panelCost δ B) := by
  choose F hF using attain (p none)
  obtain ⟨C,hC⟩ := glue_family (hδ.1 none) (p none) id F
    (fun i => (hF i).1.trans (hF _).1.symm)
  have hc (x : Node t r) : panelCost δ C (p none) x = d (p none) x :=
    ((hC x).2 _ _ (Or.inl rfl) (Or.inr rfl)).trans (hF x).2.2
  refine ⟨C,funext (fun x => ((hC x).1 _ (Or.inr rfl)).trans (hF x).2.1),hc,?_⟩
  intro q B hB
  apply guide_ratio hδ ht hr
  calc
    spokeSum p (panelCost δ C) = spokeSum p d := by simp only [spokeSum,hc]
    _ ≤ spokeSum q d := by
      rw [spoke_total p d (hd _),spoke_total q d (hd _)]
      exact hp _
    _ ≤ _ := sum_le_sum fun v _ => lower B hB _ _

theorem weight_outside (b : Fin t) :
    communicationWeight t r =
      ((univ.filter fun v : Vertex t r => v.1 ≠ b).card : ℤ) + 1 := by
  have hs : (univ.filter fun v : Vertex t r => v.1 = b).card = r := by
    rw [card_filter,Fintype.sum_prod_type]
    simp [apply_ite card]
  have h := card_filter_add_card_filter_not (s := univ) (fun v : Vertex t r => v.1 = b)
  rw [hs,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  have hh : (r : ℤ) + (↑(univ.filter fun v : Vertex t r => v.1 ≠ b).card : ℤ) =
      leafCount t r := by
    unfold leafCount
    exact_mod_cast h
  unfold communicationWeight
  omega

end

end StarGuide
