module

public import RootBlobImage.ResponseDefs
public import RootBlobImage.Channels

@[expose] public section
namespace RootBlobImage

private theorem four_states (f : State → ℝ) :
    ∑ x, f x = f .A + (f .C + (f .G + f .T)) := by
  have h : (Finset.univ : Finset State) = {.A,.C,.G,.T} := by decide
  simp [h]

theorem transition_product (a b : Channel) (x y : State) :
    ∑ z, transition a x z * transition b z y = transition (mul a b) x y := by
  rw [four_states]
  cases x <;> cases y <;> simp only [transition, xor, p0, p1, p2, p3, mul] <;> ring

theorem serial_product {E : Type*} (c : E → Channel) (r : Channel) (path : List E)
    (x y : State) : passage c r path x y = transition (serial c r path) x y := by
  induction path generalizing x with
  | nil => rfl
  | cons i p ih =>
    simp only [passage,serial,ih]
    exact transition_product _ _ _ _

private theorem mean_entries {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : ∑ i, w i = 1) (s : I → Channel) :
    p0 (bary w s) = ∑ i, w i * p0 (s i) ∧
    p1 (bary w s) = ∑ i, w i * p1 (s i) ∧
    p2 (bary w s) = ∑ i, w i * p2 (s i) ∧
    p3 (bary w s) = ∑ i, w i * p3 (s i) := by
  simp only [p0, p1, p2, p3, bary, ← mul_div_assoc, mul_add, mul_sub, mul_one,
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, hw, and_self]

private theorem mean_transition {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : ∑ i, w i = 1) (s : I → Channel) (x y : State) :
    transition (bary w s) x y = ∑ i, w i * transition (s i) x y := by
  obtain ⟨h0,h1,h2,h3⟩ := mean_entries w hw s
  unfold transition
  cases xor x y
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem collapse {I E : Type*} [Fintype I] (R : RouteData I E) (c : Assignment E)
    (g : State → State → ℝ) :
    observable R c g = attach (combined R c) g := by
  unfold observable attach combined
  simp only [serial_product, transition_product, mean_transition R.weight R.total,
    routeValue, Finset.sum_div, Finset.sum_mul, Finset.mul_sum, ← mul_div_assoc, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

private theorem mean_unit {I : Type*} [Fintype I] (w t : I → ℝ)
    (h : ∀ i, 0 < w i) (hw : ∑ i, w i = 1) (ht : ∀ i, 0 < t i)
    (hs : ∀ i, t i < 1) (ne : (Finset.univ : Finset I).Nonempty) :
    0 < ∑ i, w i * t i ∧ ∑ i, w i * t i < 1 := by
  refine ⟨Finset.sum_pos (fun i _ => mul_pos (h i) (ht i)) ne, ?_⟩
  calc
    ∑ i, w i * t i < ∑ i, w i :=
      Finset.sum_lt_sum_of_nonempty ne (fun i _ => mul_lt_of_lt_one_right (h i) (hs i))
    _ = 1 := hw

theorem mean_strict {I : Type*} [Fintype I] (w : I → ℝ)
    (h : ∀ i, 0 < w i) (hw : ∑ i, w i = 1) (s : I → Channel)
    (hs : ∀ i, Strict (s i)) : Strict (bary w s) := by
  have ne : (Finset.univ : Finset I).Nonempty := by
    by_contra! he
    rw [he, Finset.sum_empty] at hw
    exact zero_ne_one hw
  obtain ⟨_,e1,e2,e3⟩ := mean_entries w hw s
  have h₁ : 0 < p1 (bary w s) := e1.symm ▸
    Finset.sum_pos (fun i _ => mul_pos (h i) (hs i).p1_pos) ne
  have h₂ : 0 < p2 (bary w s) := e2.symm ▸
    Finset.sum_pos (fun i _ => mul_pos (h i) (hs i).p2_pos) ne
  have h₃ : 0 < p3 (bary w s) := e3.symm ▸
    Finset.sum_pos (fun i _ => mul_pos (h i) (hs i).p3_pos) ne
  have hx := mean_unit w (fun i => (s i).x) h hw
    (fun i => (hs i).adm.x_pos) (fun i => (hs i).adm.x_lt) ne
  have hy := mean_unit w (fun i => (s i).y) h hw
    (fun i => (hs i).adm.y_pos) (fun i => (hs i).adm.y_lt) ne
  have hz := mean_unit w (fun i => (s i).z) h hw
    (fun i => (hs i).adm.z_pos) (fun i => (hs i).adm.z_lt) ne
  exact ⟨⟨hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,h₁.le,h₂.le,h₃.le⟩,h₁,h₂,h₃⟩

end RootBlobImage
