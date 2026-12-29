module

public import ThreeBlob.Obstruction

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob


/-- `thm:literal` The selected arcs determine the nonhybrid arms explicitly. -/
theorem triangle_rows (s : Node → Bool) :
    triangle.ArmEdges s 1 = (if s 3 then {5} else {2,5}) ∧
    triangle.ArmEdges s 2 = (if s 3 then {0,1,2} else {0,1}) := by
  let q := fun _ : Node => s 3
  have hh : triangle.selected s = triangle.selected q := by
    funext x y
    unfold Network.selected
    fin_cases y <;> rfl
  have he (e : Arc) (i : Port) :
      triangle.hits s e (triangle.tip i) ↔
        (triangle.pick (triangle.head e) (s 3) = e ∧
         triangle.visit q (triangle.head e) 6 (triangle.tip i) = true) := by
    have hp (x : Node) : triangle.pick x (s x) = triangle.pick x (s 3) := by
      fin_cases x <;> rfl
    rw [Network.hits,hp,triangle.visit_iff _ _ _ 6
      ((by decide : ∀ i, triangle.rank (triangle.tip i) ≤ 6) i)]
    unfold Network.Under
    rw [hh]
  unfold Network.ArmEdges Network.arm
  simp only [he]
  unfold q
  cases s 3 <;> decide +kernel

/-- `thm:literal` The tree edge changes its contribution between those arms. -/
theorem triangle_lengths (l : Arc → ℝ) (s : Node → Bool) :
    (triangle.Length l s 1, triangle.Length l s 2) =
      if s 3 then (l 5, l 0 + l 1 + l 2) else (l 5 + l 2, l 0 + l 1) := by
  rw [Network.Length,Network.Length,(triangle_rows s).1,(triangle_rows s).2]
  cases s 3 <;> simp <;> ring

/-- `thm:literal` The covariance formula holds on the stated graph with its edge lengths. -/
theorem triangle_signal (l : Arc → ℝ) (g : ℝ) :
    twoCov g (triangle.Length l (fun _ => false) 2) (triangle.Length l (fun _ => true) 2)
      (triangle.Length l (fun _ => false) 1) (triangle.Length l (fun _ => true) 1) =
      -(g * (1 - g) * (l 2)^2) := by
  have h₀ := triangle_lengths l (fun _ => false)
  have h₁ := triangle_lengths l (fun _ => true)
  simp only [Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at h₀ h₁
  rw [h₀.2,h₁.2,h₀.1,h₁.1]
  exact metric_covariance_formula _ _ _ _

/-- `thm:literal` The support fails the Cartesian test for every positive tree-edge length. -/
theorem triangle_pointwise (l : Arc → ℝ) (ht : 0 < l 2)
    {w : (Node → Bool) → ℝ} (hp : ∀ s, 0 < w s) :
    ¬Network.Rectangular (triangle.support l w) := by
  rw [triangle.support_range hp]
  intro h
  obtain ⟨_,⟨u,rfl⟩,hi,hj⟩ :=
    h 1 2 (by decide) _ ⟨(fun _ => false),rfl⟩ _ ⟨(fun _ => true),rfl⟩
  rw [Network.observable,Network.observable] at hi hj
  have h₀ := triangle_lengths l (fun _ => false)
  have h₁ := triangle_lengths l (fun _ => true)
  have hu := triangle_lengths l u
  cases he : u 3 <;> simp [he] at hu h₀ h₁ <;> linarith

end ThreeBlob
