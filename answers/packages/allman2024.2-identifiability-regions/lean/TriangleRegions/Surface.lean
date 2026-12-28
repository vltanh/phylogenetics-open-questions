module

public import TriangleRegions.SurfaceDefs
public import TriangleRegions.Envelope

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Barrier

theorem annihilation (n : ℕ) (c d : Coeff) (r : ℝ)
    (i : n = 1 → c.2.2.1 = 0 ∧ d.2.2.1 = 0)
    (j : n ≤ 2 → c.2.2.2 = 0 ∧ d.2.2.2 = 0)
    (u : 0 < r) (x : value c r = 0) (y : value d r = 0) : det n c d = 0 := by
  let a := c.1*d.2.1-c.2.1*d.1
  let b := c.1*d.2.2.1-c.2.2.1*d.1
  let e := c.1*d.2.2.2-c.2.2.2*d.1
  let f := e+c.2.1*d.2.2.1-c.2.2.1*d.2.1
  let g := c.2.1*d.2.2.2-c.2.2.2*d.2.1
  let h := c.2.2.1*d.2.2.2-c.2.2.2*d.2.2.1
  unfold value at x y
  have α : a+b*r+e*r^2 = 0 := by
    apply mul_left_cancel₀ u.ne'
    unfold a b e
    linear_combination c.1*y-d.1*x
  have γ : e+g*r+h*r^2 = 0 := by
    unfold e g h
    linear_combination d.2.2.2*x-c.2.2.2*y
  have β : b+f*r+g*r^2 = 0 := by
    unfold g h e at γ
    unfold b f g e
    linear_combination d.2.2.1*x-c.2.2.1*y+r*γ
  by_cases s : n = 1
  · obtain ⟨i,k⟩ := i s
    obtain ⟨l,m⟩ := j (by omega)
    simpa [det,s,a,b,e,i,k,l,m] using α
  by_cases t : n = 2
  · obtain ⟨l,m⟩ := j t.le
    have e₀ : e = 0 := by simp [e,l,m]
    have g₀ : g = 0 := by simp [g,l,m]
    rw [e₀] at α
    rw [g₀] at β
    simp only [det,ite_eq_right s,ite_eq_left t]
    change a*f-b^2 = 0
    linear_combination f*α-b*β
  simp only [det,ite_eq_right s,ite_eq_right t]
  change a*(f*h-g^2)-b*(b*h-e*g)+e*(b*g-e*f) = 0
  linear_combination (f*h-g^2)*α-(b*h-e*g)*β+(b*g-e*f)*γ

theorem evaluate (d : Values) (r : ℝ) (i : Face) :
    value (coefficients d.ratios d.x d.y d.z i) r = d.face i r := by
  rcases i with (_|_|_|_)|_|_|_ <;>
    simp only [value,coefficients,Values.face,Ratio.edge,Ratio.N₁,Ratio.N₂,Ratio.E₁,Ratio.E₂,
      Values.J,Values.Y,Values.Z,Ratio.D,Ratio.F,Ratio.A] <;> ring

theorem rank_low (v : Ratio) (X Y Z : ℝ) (i : Face) (h : rank i ≤ 1) :
    (coefficients v X Y Z i).2.2.1 = 0 := by
  rcases i with (_|_|_|_)|_|_|_ <;> simp [rank,coefficients] at *

theorem rank_high (v : Ratio) (X Y Z : ℝ) (i : Face) (h : rank i ≤ 2) :
    (coefficients v X Y Z i).2.2.2 = 0 := by
  rcases i with (_|_|_|_)|_|_|_ <;> simp [rank,coefficients] at *

theorem eliminate {d : Values} {r : ℝ} (h : 0 < r) (s : collision d.face r) :
    surface d := by
  obtain ⟨i,j,k,a,b⟩ := s
  refine ⟨i,j,k,annihilation _ _ _ r ?_ ?_ h ((evaluate d r i).trans a)
    ((evaluate d r j).trans b)⟩
  · intro l
    obtain ⟨w,e⟩ := max_le_iff.mp l.le
    exact ⟨rank_low _ _ _ _ _ w,rank_low _ _ _ _ _ e⟩
  intro l
  obtain ⟨w,e⟩ := max_le_iff.mp l
  exact ⟨rank_high _ _ _ _ _ w,rank_high _ _ _ _ _ e⟩

theorem image {d : Values} (h : d.pos) (v : d ∈ frontier {e : Values | e.attainable .allowed}) :
    d.ratios = (0,0,0) ∨ surface d ∨ discriminant d = 0 := by
  rcases Values.envelope h v with e|⟨_,s,t|f⟩
  · exact .inl e
  · exact .inr (.inl (eliminate s.2.1.1.2.1 t))
  exact .inr (.inr (sub_eq_zero.mpr (Values.fold_certificate s f).1))

theorem boundary_locus {p : Params}
    (s : boundary (fun q : Params => q.valid .allowed) identifiable p) :
    surface p.observe.swapY ∨ surface p.observe.swapZ := by
  rcases parameter_collision s with ⟨_,h,t⟩|⟨_,h,t⟩
  · exact .inl (eliminate h.2.1.1.2.1 t)
  exact .inr (eliminate h.2.1.1.2.1 t)

end Barrier

end TriangleRegions
