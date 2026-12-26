module
public import GridSampling.Composition
public import GridSampling.Tails
public import GridSampling.Mesh
public noncomputable section
namespace GridSampling

theorem integral_strip (a b L : ℕ) (ha : 3 ≤ a) (hab : a < b) (hb : b ≤ L) :
    (∃ x y : ℕ, 0<x ∧ x<L ∧ 0<y ∧ y<L ∧ a<x+y ∧ x+y<b) ↔ a+1<b := by
  constructor
  · rintro ⟨x,y,hx,hx',hy,hy',h1,h2⟩
    omega
  · intro h
    exact ⟨1,a,by omega,by omega,by omega,by omega,by omega,by omega⟩
end GridSampling
