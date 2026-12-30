module

public import TriangleCoordinates.Defs

@[expose] public section
namespace TriangleCoordinates

noncomputable section

theorem delta_observe (p : Parameters) :
    delta (observe p) = p.l₂*p.l₃*p.g*(1-p.g)*(1-p.x)^2 := by
  simp only [delta, observe]
  ring

theorem radius_eq (p : Parameters) : radius p = p.l₃*p.g*(1-p.x) := by
  simp only [radius, observe]
  ring

theorem U_observe (p : Parameters) : U (observe p) (radius p) = p.l₂*radius p := by
  simp only [U, delta, observe, radius]
  ring

theorem V_observe (p : Parameters) : V (observe p) (radius p) = p.l₃ := by
  simp only [V, radius]
  ring

theorem W_observe (p : Parameters) :
    W (observe p) (radius p) = p.l₂*p.l₃*(1-p.x)*radius p := by
  rw [W, U_observe, V_observe]
  simp only [observe]
  ring

theorem P_observe (p : Parameters) :
    P (observe p) (radius p) = radius p*delta (observe p)*p.l₁ := by
  simp only [P, U, V, delta, observe, radius]
  ring

theorem H₁_observe (p : Parameters) :
    H₁ (observe p) (radius p) = p.l₁*p.l₂*p.h₁*(radius p)^3 := by
  simp only [H₁, U, V, delta, observe, radius]
  ring

theorem H₂_observe (p : Parameters) :
    H₂ (observe p) (radius p) = p.l₁*p.l₃*p.h₂*(delta (observe p))^2 := by
  simp only [H₂, U, V, delta, observe, radius]
  ring

theorem W_split (o : Coordinates) (r : ℝ) :
    W o r = U o r*r+delta o*V o r := by
  simp only [W, U, V, delta]
  ring

theorem c_identity (o : Coordinates) (r : ℝ) :
    (U o r)^2+delta o*o.f = o.c*W o r := by
  simp only [U, V, W, delta]
  ring

theorem d_identity (o : Coordinates) (r : ℝ) :
    delta o*(V o r)^2+o.f*r^2 = o.d*W o r := by
  simp only [U, V, W, delta]
  ring

theorem a_identity (o : Coordinates) (r : ℝ) :
    (U o r)^2*H₁ o r + 2*P o r*(U o r)^2*V o r + o.f*r*H₂ o r =
      o.a*r*(W o r)^2 := by
  simp only [U, V, W, P, H₁, H₂, delta]
  ring

theorem b_identity (o : Coordinates) (r : ℝ) :
    U o r*H₁ o r + V o r*H₂ o r + P o r*(3*U o r*V o r-o.f*r) =
      o.b*(W o r)^2 := by
  simp only [U, V, W, P, H₁, H₂, delta]
  ring

theorem e_identity (o : Coordinates) (r : ℝ) :
    o.f*r*H₁ o r + 2*P o r*U o r*(V o r)^2 + (V o r)^2*H₂ o r =
      o.e*(W o r)^2 := by
  simp only [U, V, W, P, H₁, H₂, delta]
  ring

end

end TriangleCoordinates
