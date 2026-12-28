module
public import LimbDecoder
public import ThetaPorts

@[expose] public section
namespace Macaron
namespace Theta
open NetworkDistances

abbrev Pos := Fin 3 × ℕ

def size (a b c d : ℕ) : Fin 3 → ℕ := ![a+1+b,c,d]
def Valid (L : Fin 3 → ℕ) (x : Pos) := x.2 < L x.1

/-- Successive ports on a strand, or ports incident to the same pole. -/
def Near (L : Fin 3 → ℕ) (x y : Pos) :=
  (x.1 = y.1 ∧ (x.2+1 = y.2 ∨ y.2+1 = x.2)) ∨
  (x.2 = 0 ∧ y.2 = 0) ∨ (x.2+1 = L x.1 ∧ y.2+1 = L y.1)

/-- Mark the incoming port on strand zero, with a ports before it and b after.
The two other strands contain c and d ports. Every simple theta with at least
three ports has this representation at each possible incoming port. -/
theorem two_near (a b c d : ℕ) (simple : 0<c ∨ 0<d) (many : 2≤a+b+c+d) :
    ∃ x y : Pos, Valid (size a b c d) x ∧ Valid (size a b c d) y ∧
      x ≠ (0,a) ∧ y ≠ (0,a) ∧ x ≠ y ∧ Near (size a b c d) (0,a) x ∧ Near (size a b c d) (0,a) y := by
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      by_cases hc : c=0
      · subst c
        refine ⟨(2,0),(2,d-1),?_⟩
        simp [Valid,Near,size]; omega
      · by_cases hd : d=0
        · subst d
          refine ⟨(1,0),(1,c-1),?_⟩
          simp [Valid,Near,size]; omega
        · refine ⟨(1,0),(2,0),?_⟩
          simp [Valid,Near,size]; omega
    · rcases simple with hc|hd
      · refine ⟨(0,1),(1,0),?_⟩; simp [Valid,Near,size]; omega
      · refine ⟨(0,1),(2,0),?_⟩; simp [Valid,Near,size]; omega
  · by_cases hb : b=0
    · subst b; rcases simple with hc|hd
      · refine ⟨(0,a-1),(1,c-1),?_⟩; simp [Valid,Near,size]; omega
      · refine ⟨(0,a-1),(2,d-1),?_⟩; simp [Valid,Near,size]; omega
    · refine ⟨(0,a-1),(0,a+1),?_⟩; simp [Valid,Near,size]; omega

theorem edge_path {V : Type*} {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    1 ∈ spectrum G x y :=
  ⟨[y],Route.step h (.nil y) (by simpa using h.ne),rfl⟩

theorem wedge_path {V : Type*} {G : SimpleGraph V} {x p y : V} (xy : x ≠ y)
    (first : G.Adj x p) (last : G.Adj p y) : 2 ∈ spectrum G x y :=
  ⟨[p,y],Route.step first (Route.step last (.nil y) (by simpa using last.ne))
    (by simp [first.ne,xy]),rfl⟩

/-- The three kinds of local neighborhood relations in a theta give literal
simple paths of length at most two in every graph realizing the strands. -/
theorem near_route {V : Type*} {G : SimpleGraph V} (L : Fin 3 → ℕ) (port : Pos → V)
    (left right : V)
    (step : ∀ s k, k+1 < L s → G.Adj (port (s,k)) (port (s,k+1)))
    (atL : ∀ s, 0 < L s → G.Adj left (port (s,0)))
    (atR : ∀ s k, k+1 = L s → G.Adj right (port (s,k)))
    {x y : Pos} (hx : Valid L x) (hy : Valid L y) (ne : port x ≠ port y) (h : Near L x y) :
    ∃ k≤2, k ∈ spectrum G (port x) (port y) := by
  obtain ⟨s,i⟩ := x
  obtain ⟨t,j⟩ := y
  change i < L s at hx
  change j < L t at hy
  rcases h with ⟨rfl,h|h⟩|⟨h,l⟩|⟨h,l⟩
  · change i+1=j at h; subst j; exact ⟨1,by decide,edge_path (step s i hy)⟩
  · change j+1=i at h; subst i; exact ⟨1,by decide,edge_path (G.adj_symm (step s j hx))⟩
  · change i=0 at h; change j=0 at l; subst i; subst j
    exact ⟨2,le_rfl,wedge_path ne (G.adj_symm (atL s hx)) (atL t hy)⟩
  · exact ⟨2,le_rfl,wedge_path ne (G.adj_symm (atR s i h)) (atR t j l)⟩

end Theta
end Macaron
