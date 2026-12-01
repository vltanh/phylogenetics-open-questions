module
public import SharpThreshold

@[expose] public noncomputable section
namespace TripletShelling

open TripletStability Finset
variable {P : Type*} [DecidableEq P]

/-- Address of the branching point of three marked leaves, using the two
child directions and the outside of each fork. -/
def locate (t : Branch P) (marks : Finset P) : List Bool :=
  match t with
  | .leaf _ => []
  | .fork _ l r =>
    if 2≤(marks ∩ leaves l).card then false :: locate l (marks ∩ leaves l)
    else if 2≤(marks ∩ leaves r).card then true :: locate r (marks ∩ leaves r)
    else []

theorem locate_inter (t : Branch P) (s : Finset P) : locate t (s ∩ leaves t) = locate t s := by
  cases t with
  | leaf => rfl
  | fork w l r =>
    have eqL : leaves (.fork w l r) ∩ leaves l = leaves l := inter_eq_right.mpr (subset_union_left)
    have eqR : leaves (.fork w l r) ∩ leaves r = leaves r := inter_eq_right.mpr (subset_union_right)
    simp only [locate,inter_assoc,eqL,eqR]

private def repeated {A : Type*} (u v w : A) := u=v ∨ u=w ∨ v=w

private theorem quartet_repeat (t : Branch P) (pr : Proper t) (a b x y : P) (ab : a≠b)
    (ax : a≠x) (ay : a≠y) (bx : b≠x) (by' : b≠y) (xy : x≠y) :
    repeated (locate t {a,b,x}) (locate t {a,b,y}) (locate t {a,x,y}) := by
  induction t with
  | leaf => exact Or.inl rfl
  | fork w l r hl hr =>
    have sr (c : P) : (c∈leaves l ∧ c∉leaves r) ∨ (c∉leaves l ∧ c∈leaves r) ∨
        (c∉leaves l ∧ c∉leaves r) := by
      have dis : c∈leaves l → c∉leaves r := fun h => Finset.disjoint_left.mp pr.2.2 h
      by_cases a : c∈leaves l <;> by_cases b : c∈leaves r <;> grind
    have info (t : Branch P) (h : repeated (locate t {a,b,x}) (locate t {a,b,y}) (locate t {a,x,y})) :
        repeated (locate t ({a,b,x} ∩ leaves t)) (locate t ({a,b,y} ∩ leaves t))
          (locate t ({a,x,y} ∩ leaves t)) := by simp only [locate_inter]; exact h
    have left := info l (hl pr.1)
    have right := info r (hr pr.2.1)
    simp only [locate,repeated]
    rcases sr a with ⟨al,ar⟩|⟨al,ar⟩|⟨al,ar⟩ <;>
      rcases sr b with ⟨bl,br⟩|⟨bl,br⟩|⟨bl,br⟩ <;>
      rcases sr x with ⟨xl,xr⟩|⟨xl,xr⟩|⟨xl,xr⟩ <;>
      rcases sr y with ⟨yl,yr⟩|⟨yl,yr⟩|⟨yl,yr⟩ <;>
      simp [al,ar,bl,br,xl,xr,yl,yr,ab,ax,ay,bx,by',xy,repeated] at left right ⊢ <;>
      grind

theorem tree_quartets (t : Branch P) (pr : Proper t) : QuartetMedians (locate t) := by
  intro a b x y ab ax ay bx by' xy
  have order (u v z : P) : ({u,v,z}:Finset P)={u,z,v} := by ext; simp only [mem_insert,mem_singleton]; grind
  simpa only [order a x b,order a y b,order a y x,repeated] using quartet_repeat t pr a b x y ab ax ay bx by' xy

theorem tree_stalled_lower [Fintype P] (t : Branch P) (pr : Proper t) {E : P→P→Prop}
    (sym : ∀ x y,E x y→E y x) (irr : ∀ x,¬E x x)
    (sparse : Set.InjOn (locate t) (↑(blocksOf E))) (stuck : ¬HasStep E (splits (locate t)))
    (lo : 4≤Fintype.card P) (size : (blocksOf E).card+2=Fintype.card P) :
    14≤Fintype.card P :=
  stalled_lower sym irr (tree_quartets t pr) sparse stuck lo size

end TripletShelling
