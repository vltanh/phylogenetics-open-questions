module
public import Mathlib
@[expose] public section

/-! Decoding the bridge inequalities from a Gromov-product matrix. -/
namespace LevelTwo

variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev Matrix (X : Type*) := X → X → ℤ

def gp (d : Matrix X) (r x y : X) := d r x + d r y - d x y

def BridgeTest (d : Matrix X) (A : Finset X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∉ A, ∀ w ∉ A,
    d x z + d y w = d x w + d y z ∧ d x y + d z w + 2 ≤ d x z + d y w

def Filter (d : Matrix X) (r a : X) (A : Finset X) : Prop :=
  (∀ x ∈ A, ∀ z ∉ A, gp d r x z = gp d r a z) ∧
  ∃ m : ℤ, (∀ x ∈ A, ∀ y ∈ A, m ≤ gp d r x y) ∧
    ∀ z ∉ A, ∀ w ∉ A, gp d r a z + gp d r a w - gp d r z w + 2 ≤ m

omit [Fintype X] [DecidableEq X] in
private theorem least_pair (A : Finset X) (ha : A.Nonempty) (f : X → X → ℤ) :
    ∃ x ∈ A, ∃ y ∈ A, ∀ a ∈ A, ∀ b ∈ A, f x y ≤ f a b := by
  classical
  let S := (A ×ˢ A).image (fun p : X × X => f p.1 p.2)
  have hS : S.Nonempty := (ha.product ha).image _
  obtain ⟨⟨x,y⟩,hxy,eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  refine ⟨x,hx,y,hy,?_⟩
  intro a h₁ b h₂
  rw [eq]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨h₁,h₂⟩,rfl⟩)

omit [Fintype X] [DecidableEq X] in
theorem bridge_iff_filter (d : Matrix X) (symm : ∀ x y, d x y = d y x)
    (r a : X) (A : Finset X) (hr : r ∉ A) (ha : a ∈ A) :
    BridgeTest d A ↔ Filter d r a A := by
  constructor
  · intro H
    have c : ∀ x ∈ A, ∀ z ∉ A, gp d r x z = gp d r a z := by
      intro x hx z hz
      have e := (H x hx a ha z hz r hr).1
      unfold gp
      rw [symm x r, symm a r] at e
      omega
    obtain ⟨x,hx,y,hy,minimal⟩ := least_pair A ⟨a,ha⟩ (gp d r)
    refine ⟨c,gp d r x y,minimal,?_⟩
    intro z hz w hw
    have e := (H x hx y hy z hz w hw).2
    have ex := c x hx z hz
    have ey := c y hy w hw
    unfold gp at *
    omega
  · rintro ⟨col,m,lo,hi⟩ x hx y hy z hz w hw
    have xz := col x hx z hz
    have yz := col y hy z hz
    have xw := col x hx w hw
    have yw := col y hy w hw
    have l := lo x hx y hy
    have h := hi z hz w hw
    unfold gp at *
    constructor <;> omega

omit [Fintype X] [DecidableEq X] in
/-- At a suitable threshold the cluster is both a clique and an entire
connected component, including when the extremal pair repeats a taxon. -/
theorem cluster_witness (d : Matrix X) (symm : ∀ x y, d x y = d y x)
    (diag : d r r = 0) (a : X) (A : Finset X) (hr : r ∉ A) (ha : a ∈ A)
    (H : BridgeTest d A) :
    ∃ x ∈ A, ∃ y ∈ A,
      (∀ i ∈ A, ∀ j ∈ A, gp d r x y ≤ gp d r i j) ∧
      (∀ i ∈ A, ∀ z ∉ A, gp d r i z + 2 ≤ gp d r x y) := by
  obtain ⟨x,hx,y,hy,hmin⟩ := least_pair A ⟨a,ha⟩ (gp d r)
  obtain ⟨col,m,lo,hi⟩ := (bridge_iff_filter d symm r a A hr ha).mp H
  refine ⟨x,hx,y,hy,hmin,?_⟩
  intro i hiA z hz
  rw [col i hiA z hz]
  have aux := hi z hz r hr
  have l := lo x hx y hy
  have zer (w : X) : gp d r w r = 0 := by simp [gp, symm w r, diag]
  rw [zer,zer] at aux
  omega

def ConnectedAt (d : Matrix X) (r : X) (t : ℤ) (a b : X) : Prop :=
  Relation.ReflTransGen (fun x y => t ≤ gp d r x y) a b

omit [Fintype X] [DecidableEq X] in
theorem component_of_bridge (d : Matrix X) (symm : ∀ x y, d x y = d y x)
    (r a : X) (diag : d r r = 0) (A : Finset X) (hr : r ∉ A) (ha : a ∈ A)
    (H : BridgeTest d A) :
    ∃ x ∈ A, ∃ y ∈ A, ∀ b, b ∈ A ↔ ConnectedAt d r (gp d r x y) a b := by
  obtain ⟨x,hx,y,hy,inside,outside⟩ := cluster_witness d symm diag a A hr ha H
  refine ⟨x,hx,y,hy,?_⟩
  intro b
  constructor
  · intro hb
    exact Relation.ReflTransGen.single (inside a ha b hb)
  · intro path
    induction path with
    | refl => exact ha
    | @tail u v _ edge ih =>
      by_contra hv
      have h := outside u ih v hv
      change gp d r x y ≤ gp d r u v at edge
      omega

/-- An executable alternative: enumerate one threshold ball per ordered pair. -/
def ball (d : Matrix X) (r x y : X) : Finset X :=
  Finset.univ.filter (fun z => gp d r x y ≤ gp d r x z)

theorem ball_of_bridge (d : Matrix X) (symm : ∀ x y, d x y = d y x)
    (r a : X) (diag : d r r = 0) (A : Finset X) (hr : r ∉ A) (ha : a ∈ A)
    (H : BridgeTest d A) : ∃ x ∈ A, ∃ y ∈ A, A = ball d r x y := by
  obtain ⟨x,hx,y,hy,inside,outside⟩ := cluster_witness d symm diag a A hr ha H
  refine ⟨x,hx,y,hy,?_⟩
  ext b
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact inside x hx b
  · intro hb
    by_contra no
    have h := outside x hx b no
    omega

end LevelTwo
