module

public import BiconvexInput.EndpointDefs

@[expose] public section
namespace BiconvexInput

theorem columns_iff {m n : ℕ} (l r t : Fin m → ℕ) (bound : ∀ i, r i < n) :
    RowConvex (fun j i => intervals n l r i j) t ↔ columnOrder l r t := by
  constructor
  · intro h k x y z a b hx hz
    exact h ⟨k, lt_of_le_of_lt hx.2 (bound x)⟩ x y z a b hx hz
  · intro h k x y z a b hx hz
    exact h k.val x y z a b hx hz

theorem shape_columns {m : ℕ} (l r t : Fin m → ℕ) (h : smooth l r t) :
    columnOrder l r t := by
  intro k x y z a b hx hz
  have := h x y z a b
  change l y ≤ k ∧ k ≤ r y
  omega

private lemma same_side {m : ℕ} {l r t : Fin m → ℕ} (h : columnOrder l r t)
    {x y z : Fin m} {k : ℕ} (hx : l x ≤ k ∧ k ≤ r x) (hz : l z ≤ k ∧ k ≤ r z)
    (hy : k < l y) : t x < t y ↔ t z < t y := by
  constructor
  · intro lt
    by_contra! ge
    exact (not_le.mpr hy) (h k x y z lt.le ge hx hz).1
  · intro lt
    by_contra! ge
    exact (not_le.mpr hy) (h k z y x lt.le ge hz hx).1

theorem prefix_side {m : ℕ} (l r t : Fin m → ℕ) (lr : ∀ i, l i ≤ r i)
    (br : bridges l r) (h : columnOrder l r t) (x y : Fin m) (k : ℕ)
    (lo : l x ≤ k) (hi : k < l y) (z : Fin m) (hz : l z ≤ k ∧ k ≤ r z) :
    t x < t y ↔ t z < t y := by
  induction k, lo using Nat.le_induction generalizing z with
  | base => exact same_side h ⟨le_rfl,lr x⟩ hz hi
  | succ k le ih =>
    obtain ⟨u,a,b⟩ := br x y k le (by have := lr y; omega)
    exact (ih (by omega) u ⟨a,b.le⟩).trans
      (same_side h ⟨by omega,by omega⟩ hz hi)

theorem prefix_convex {m : ℕ} (l r t : Fin m → ℕ) (lr : ∀ i, l i ≤ r i)
    (br : bridges l r) (h : columnOrder l r t) (inj : Function.Injective t)
    (x y z : Fin m) (a : t x ≤ t y) (b : t y ≤ t z) :
    l y ≤ max (l x) (l z) := by
  by_contra! ne
  have lt : t x < t y := lt_of_le_of_ne a (by
    intro eq
    have : x = y := inj eq
    subst x
    omega)
  have gt := not_lt.mpr b
  rcases le_total (l x) (l z) with e|e
  · exact gt ((prefix_side l r t lr br h x y (l z) e (by omega) z ⟨le_rfl,lr z⟩).mp lt)
  · exact gt ((prefix_side l r t lr br h z y (l x) e (by omega) x ⟨le_rfl,lr x⟩).mpr lt)

theorem columns_shape {m n : ℕ} (l r t : Fin m → ℕ) (valid : ∀ i, l i ≤ r i ∧ r i < n)
    (br : bridges l r) (h : columnOrder l r t) (inj : Function.Injective t) :
    smooth l r t := by
  have flip : bridges (fun i => n - r i) (fun i => n - l i) := by
    intro x z k a b
    dsimp only at a b
    obtain ⟨u,d,e⟩ := br z x (n-1-k) (by omega) (by omega)
    refine ⟨u,?_⟩
    dsimp only
    omega
  have col : columnOrder (fun i => n - r i) (fun i => n - l i) t := by
    intro k x y z a b hx hz
    dsimp only at hx hz ⊢
    have vx := valid x
    have vy := valid y
    have vz := valid z
    have := h (n-k) x y z a b (by omega) (by omega)
    omega
  intro x y z a b
  refine ⟨prefix_convex l r t (fun i => (valid i).1) br h inj x y z a b, ?_⟩
  have k := prefix_convex _ _ t (fun i => Nat.sub_le_sub_left (valid i).1 n)
    flip col inj x y z a b
  have vx := valid x
  have vy := valid y
  have vz := valid z
  omega

end BiconvexInput
