module

public import BiconvexInput.Defs

@[expose] public section
namespace BiconvexInput

def intervals {m : ℕ} (n : ℕ) (l r : Fin m → ℕ) : BiGraph (Fin m) (Fin n) :=
  fun i j => l i ≤ j.val ∧ j.val ≤ r i

def bridges {m : ℕ} (l r : Fin m → ℕ) : Prop :=
  ∀ x z k, l x ≤ k → k < r z → ∃ u, l u ≤ k ∧ k < r u

def anchors {m : ℕ} (l r : Fin m → ℕ) (a b : Fin m) : Prop :=
  ∀ i, l a ≤ l i ∧ r i ≤ r b ∧ (l i = l a → r i ≤ r a) ∧ (r i = r b → l b ≤ l i)

def columnOrder {m : ℕ} (l r t : Fin m → ℕ) : Prop :=
  RowConvex (fun (k : ℕ) i => l i ≤ k ∧ k ≤ r i) t

def smooth {m : ℕ} (l r t : Fin m → ℕ) : Prop :=
  ∀ x y z, t x ≤ t y → t y ≤ t z → l y ≤ max (l x) (l z) ∧ min (r x) (r z) ≤ r y

def rises {m : ℕ} (l r : Fin m → ℕ) (x y : Fin m) : Prop :=
  l x < l y ∧ r x < r y

def outer {m : ℕ} (l r : Fin m → ℕ) (a b x : Fin m) : Prop :=
  x = a ∨ x = b ∨ r x < r a ∨ l b < l x ∨ ∃ w, l w < l x ∧ r x < r w

def noTriple {m : ℕ} (l r : Fin m → ℕ) (a b : Fin m) : Prop :=
  ∀ x y z, outer l r a b x → outer l r a b y → outer l r a b z →
    rises l r x y → rises l r y z → False

def earlier {m : ℕ} (l r : Fin m → ℕ) (a b x : Fin m) : Prop :=
  ∃ y, outer l r a b y ∧ rises l r y x

noncomputable def bucket {m : ℕ} (n : ℕ) (l r : Fin m → ℕ) (a b x : Fin m) : ℕ := by
  classical
  exact if outer l r a b x then
    if earlier l r a b x then 4*n + l x - r x else r x - l x
  else n + l x + r x

noncomputable def endpointRank {m : ℕ} (n : ℕ) (l r : Fin m → ℕ)
    (a b x : Fin m) : ℕ :=
  bucket n l r a b x * m + x.val

end BiconvexInput
