module

public import LinkedNetwork.Boxes

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

abbrev Axis (b v : ℕ) := Unit ⊕ (Fin b ⊕ ((Fin v × Vertex v) ⊕ Fin v))
abbrev Fraction := Set.Icc (0:ℝ) 1
abbrev Point (b v : ℕ) := Axis b v → Fraction
abbrev Index (b v r : ℕ) := Axis b v → Fin (r+1)

structure Rectangle (n b v : ℕ) where
  l : Settings n b v
  u : Settings n b v
  refresh : l.dna.refresh ≤ u.dna.refresh
  gap : ∀ j, l.dna.gap j ≤ u.dna.gap j
  time : ∀ i p, l.time i p ≤ u.time i p
  gamma : ∀ i, l.gamma i ≤ u.gamma i

variable {n b v r : ℕ}

def blend (a c : ℝ) (z : Fraction) := a + (z:ℝ)*(c-a)

def Rectangle.atPoint (R : Rectangle n b v) (z : Point b v) : Settings n b v where
  dna := {
    pos := R.l.dna.pos
    gap := fun j => blend (R.l.dna.gap j) (R.u.dna.gap j) (z (.inr (.inl j)))
    refresh := blend R.l.dna.refresh R.u.dna.refresh (z (.inl ()))
    valid := fun j => add_nonneg (R.l.dna.valid j)
      (mul_nonneg (z _).property.1 (sub_nonneg.mpr (R.gap j)))
    positive := add_pos_of_pos_of_nonneg R.l.dna.positive
      (mul_nonneg (z _).property.1 (sub_nonneg.mpr R.refresh)) }
  time i p := blend (R.l.time i p) (R.u.time i p) (z (.inr (.inr (.inl (i,p)))))
  gamma i := blend (R.l.gamma i) (R.u.gamma i) (z (.inr (.inr (.inr i))))
  nonneg i p := add_nonneg (R.l.nonneg i p)
    (mul_nonneg (z _).property.1 (sub_nonneg.mpr (R.time i p)))
  valid i := by
    refine ⟨add_nonneg (R.l.valid i).1 (mul_nonneg (z _).property.1 (sub_nonneg.mpr (R.gamma i))),?_⟩
    unfold blend
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr (R.gamma i))
      (z (.inr (.inr (.inr i)))).property.2, (R.u.valid i).2]

def mesh (r : ℕ) := 1 / (r+1:ℝ)

def node (j : Fin (r+1)) : Fraction :=
  ⟨(j.val:ℝ)/(r+1:ℝ), by
    refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast j.isLt.le⟩

def nextNode (j : Fin (r+1)) : Fraction :=
  ⟨(j.val+1:ℝ)/(r+1:ℝ), by
    refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast j.isLt⟩

def Rectangle.left (R : Rectangle n b v) (j : Index b v r) := R.atPoint (node ∘ j)

def Rectangle.right (R : Rectangle n b v) (j : Index b v r) := R.atPoint (nextNode ∘ j)

def excess (R : Rectangle n b v) := clock R.u.dna / clock R.l.dna

def weight (R : Rectangle n b v) (m : ℕ) : Action n v → ℝ
  | .shift _ _ => 0
  | .route _ _ _ _ => 1
  | .travel i p => 2 * mean R.u i p + m * excess R

def cost (N : Network n v) (R : Rectangle n b v) (m k : ℕ) :=
  ((schedule N).map (weight R m)).sum + k * excess R

def base (N : Network n v) (R : Rectangle n b v) (m k : ℕ) :=
  budget m (plan N R.u) + n * (1-R.l.dna.refresh / clock R.u.dna)^k

def tolerance (N : Network n v) (R : Rectangle n b v) (m k r : ℕ) :=
  base N R m k + mesh r * cost N R m k

structure Domain (n : ℕ) where
  b : ℕ
  v : ℕ
  network : Network n v
  bounds : Rectangle n b v

def Domain.candidate (D : Domain n) (z : Point D.b D.v) : Candidate n :=
  ⟨D.b,D.v,D.network,D.bounds.atPoint z⟩

def Domain.grid (r : ℕ) (D : Domain n) : Finset (Candidate n) :=
  univ.image fun j : Index D.b D.v r => D.candidate (node ∘ j)

def Domain.bound (m k r : ℕ) (D : Domain n) := tolerance D.network D.bounds m k r

end
end LinkedNetwork
