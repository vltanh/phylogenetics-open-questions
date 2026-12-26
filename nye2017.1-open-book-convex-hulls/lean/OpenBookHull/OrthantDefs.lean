import Mathlib

/-! Finite affine boundary networks for two-dimensional orthant spaces.
The metric reduction is the cited skeleton theorem. The finite stabilization
argument below uses an explicit local two-edge seed condition, never a hull
closure or optimizer oracle. This remains an uncompiled source draft. -/

noncomputable section
namespace OpenBookHull

/-- A finite network of positive affine updates and positive original seeds.
Types of vertices, labelled edges, and seeds are kept separate; parallel edges
are permitted. Finiteness assumptions are imposed by individual theorems. -/
structure AffineNetwork (V E I : Type*) where
  src : E → V
  dst : E → V
  slope : E → ℝ
  offset : E → ℝ
  seedVertex : I → V
  seedValue : I → ℝ
  slope_pos : ∀ e, 0 < slope e
  offset_pos : ∀ e, 0 < offset e
  seed_pos : ∀ i, 0 < seedValue i

def affineEval {V E I : Type*} (G : AffineNetwork V E I) (e : E) (x : ℝ) : ℝ :=
  G.slope e * x + G.offset e

/-- Exact number of edge updates; a seed has length zero. -/
inductive AffineWalk {V E I : Type*} (G : AffineNetwork V E I) : ℕ → V → ℝ → Prop
  | seed (i : I) : AffineWalk G 0 (G.seedVertex i) (G.seedValue i)
  | step (e : E) {n : ℕ} {x : ℝ}
      (h : AffineWalk G n (G.src e) x) :
      AffineWalk G (n + 1) (G.dst e) (affineEval G e x)

def affineValues {V E I : Type*} (G : AffineNetwork V E I) (v : V) : Set ℝ :=
  {x | ∃ n, AffineWalk G n v x}

def affineInf {V E I : Type*} (G : AffineNetwork V E I) (v : V) : ℝ :=
  sInf (affineValues G v)

def affineCandidates {V E I : Type*} (G : AffineNetwork V E I) (v : V) : Set ℝ :=
  {x | ∃ i, G.seedVertex i = v ∧ x = G.seedValue i} ∪
  {x | ∃ e, G.dst e = v ∧ x = affineEval G e (affineInf G (G.src e))}

def affineSeedTight {V E I : Type*} (G : AffineNetwork V E I) (v : V) : Prop :=
  ∃ i, G.seedVertex i = v ∧ G.seedValue i = affineInf G v

/-- Local geometric input: a nonincreasing two-step reciprocal update is
already dominated by an original-pair crossing seed at its target. -/
def TwoStepSeedAbsorption {V E I : Type*} (G : AffineNetwork V E I) : Prop :=
  ∀ e f, G.dst e = G.src f → ∀ x, 0 < x →
    affineEval G f (affineEval G e x) ≤ x →
    ∃ i, G.seedVertex i = G.dst f ∧
      G.seedValue i ≤ affineEval G f (affineEval G e x)

/-- On at most two active rays, every two-edge return has an original-pair
fixed seed, and its value is between the entry value and that seed. -/
def TwoStepReturnSeeds {V E I : Type*} (G : AffineNetwork V E I) : Prop :=
  ∀ e f, G.dst e = G.src f → ∃ i,
    G.seedVertex i = G.dst f ∧ G.dst f = G.src e ∧
    ∀ x, min x (G.seedValue i) ≤ affineEval G f (affineEval G e x) ∧
      affineEval G f (affineEval G e x) ≤ max x (G.seedValue i)

def affineRank {V : Type*} [Fintype V] (x : V → ℝ) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => x w < x v)).card

def affineBoundedValues {V E I : Type*} (G : AffineNetwork V E I)
    (rounds : ℕ) (v : V) : Set ℝ :=
  {x | ∃ n, n ≤ rounds ∧ AffineWalk G n v x}

end OpenBookHull
end
