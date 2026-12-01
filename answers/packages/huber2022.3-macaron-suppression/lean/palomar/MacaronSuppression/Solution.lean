module
public import SuppressionRecovery

/-! The statements of the distance-only normalization, the suppression bijection,
and the transfer of the reduced uniqueness theorem in the incidence-chart model. -/
@[expose] public section
namespace MacaronChallenge
open LevelTwo Macaron Macaron.Recovery
variable {X K : Type*} [Fintype X] [DecidableEq X] {family : K → Finset (Finset X)}

/-- Recover the labelled edge shores, the entire nonnegative vector of macaron
counts, and the core matrix using the expanded taxon matrix. The endpoint stars
are selected by a fixed choice rule depending only on the family of shores. -/
theorem normalize_from_distances (root : X) (base : K → LevelTwo.Matrix X)
    (sites : Finset (Finset X) → Finset X → Sample X)
    (p : Decoration family) (atlas : Atlas root (family p.core) (distances base p))
    (geometry : ∀ e ∈ family p.core, (sites (family p.core) e).Fits (distances base p) (p.runs e)) :
    let D := distances base p
    shores root D = family p.core ∧ recoveredRuns root sites D = p.runs ∧
      ∀ x y, D x y - toll (shores root D) (recoveredRuns root sites D) x y = base p.core x y := by
  exact Macaron.Recovery.normalize root base sites p atlas geometry

/-- Projection to the core is a bijection of distance fibres. Its inverse keeps
all counts, even though the competitors start with potentially different shores. -/
theorem suppression_bijection (root : X) (base : K → LevelTwo.Matrix X)
    (sites : Finset (Finset X) → Finset X → Sample X)
    (coreAtlas : ∀ k, Atlas root (family k) (base k))
    (atlas : ∀ p : Decoration family, Atlas root (family p.core) (distances base p))
    (geometry : ∀ p : Decoration family, ∀ e ∈ family p.core,
      (sites (family p.core) e).Fits (distances base p) (p.runs e))
    (p : Decoration family) :
    ∃ f : {q : Decoration family // distances base q = distances base p} ≃ {j : K // base j = base p.core},
      (∀ q, (f q).val = q.val.core) ∧ (∀ j, (f.symm j).val.runs = p.runs) := by
  exact Macaron.Recovery.lift_fibre root base sites coreAtlas atlas geometry p

/-- Given the reduced uniqueness characterization, the same obstruction
characterizes uniqueness after arbitrary nonnegative decorations. For binary
level-two graphs, the reduced criterion is Corollary 3 and Theorem 4 of Huber
et al.; the identification of graphs with these charts is supplied in the paper. -/
theorem reduced_obstruction_transfer (root : X) (base : K → LevelTwo.Matrix X)
    (sites : Finset (Finset X) → Finset X → Sample X)
    (coreAtlas : ∀ k, Atlas root (family k) (base k))
    (atlas : ∀ p : Decoration family, Atlas root (family p.core) (distances base p))
    (geometry : ∀ p : Decoration family, ∀ e ∈ family p.core,
      (sites (family p.core) e).Fits (distances base p) (p.runs e))
    (alt : K → Prop) (p : Decoration family)
    (reduced : (∀ j, base j = base p.core → j = p.core) ↔ ¬ alt p.core) :
    (∀ q : Decoration family, distances base q = distances base p → q = p) ↔ ¬ alt p.core := by
  exact Macaron.Recovery.uniqueness_transfer root base sites coreAtlas atlas geometry alt p reduced

end MacaronChallenge
