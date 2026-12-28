module

public import InheritanceMoments.SiteDefs

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

/-- A fixed genealogy labelled at its tips by the Fourier modes of one locus.
Unary nodes subdivide branches. Their parameter is the integrated rate. -/
inductive ModeTree (J : Type*) where
  | tip (k : J → DNA)
  | arc (t : ℝ) (child : ModeTree J)
  | fork (left right : ModeTree J)

def cladeMode {J : Type*} : ModeTree J → J → DNA
  | .tip k => k
  | .arc _ a => cladeMode a
  | .fork a b => fun i => combine (cladeMode a i) (cladeMode b i)

def treeCost {J : Type*} [Fintype J] : ModeTree J → ℝ
  | .tip _ => 0
  | .arc t a => t * activeSites (cladeMode a) + treeCost a
  | .fork a b => treeCost a + treeCost b

def treeMoment {J : Type*} [Fintype J] [DecidableEq J] :
    ModeTree J → (J → DNA) → ℝ
  | .tip k => pattern k
  | .arc t a => fun x =>
      ∑ y, (∏ i, substitution t (x i) (y i)) * treeMoment a y
  | .fork a b => fun x => treeMoment a x * treeMoment b x

end

end InheritanceMoments
