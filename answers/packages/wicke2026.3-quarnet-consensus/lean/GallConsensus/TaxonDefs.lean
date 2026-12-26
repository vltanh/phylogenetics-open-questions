module

public import GallConsensus.Defs

@[expose] public section

namespace GallConsensus
open Finset

/-- The selected taxon quartet is represented literally by its subsets in
the disjoint H, O, and ordinary taxon blocks.  Together the three sets have
four elements. This representation preserves the identities of all taxa. -/
structure TaxonQuartet (m K : ℕ) where
  hybrid : Finset (Fin K)
  anchor : Finset (Fin K)
  ordinary : Finset (Fin m)
  four : hybrid.card + anchor.card + ordinary.card = 4

def pairLossSet {m : ℕ} (g : Gall m) (r : Ranking m) (V : Finset (Fin m)) : ℕ :=
  ∑ p ∈ pairs m, if ({p.1, p.2} : Finset (Fin m)) = V then
    loss (anchorCode g.anchor (g.variable p.1) (g.variable p.2)) (pairCode r p.1 p.2)
  else 0

/-- The choices H and O specify actual taxa from their pendant groups. -/
def quartetLoss {m K : ℕ} (g : Gall m) (r : Ranking m)
    (H O : Finset (Fin K)) (V : Finset (Fin m)) : ℕ :=
  (if H.card = 1 then if O.card = 1 then if V.card = 2 then pairLossSet g r V else 0 else 0 else 0) +
  (if H.card = 1 then if O.card = 0 then if V.card = 3 then
    loss (middleSet g.variable V) (middleSet (fun x => (r.rank x).val) V) else 0 else 0 else 0) +
  (if H.card = 0 then if O.card = 1 then if V.card = 3 then
    loss (splitSet (fun x => (g.rank x).val) (insert (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) (variableSet V)))
      (splitSet (inputRank r) (insert (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) (variableSet V))) else 0 else 0 else 0) +
  (if H.card = 0 then if O.card = 0 then if V.card = 4 then
    loss (splitSet g.variable V) (splitSet (fun x => (r.rank x).val) V) else 0 else 0 else 0)

def rawDistance {m : ℕ} (K : ℕ) (g : Gall m) (r : Ranking m) : ℕ :=
  ∑ H ∈ (univ : Finset (Fin K)).powerset,
    ∑ O ∈ (univ : Finset (Fin K)).powerset,
      ∑ V ∈ (univ : Finset (Fin m)).powerset, quartetLoss g r H O V

def rawScore {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) : ℕ :=
  (profile.map (rawDistance K g)).sum

end GallConsensus
