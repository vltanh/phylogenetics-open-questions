module
public import QuartetMaximum.TreeBound

@[expose] public section
namespace QuartetMaximum

/-- A witness is either a witness entirely within one daughter, with its
direction retained, or a choice of two distinct leaf positions in each daughter. -/
def Occurrence : Tree → Type
  | .leaf => Empty
  | .fork l r =>
    ((Finset.univ : Finset (Fin (leaves l))).powersetCard 2) ×
      ((Finset.univ : Finset (Fin (leaves r))).powersetCard 2) ⊕
      (Occurrence l ⊕ Occurrence r)

noncomputable instance occurrenceFintype (t : Tree) : Fintype (Occurrence t) := by
  induction t with
  | leaf => exact inferInstanceAs (Fintype Empty)
  | fork l r il ir =>
    letI := il
    letI := ir
    exact inferInstanceAs (Fintype
      (((Finset.univ : Finset (Fin (leaves l))).powersetCard 2) ×
        ((Finset.univ : Finset (Fin (leaves r))).powersetCard 2) ⊕
        (Occurrence l ⊕ Occurrence r)))

theorem occurrence_card (t : Tree) : Fintype.card (Occurrence t)=quartets t := by
  induction t with
  | leaf => exact Fintype.card_empty
  | fork l r il ir =>
    change Fintype.card
      (((Finset.univ : Finset (Fin (leaves l))).powersetCard 2) ×
        ((Finset.univ : Finset (Fin (leaves r))).powersetCard 2) ⊕
        (Occurrence l ⊕ Occurrence r)) = _
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Finset.card_powersetCard,
      Finset.card_univ,Fintype.card_fin,il,ir,quartets]
    omega

end QuartetMaximum
