module
public import EndToEnd
public import Mathlib.Data.Finset.Sort

@[expose] public noncomputable section

namespace BinaryRealization
open Finset
variable {A : Type*} [Fintype A] {D : A→A→Prop}

/-- Sort by height and use an enumeration only to break height ties. In particular
every output of the network construction satisfies the rankability promise. -/
theorem rankable (G : Diagram D) : Nonempty (VertexRanking G) := by
  classical
  let label := Fintype.equivFin A
  let n := Fintype.card A
  let key (x : A) := G.height x*n + (label x).val
  have strict {x y : A} (h : G.height x<G.height y) : key x<key y := by
    calc
      key x < (G.height x+1)*n := by
        dsimp only [key]; rw [Nat.add_mul,one_mul]
        exact Nat.add_lt_add_left (label x).isLt _
      _ ≤ G.height y*n := Nat.mul_le_mul_right n h
      _ ≤ key y := Nat.le_add_right _ _
  have inj : Function.Injective key := by
    intro x y eq
    obtain l|e|r := lt_trichotomy (G.height x) (G.height y)
    · exact False.elim ((strict l).ne eq)
    · apply label.injective
      apply Fin.ext
      dsimp only [key] at eq
      rw [e] at eq
      exact Nat.add_left_cancel eq
    · exact False.elim ((strict r).ne eq.symm)
  let S := univ.image key
  let f (a : A) : S := ⟨key a,mem_image_of_mem _ (mem_univ _)⟩
  have onto : Function.Surjective f := by
    rintro ⟨u,hu⟩
    obtain ⟨x,_,hx⟩ := mem_image.mp hu
    exact ⟨x,Subtype.ext hx⟩
  let e := Equiv.ofBijective f ⟨fun x y h=>inj (congrArg Subtype.val h),onto⟩
  have size : S.card=n := by simp [S,card_image_of_injective _ inj,n]
  let rank := (S.orderIsoOfFin size).symm
  refine ⟨rankingOfOrder G ⟨e.trans rank.toEquiv,?_⟩⟩
  intro x y h
  exact rank.strictMono (show e x<e y from strict (G.rises h))

end BinaryRealization

namespace NetworkRankings
attribute [local instance] Classical.propDecidable
variable {A : Type*} [Fintype A] [DecidableEq A] {D : A→A→Prop}

/-- Literal leaves and a cubic upper bound on literal vertices at every oracle call. -/
theorem query_size (G : Source D) (label : A≃Fin (Fintype.card A)) {p : ℕ}
    (hp : p∈moduli (Fintype.card A)) :
    let data := mem_moduli.mp hp
    let q := queryDiagram G label p data.2.2.pos (by have := data.1; omega)
    Fintype.card (BinaryRealization.Tips q)=Fintype.card A*p+1 ∧
    Fintype.card (BinaryRealization.V q)≤1+4*(Fintype.card A)*primeCap (Fintype.card A) := by
  dsimp only
  generalize_proofs h
  constructor
  · rw [BinaryRealization.leaf_count,Fintype.card_prod,Fintype.card_fin]
  · apply (BinaryRealization.size_bound _).trans
    rw [Fintype.card_prod,Fintype.card_fin,←Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (mem_moduli.mp hp).2.1) _

end NetworkRankings
