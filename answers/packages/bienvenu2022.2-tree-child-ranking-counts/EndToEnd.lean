module
public import WordTransport
public import RankingBijection
public import OrderingWords

@[expose] public noncomputable section
namespace NetworkRankings
open Finset
attribute [local instance] Classical.propDecidable
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The source can have unrestricted outdegree and at most two incoming arcs. -/
structure Source (D : A→A→Prop) where
  root : A
  height : A→ℕ
  rises : ∀ a b,D a b→height a<height b
  root_free : ∀a,¬D a root
  parent : ∀a,a≠root→∃b,D b a
  parents : ∀a,(univ.filter (fun b=>D b a)).card≤2

def queryDiagram {R : A→A→Prop} (G : Source R) (label : A≃Fin (Fintype.card A))
    (p : ℕ) (pos : 0<p) (large : Fintype.card A≤p) : BinaryRealization.Diagram (codedArc p R label) where
  root := (G.root,⟨0,pos⟩)
  height u := p*G.height u.1+u.2.val
  rises := fun h=>coded_height R label G.height G.rises _ _ h
  root_free a := by
    rw [coded_arc_iff]
    simp [G.root_free]
  has_parent := by
    rintro ⟨v,k⟩ ne
    by_cases h : k.val=0
    · have apart : v≠G.root := by
        intro same
        exact ne (Prod.ext same (Fin.ext h))
      obtain ⟨u,hu⟩ := G.parent v apart
      let j : Fin p := ⟨(label v).val,by have := (label v).isLt; omega⟩
      exact ⟨⟨(u,j),(coded_arc_iff _ _ _ _).mpr (Or.inr ⟨hu,rfl,h⟩)⟩⟩
    · let prev : Fin p := ⟨k.val-1,by have := k.isLt; omega⟩
      exact ⟨⟨(v,prev),(coded_arc_iff _ _ _ _).mpr (Or.inl ⟨rfl,by change k.val=k.val-1+1; omega⟩)⟩⟩
  in_bound a := by
    change Fintype.card {b // codedArc p R label b a} ≤ 2
    rw [Fintype.card_subtype,coded_indegree large]
    split <;> first | exact G.parents _ | decide
  out_bound a := by
    change Fintype.card {b // codedArc p R label a b} ≤ 2
    rw [Fintype.card_subtype]
    exact coded_outdegree _ _ _

variable {P J : Type*} [Fintype P] [Fintype J] [DecidableEq P] [DecidableEq J]

def eventHeight : Event P J→ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr _) => 2

def incidenceSource (G : Ends P J) : Source (eventArc G) where
  root := none
  height := eventHeight
  rises := by
    intro a b h
    rcases (event_arc_iff _ _ _).mp h with ⟨rfl,u,rfl⟩|⟨_,_,rfl,rfl,e,s,rfl,rfl⟩ <;> simp [eventHeight]
  root_free u := by simp [event_arc_iff]
  parent := by
    rintro (_|x) ne
    · exact (ne rfl).elim
    · cases x with
      | inl u => exact ⟨none,(event_arc_iff _ _ _).mpr (Or.inl ⟨rfl,u,rfl⟩)⟩
      | inr e => exact ⟨some (.inl (G e false)),(event_arc_iff _ _ _).mpr
          (Or.inr ⟨_,_,rfl,rfl,e,false,rfl,rfl⟩)⟩
  parents := by
    rintro (_|(_|e))
    · simp [event_arc_iff]
    · apply le_trans (b := 1) _ (by decide)
      apply card_le_one.mpr
      intro a ha b hb
      simp [event_arc_iff,incidenceArc] at ha hb
      grind
    · let l : Event P J := some (.inl (G e false))
      let r : Event P J := some (.inl (G e true))
      have sub : (univ.filter (fun b=>eventArc G b (some (.inr e)))) ⊆ {l,r} := by
        intro b hb
        rcases (event_arc_iff _ _ _).mp (mem_filter.mp hb).2 with ⟨_,_,h⟩|⟨x,y,rfl,eq,f,s,rfl,rfl⟩
        · cases h
        · have fe := Sum.inr.inj (Option.some.inj eq)
          subst f
          cases s <;> simp [l,r]
      simpa only [card_singleton] using (card_le_card sub).trans (card_insert_le l {r})

def rankCode : Option (LastRank P J) ≃ Fin (Fintype.card (Event P J)) :=
  (finSuccEquiv _).symm.trans (finCongr (by simp [Event]))

omit [DecidableEq P] [DecidableEq J] in
@[simp] theorem rankCode_val (o : Option (LastRank P J)) : (rankCode o).val=clock o := by
  cases o <;> simp [rankCode,clock]

theorem order_zero (G : Ends P J) (s : BinaryRealization.Order (eventArc G)) :
    (s.val none).val=0 := by
  have pos : 0<Fintype.card (Event P J) := by simp [Event]
  obtain ⟨z,hz⟩ := s.val.surjective ⟨0,pos⟩
  by_cases eq : z=none
  · subst z; simpa using congrArg Fin.val hz
  · obtain ⟨a,h⟩ := (incidenceSource G).parent z eq
    have less := s.property a z h
    rw [hz] at less
    exact (Nat.not_lt_zero _ less).elim

def eventOrderEquiv (G : Ends P J) : Ranking G ≃ BinaryRealization.Order (eventArc G) where
  toFun r := ⟨r.place.trans rankCode,by
    intro a b hab
    change (rankCode (r.place a)).val < (rankCode (r.place b)).val
    simpa using r.respects a b hab⟩
  invFun s := {
    place := s.val.trans rankCode.symm
    first := by
      apply rankCode.injective
      change rankCode (rankCode.symm (s.val none))=rankCode none
      apply Fin.ext
      simpa [clock] using order_zero G s
    respects := by
      intro a b h
      change clock (rankCode.symm (s.val a)) < clock (rankCode.symm (s.val b))
      rw [←rankCode_val,←rankCode_val]
      simpa using s.property a b h }
  left_inv r := by apply Ranking.ext; apply Equiv.ext; intro o; simp
  right_inv s := by apply Subtype.ext; apply Equiv.ext; intro o; simp

/-- Every query in the reconstruction is the count of literal rankings of a
one-component binary tree-child network. Values outside the oracle set are irrelevant. -/
def binaryQuery (G : Ends P J) (label : Event P J ≃ Fin (Fintype.card (Event P J))) (p : ℕ) : ℕ :=
  if h : p∈moduli (Fintype.card (Event P J)) then
    let b := mem_moduli.mp h
    Nat.card (BinaryRealization.VertexRanking (queryDiagram (incidenceSource G) label p
      b.2.2.pos (by have := b.1; omega)))
  else 0

/-- The end-to-end exact recovery theorem for #IncidenceLinearExtensions using
only bounded-size binary normal tree-child network ranking queries. -/
theorem binary_recovery (G : Ends P J) (label : Event P J ≃ Fin (Fintype.card (Event P J))) :
    reconstruct (Fintype.card (Event P J)) (binaryQuery G label) = Nat.card (IncidenceOrder G) := by
  have irr (u) : ¬eventArc G u u := fun h=>Nat.lt_irrefl _ ((incidenceSource G).rises u u h)
  calc
    _ = (words (eventArc G) univ).card := by
      apply reconstruct_correct (words_bound _)
      intro p hp
      obtain ⟨low,_,prime⟩ := mem_moduli.mp hp
      simp only [binaryQuery,dite_eq_left hp,BinaryRealization.ranking_count_words]
      exact (coded_congruence p prime (by omega) _ irr label).symm
    _ = Nat.card (BinaryRealization.Order (eventArc G)) :=
      (BinaryRealization.order_words_card _ irr).symm
    _ = Nat.card (IncidenceOrder G) := (Nat.card_congr ((rankingEquiv G).trans (eventOrderEquiv G))).symm

end NetworkRankings
