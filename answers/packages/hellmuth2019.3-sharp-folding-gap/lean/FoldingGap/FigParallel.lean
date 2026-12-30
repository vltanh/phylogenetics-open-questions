module

public import FoldingGap.FigResult
public import FoldingGap.Parallel

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure


theorem multi : Multi parallelHost := by
  constructor
  · rw [Subsingleton.elim (show DecidableEq Pt from fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq Pt)]
    decide
  · unfold Arc; decide
  · rfl
  · rfl
  · rfl
  · decide
  · unfold Function.Injective
    decide
  · decide
  · decide
  · decide

theorem alt_path : Reach parallelHost 2 4 :=
  (Relation.ReflTransGen.single (show Arc parallelHost 2 3 by unfold Arc; decide)).tail
    (by unfold Arc; decide)

theorem parallel_fit : Fits input parallelHost alternate := by
  constructor
  · intro i
    split
    · exact (show ∀ j, input.spec j → alternate.tail j = alternate.head j by
        simp only [input]; decide) i (by assumption)
    · exact (show ∀ j, ¬input.spec j → Arc parallelHost (alternate.tail j) (alternate.head j) by
        simp only [input,Arc]; decide) i (by assumption)
  · intro i sp
    rcases sp with rfl|rfl|rfl
    · exact ⟨_,_,Or.inr ⟨2,by decide,rfl⟩,Or.inr ⟨3,by decide,rfl⟩,
        2,3,by unfold Arc; decide,by unfold Arc; decide,by decide,alt_path,
        Relation.ReflTransGen.single (by unfold Arc; decide)⟩
    · exact ⟨_,_,Or.inl ⟨1,by decide,rfl⟩,Or.inl ⟨2,by decide,rfl⟩,
        6,7,by unfold Arc; decide,by unfold Arc; decide,by decide,.refl,.refl⟩
    · exact ⟨_,_,Or.inr ⟨4,by decide,rfl⟩,Or.inr ⟨5,by decide,rfl⟩,8,9,
        by unfold Arc; decide,by unfold Arc; decide,by decide,.refl,.refl⟩
  · have h : ∀ i j, j ∈ input.branch i →
        (¬input.spec i ∧ ¬input.spec j ∧ alternate.head i = alternate.head j ∧
          alternate.tail i = alternate.tail j) ∨
        ((alternate.head i = alternate.tail j ∨ Arc parallelHost (alternate.head i)
            (alternate.tail j) ∨ (alternate.head i = 1 ∧ alternate.tail j = 4)) ∧
          (input.spec i → input.spec j → alternate.head i ≠ alternate.head j)) := by
      simp only [input,Arc]; decide
    intro i j e
    rcases h i j e with x|⟨q,d⟩
    · exact .inl x
    refine .inr ⟨?_,d⟩
    rcases q with r|r|⟨r,t⟩
    · rw [r]
    · exact .single r
    · rw [r,t]
      exact alt_path.head (by unfold Arc; decide)
  · have h : ∀ i a, a ∈ input.buds i →
        (alternate.head i = parallelHost.leaf a ∨
        Arc parallelHost (alternate.head i) (parallelHost.leaf a)) ∧
        (input.spec i → alternate.head i ≠ parallelHost.leaf a) := by
      simp only [input,Arc]; decide
    intro i a e
    exact (h i a e).imp_left (fun q =>
      q.elim (fun f => by rw [f]) Relation.ReflTransGen.single)

theorem parallel_bound {V : Type} [Fintype V] {N : Graph V Tax}
    (ok : Multi N) (r : Reconciles input N) :
    costs host ≤ costs N ∨ Costs.mk 2 2 2 10 11 2 ≤ costs N := by
  have pos : 1 ≤ hybrids N := by
    by_contra h
    have q := lower (ok.simple (by omega)) r
    rw [host_cost] at q
    exact h q.1
  obtain ⟨f,fit⟩ := r
  have spec : input.spec 0 := .inl rfl
  obtain ⟨x,y,a,b,split⟩ := fit.split _ spec
  have t := ok.parallel_split split (by
    rintro u (rfl|rfl)
    · exact (top fit a).2
    · exact (top fit b).2)
  have l := Valid.has_block N pos
  have u := Valid.upper_level N
  have m := Valid.mass N
  have v := Valid.counted_vertices ok
  have e := Valid.counted_arcs ok
  rw [show Fintype.card Tax = 5 by decide] at v
  rw [host_cost]
  change (1 ≤ _ ∧ 1 ≤ _ ∧ 3 ≤ _ ∧ 10 ≤ _ ∧ 10 ≤ _ ∧ 1 ≤ _) ∨
    (2 ≤ _ ∧ 2 ≤ _ ∧ 2 ≤ _ ∧ 10 ≤ _ ∧ 11 ≤ _ ∧ 2 ≤ _)
  dsimp [costs]
  omega

theorem parallel_cost : costs parallelHost = ⟨2,2,2,10,11,2⟩ := by
  have h : hybrids parallelHost = 2 := by
    unfold hybrids
    rw [filter_congr
      (fun i _ => show Hybrid parallelHost i ↔ 2 ≤ (parallelHost.parents i).length from Iff.rfl)]
    decide
  have t : trees parallelHost = 2 := by
    unfold trees
    rw [filter_congr
      (fun i _ => show TreePoint parallelHost i ↔ 2 ≤ (parallelHost.children i).length from Iff.rfl)]
    decide
  have low := parallel_bound multi ⟨_,parallel_fit⟩
  rw [host_cost] at low
  have q : 2 ≤ level parallelHost := (low.resolve_left
    (fun e => (by decide : ¬3 ≤ (2 : ℕ)) (e.2.2.1.trans_eq t))).2.2.2.2.2
  have l := Valid.upper_level parallelHost
  have v : Fintype.card Pt = 10 := by decide
  have r : excess parallelHost = 2 := by unfold excess; decide
  have e := Valid.counted_arcs multi
  simp only [costs,Costs.mk.injEq]
  omega

theorem frontier :
    Multi parallelHost ∧ Reconciles input parallelHost ∧ costs parallelHost = ⟨2,2,2,10,11,2⟩ ∧
    ∀ (V : Type) [Fintype V] (N : Graph V Tax), Multi N → Reconciles input N →
      costs host ≤ costs N ∨ costs parallelHost ≤ costs N := by
  refine ⟨multi,⟨_,parallel_fit⟩,parallel_cost,?_⟩
  intro V inst N ok r
  rw [parallel_cost]
  exact parallel_bound ok r


end Figure

end FoldingGap
