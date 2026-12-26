module
public import StarRefinement.PairWords
@[expose] public noncomputable section
namespace StarRefinement

def prependPair (x y : Option α) (R : List (PairCol α)) :=
  if x.isSome || y.isSome then (x,y)::R else R

theorem filterMap_cons_toList (f : β → Option γ) (q : β) (P : List β) :
    (q::P).filterMap f = (f q).toList++P.filterMap f := by cases eq : f q <;> simp [eq]

theorem pairLegal_prepend (x y : Option α) (R : List (PairCol α)) (u v : List α)
    (legal : pairLegal R u v) : pairLegal (prependPair x y R) (x.toList++u) (y.toList++v) := by
  cases x <;> cases y <;> simp_all [pairLegal,prependPair]

theorem pairCost_prepend (d : Price α) (hd : good d) (x y : Option α) (R : List (PairCol α)) :
    pairCost d (prependPair x y R) = d x y+pairCost d R := by
  cases x <;> cases y <;> simp [prependPair,pairCost,hd.2.2 none]

theorem pair_glue_aux (d : Price α) (hd : metric d) (n : ℕ) :
    ∀ P Q : List (PairCol α), P.length+Q.length = n →
    (∀ q ∈ P, q.1.isSome || q.2.isSome) → (∀ q ∈ Q, q.1.isSome || q.2.isSome) →
    P.filterMap Prod.snd = Q.filterMap Prod.fst →
    ∃ R, pairLegal R (P.filterMap Prod.fst) (Q.filterMap Prod.snd) ∧
      pairCost d R ≤ pairCost d P+pairCost d Q := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P Q count cp cq common
    cases P with
    | nil =>
      refine ⟨Q,⟨cq,?_,rfl⟩,?_⟩
      · simpa using common.symm
      · simp [pairCost]
    | cons p P =>
      cases Q with
      | nil =>
        refine ⟨p::P,⟨cp,rfl,?_⟩,?_⟩
        · simpa using common
        · simp [pairCost]
      | cons q Q =>
        have cpTail : ∀ r ∈ P, r.1.isSome || r.2.isSome := fun r hr => cp r (by simp [hr])
        have cqTail : ∀ r ∈ Q, r.1.isSome || r.2.isSome := fun r hr => cq r (by simp [hr])
        cases pc : p.2 with
        | none =>
          have shared : P.filterMap Prod.snd = (q::Q).filterMap Prod.fst := by
            simpa only [filterMap_cons_toList,pc,Option.toList_none,List.nil_append] using common
          have smaller : P.length+(q::Q).length < n := by simp only [List.length_cons] at count ⊢;omega
          obtain ⟨R,legal,bound⟩ := ih _ smaller P (q::Q) rfl cpTail cq shared
          refine ⟨prependPair p.1 none R,?_,?_⟩
          · simpa only [filterMap_cons_toList,Option.toList_none,List.nil_append] using
              pairLegal_prepend p.1 none R _ _ legal
          · rw [pairCost_prepend d hd.1]
            simp only [pairCost,List.map_cons,List.sum_cons,pc] at bound ⊢
            linarith
        | some a =>
          cases qc : q.1 with
          | none =>
            have shared : (p::P).filterMap Prod.snd = Q.filterMap Prod.fst := by
              simpa only [filterMap_cons_toList,qc,Option.toList_none,List.nil_append] using common
            have smaller : (p::P).length+Q.length < n := by simp only [List.length_cons] at count ⊢;omega
            obtain ⟨R,legal,bound⟩ := ih _ smaller (p::P) Q rfl cp cqTail shared
            refine ⟨prependPair none q.2 R,?_,?_⟩
            · simpa only [filterMap_cons_toList,Option.toList_none,List.nil_append] using
                pairLegal_prepend none q.2 R _ _ legal
            · rw [pairCost_prepend d hd.1]
              simp only [pairCost,List.map_cons,List.sum_cons,qc] at bound ⊢
              linarith
          | some b =>
            have shared : a::P.filterMap Prod.snd = b::Q.filterMap Prod.fst := by
              simpa only [filterMap_cons_toList,pc,qc,Option.toList_some,List.singleton_append] using common
            have heads := List.cons.inj shared
            have qca : q.1 = some a := qc.trans (congrArg some heads.1.symm)
            have smaller : P.length+Q.length < n := by simp only [List.length_cons] at count;omega
            obtain ⟨R,legal,bound⟩ := ih _ smaller P Q rfl cpTail cqTail heads.2
            refine ⟨prependPair p.1 q.2 R,?_,?_⟩
            · simpa only [filterMap_cons_toList] using pairLegal_prepend p.1 q.2 R _ _ legal
            · rw [pairCost_prepend d hd.1]
              have triangle := hd.2.1 p.1 (some a) q.2
              simp only [pairCost,List.map_cons,List.sum_cons,pc,qca] at bound ⊢
              linarith

theorem distance_triangle (d : Price α) (hd : metric d) (u v w : List α) :
    distance d u w ≤ distance d u v+distance d v w := by
  obtain ⟨P,hp,pvalue,pbest⟩ := pair_attained d u v
  obtain ⟨Q,hq,qvalue,qbest⟩ := pair_attained d v w
  have common := hp.2.2.trans hq.2.1.symm
  obtain ⟨R,legal,bound⟩ := pair_glue_aux d hd (P.length+Q.length) P Q rfl hp.1 hq.1 common
  rw [hp.2.1,hq.2.2] at legal
  have lower := distance_le_pairCost d u w R legal
  rw [pvalue,qvalue] at bound
  exact lower.trans bound

end StarRefinement
