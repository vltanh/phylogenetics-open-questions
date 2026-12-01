module
public import StarRefinement.UnitPairs
@[expose] public noncomputable section
namespace StarRefinement

theorem matching_second_live (P : List (PairCol α))
    (clean : ∀ q ∈ P, q.1.isSome || q.2.isSome)
    (matching : ∀ q ∈ P, q.1 = none ∨ q.2 = q.1) : ∀ q ∈ P, q.2.isSome := by
  intro q hq
  have c := clean q hq
  have m := matching q hq
  rcases q with ⟨x,y⟩
  cases x <;> cases y <;> simp_all

theorem not_before_delimiter (a b : α) (w : List α) (ne : a ≠ b) (absent : b ∉ w) :
    ¬[a,b].Sublist (b::w) := by
  intro sub
  rcases List.sublist_cons_iff.mp sub with skip|⟨R,eq,sub⟩
  · exact absent (skip.subset (by simp))
  · exact ne (List.cons.inj eq).1

theorem singleton_matching_unique (b : α) (w : List α) (absent : b ∉ w) (P : List (PairCol α))
    (legal : pairLegal P [b] (b::w)) (matching : ∀ q ∈ P, q.1 = none ∨ q.2 = q.1) :
    P = (some b,some b)::w.map (fun x => (none,some x)) := by
  cases P with
  | nil => simp [pairLegal] at legal
  | cons q P =>
    have live := matching_second_live (q::P) legal.1 matching q (by simp)
    have cleanTail : ∀ r ∈ P, r.1.isSome || r.2.isSome := fun r hr => legal.1 r (by simp [hr])
    have matchTail : ∀ r ∈ P, r.1 = none ∨ r.2 = r.1 := fun r hr => matching r (by simp [hr])
    have left := legal.2.1
    have right := legal.2.2
    cases hy : q.2 with
    | none => simp [hy] at live
    | some y =>
      have rightParts : y = b ∧ P.filterMap Prod.snd = w := by
        simpa only [filterMap_cons_toList,hy,Option.toList_some,List.singleton_append,List.cons.injEq] using right
      have qright : q.2 = some b := hy.trans (congrArg some rightParts.1)
      cases hx : q.1 with
      | none =>
        have leftTail : P.filterMap Prod.fst = [b] := by
          simpa only [filterMap_cons_toList,hx,Option.toList_none,List.nil_append] using left
        have sub := matching_pair_sublist P matchTail
        rw [leftTail,rightParts.2] at sub
        exact False.elim (absent (sub.subset (by simp)))
      | some x =>
        have leftParts : x = b ∧ P.filterMap Prod.fst = [] := by
          simpa only [filterMap_cons_toList,hx,Option.toList_some,List.singleton_append,List.cons.injEq] using left
        have tail := empty_pair_unique P cleanTail leftParts.2
        rw [rightParts.2] at tail
        have qeq : q = (some b,some b) := Prod.ext (hx.trans (congrArg some leftParts.1)) qright
        rw [qeq,tail]

theorem prefix_matching_unique (a b : α) (w : List α) (ne : a ≠ b) (absent : b ∉ w)
    (P : List (PairCol α)) (legal : pairLegal P [a,b] (a::b::w))
    (matching : ∀ q ∈ P, q.1 = none ∨ q.2 = q.1) :
    P = (some a,some a)::(some b,some b)::w.map (fun x => (none,some x)) := by
  cases P with
  | nil => simp [pairLegal] at legal
  | cons q P =>
    have live := matching_second_live (q::P) legal.1 matching q (by simp)
    have cleanTail : ∀ r ∈ P, r.1.isSome || r.2.isSome := fun r hr => legal.1 r (by simp [hr])
    have matchTail : ∀ r ∈ P, r.1 = none ∨ r.2 = r.1 := fun r hr => matching r (by simp [hr])
    have left := legal.2.1
    have right := legal.2.2
    cases hy : q.2 with
    | none => simp [hy] at live
    | some y =>
      have rightParts : y = a ∧ P.filterMap Prod.snd = b::w := by
        simpa only [filterMap_cons_toList,hy,Option.toList_some,List.singleton_append,List.cons.injEq] using right
      have qright : q.2 = some a := hy.trans (congrArg some rightParts.1)
      cases hx : q.1 with
      | none =>
        have leftTail : P.filterMap Prod.fst = [a,b] := by
          simpa only [filterMap_cons_toList,hx,Option.toList_none,List.nil_append] using left
        have sub := matching_pair_sublist P matchTail
        rw [leftTail,rightParts.2] at sub
        exact False.elim (not_before_delimiter a b w ne absent sub)
      | some x =>
        have leftParts : x = a ∧ P.filterMap Prod.fst = [b] := by
          simpa only [filterMap_cons_toList,hx,Option.toList_some,List.singleton_append,List.cons.injEq] using left
        have tail := singleton_matching_unique b w absent P ⟨cleanTail,leftParts.2,rightParts.2⟩ matchTail
        have qeq : q = (some a,some a) := Prod.ext (hx.trans (congrArg some leftParts.1)) qright
        rw [qeq,tail]

theorem short_prefix_matching_unique (a b : α) (w : List α) (ne : a ≠ b) (absent : b ∉ w)
    (P : List (PairCol α)) (legal : pairLegal P [b] (a::b::w))
    (matching : ∀ q ∈ P, q.1 = none ∨ q.2 = q.1) :
    P = (none,some a)::(some b,some b)::w.map (fun x => (none,some x)) := by
  cases P with
  | nil => simp [pairLegal] at legal
  | cons q P =>
    have live := matching_second_live (q::P) legal.1 matching q (by simp)
    have head := matching q (by simp)
    have cleanTail : ∀ r ∈ P, r.1.isSome || r.2.isSome := fun r hr => legal.1 r (by simp [hr])
    have matchTail : ∀ r ∈ P, r.1 = none ∨ r.2 = r.1 := fun r hr => matching r (by simp [hr])
    have left := legal.2.1
    have right := legal.2.2
    cases hy : q.2 with
    | none => simp [hy] at live
    | some y =>
      have rightParts : y = a ∧ P.filterMap Prod.snd = b::w := by
        simpa only [filterMap_cons_toList,hy,Option.toList_some,List.singleton_append,List.cons.injEq] using right
      have qright : q.2 = some a := hy.trans (congrArg some rightParts.1)
      cases hx : q.1 with
      | none =>
        have leftTail : P.filterMap Prod.fst = [b] := by
          simpa only [filterMap_cons_toList,hx,Option.toList_none,List.nil_append] using left
        have tail := singleton_matching_unique b w absent P ⟨cleanTail,leftTail,rightParts.2⟩ matchTail
        have qeq : q = (none,some a) := Prod.ext hx qright
        rw [qeq,tail]
      | some x =>
        have leftParts : x = b ∧ P.filterMap Prod.fst = [] := by
          simpa only [filterMap_cons_toList,hx,Option.toList_some,List.singleton_append,List.cons.injEq] using left
        have eq : some a = some b := by simpa only [hx,qright,Option.some_ne_none,false_or,leftParts.1] using head
        exact False.elim (ne (Option.some.inj eq))

end StarRefinement
