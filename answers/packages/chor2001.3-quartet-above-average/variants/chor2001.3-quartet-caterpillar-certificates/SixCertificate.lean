module

public import CaterpillarFilter

@[expose] public section

namespace CaterpillarProjection

abbrev Ballot := Fin 3
abbrev Resolution := Pair × Pair

def renumber (f : Ballot) (x : ℕ) : ℕ :=
  if f.val = 0 then x else if x = 0 then f.val else if x = f.val then 0 else x

def ballotRows (f : Ballot) : List Resolution :=
  votes.map fun ((a,b),(c,d)) => ((renumber f a, renumber f b),(renumber f c, renumber f d))

/-- Every row uses four of the six taxa and each possible omitted pair occurs once. -/
def completeSixVote (f : Ballot) : Prop :=
  (∀ q ∈ ballotRows f, [q.1.1,q.1.2,q.2.1,q.2.2].Nodup ∧
    q.1.1<6 ∧ q.1.2<6 ∧ q.2.1<6 ∧ q.2.2<6) ∧
  ∀ i j : Fin 6, i ≠ j → (ballotRows f).countP (fun ((a,b),(c,d)) =>
    !([a,b,c,d].contains i.val || [a,b,c,d].contains j.val)) = 1

instance (f : Ballot) : Decidable (completeSixVote f) := by
  unfold completeSixVote
  infer_instance

theorem ballots_complete : ∀ f : Ballot, completeSixVote f := by decide +kernel

def catSixScore (f : Ballot) (p : List ℕ) : ℕ :=
  ((ballotRows f).map fun ((a,b),(c,d)) =>
      separated (p.idxOf a) (p.idxOf b) (p.idxOf c) (p.idxOf d)).sum

def centralSixScore (f : Ballot) (p : Cherries) : ℕ :=
  (ballotRows f).countP fun (s,t) => p.any fun e => pairIs e s.1 s.2 || pairIs e t.1 t.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem all_six_orders_table : ∀ f : Ballot, (List.range 6).permutations'.all
    (fun p => decide (catSixScore f p = 5)) = true := by decide +kernel

theorem all_six_orders (f : Ballot) (p : List ℕ) (hp : p.Perm (List.range 6)) :
    catSixScore f p = 5 := by
  have tab := List.all_eq_true.mp (all_six_orders_table f) p (List.mem_permutations'.mpr hp)
  simpa using tab

theorem matching_six_table : sixMatchings.all (fun p =>
    (List.finRange 3).all (fun f => decide (centralSixScore f p ≤ 6)) &&
    (List.finRange 3).any (fun f => decide (centralSixScore f p = 6))) = true := by
  decide +kernel

theorem matching_six (p : Cherries) (hp : p ∈ sixMatchings) :
    (∀ f : Ballot, centralSixScore f p ≤ 6) ∧ ∃ f : Ballot, centralSixScore f p = 6 := by
  have tab := Bool.and_eq_true_iff.mp (List.all_eq_true.mp matching_six_table p hp)
  refine ⟨fun f => of_decide_eq_true (List.all_eq_true.mp tab.1 _ (List.mem_finRange _)), ?_⟩
  obtain ⟨f,_,good⟩ := List.any_eq_true.mp tab.2
  exact ⟨f,of_decide_eq_true good⟩

/-- The two possible six-leaf shapes, coded by their spine order or three cherries. -/
inductive SixTree
  | caterpillar (p : List ℕ) (h : p.Perm (List.range 6))
  | centre (p : Cherries) (h : p ∈ sixMatchings)

def SixTree.score (tree : SixTree) (f : Ballot) : ℕ :=
  match tree with
  | .caterpillar p _ => catSixScore f p
  | .centre p _ => centralSixScore f p

def SixTree.central (tree : SixTree) : Bool :=
  match tree with
  | .caterpillar .. => false
  | .centre .. => true

theorem select_ballot (tree : SixTree) :
    ∃ f : Ballot, tree.score f = 5 + (if tree.central then 1 else 0) := by
  cases tree with
  | caterpillar p hp => exact ⟨0,all_six_orders _ _ hp⟩
  | centre p hp => exact (matching_six p hp).2

theorem six_complete_gap :
    completeSixVote 0 ∧
    (∀ p : List ℕ, p.Perm (List.range 6) → catSixScore 0 p = 5) ∧
    (∀ tree : SixTree, tree.score 0 ≤ 6) ∧ ∃ tree : SixTree, tree.score 0 = 6 := by
  refine ⟨ballots_complete _, all_six_orders _, ?_, ?_⟩
  · intro tree
    cases tree with
    | caterpillar p hp => change catSixScore 0 p ≤ 6; rw [all_six_orders _ _ hp]; decide
    | centre p hp => exact (matching_six p hp).1 0
  · exact ⟨.centre [(0,1),(2,3),(4,5)] (by decide +kernel), by decide +kernel⟩

end CaterpillarProjection
