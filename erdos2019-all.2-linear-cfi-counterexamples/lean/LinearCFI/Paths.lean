import LinearCFI.Neighbours

/-! Explicit finite paths, checked by ordinary `decide`; no connectivity
oracle or graph-recognition hypothesis is used. -/
namespace LinearCFI
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def LeafSlot (l r : Bool) (s : Fin 10) : Prop :=
  s=9 ∨ (l=true ∧ s=5) ∨ (r=true ∧ s=7)

instance (l r : Bool) (s : Fin 10) : Decidable (LeafSlot l r s) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def anchorTail : Bool → Bool → Bool → Fin 10 → List (Fin 10)
  | false, false, false => ![[], [4], [8], [6], [], [2,8], [], [1,4], [], [8]]
  | false, false, true => ![[], [4], [8], [7], [], [2,8], [1,4], [], [], [8]]
  | false, true, false => ![[], [4], [8], [6], [], [2,8], [], [6], [], [8]]
  | false, true, true => ![[], [4], [8], [], [], [3], [1,4], [6,1,4], [], [8]]
  | true, false, false => ![[], [4], [8], [6], [], [4], [], [1,4], [], [8]]
  | true, false, true => ![[], [4], [8], [7], [], [4], [1,4], [], [], [8]]
  | true, true, false => ![[], [4], [8], [6], [], [4], [], [6], [], [8]]
  | true, true, true => ![[], [4], [3], [], [], [4], [1,4], [6,1,4], [], [8]]

def alternateTail : Bool → Bool → Bool → Fin 12 → List (Fin 10)
  | false, false, false => ![[6,3,1], [3,6,0], [7,1,3], [1,7,2], [4,1,3], [1,4,0], [3,5,2], [5,3,1], [4,1,7,2], [5,3,6,0], [4,0,6], []]
  | false, false, true => ![[7,3,1], [3,7,0], [6,1,3], [1,6,2], [3,5,2], [5,3,1], [4,1,3], [1,4,0], [4,1,6,2], [5,3,7,0], [4,0,7], []]
  | false, true, false => ![[6,3,1], [2,8,0], [1,3], [1,2], [4,1,3], [1,4,0], [3,5], [], [4,1,2], [1,4,0], [2,5], []]
  | false, true, true => ![[3,1], [3,0], [6,1,3], [0,8,2], [3,5,2], [5,3,1], [4,1], [], [3,5,2], [5,3,0], [4,0], []]
  | true, false, false => ![[6,3,1], [3,6,0], [7,1], [], [4,1,3], [2,8,0], [3,2], [3,1], [6,3,2], [3,6,0], [7,2], []]
  | true, false, true => ![[7,3,1], [3,7,0], [6,1], [], [3,2], [3,1], [4,1,3], [2,8,0], [7,3,2], [3,7,0], [6,2], []]
  | true, true, false => ![[6,3,1], [2,8,0], [1], [], [4,1,3], [2,8,0], [3], [], [4,1,2], [3,6,0], [2], []]
  | true, true, true => ![[3,1], [3,0], [6,1], [], [3,2], [3,1], [4,1], [], [3,2], [3,0], [4,0], []]

theorem anchor_certificate : ∀ l r c s,
    s=0 ∨ (s :: anchorTail l r c s ++ [0]).IsChain (LocalAdj l r c) := by
  decide

theorem alternate_certificate : ∀ l r c e,
    ¬ LeafSlot l r (localEdge l r c e).1 →
    ¬ LeafSlot l r (localEdge l r c e).2 →
    ((localEdge l r c e).1 :: alternateTail l r c e ++
      [(localEdge l r c e).2]).IsChain
      ((localGraph l r c).deleteEdges
        {s((localEdge l r c e).1,(localEdge l r c e).2)}).Adj := by
  decide

theorem reachable_of_chain {α : Type*} (G : SimpleGraph α) (a b : α) (p : List α)
    (h : (a :: p ++ [b]).IsChain G.Adj) : G.Reachable a b := by
  simpa using (SimpleGraph.Walk.ofSupport (a :: p ++ [b]) (by simp) h).reachable

theorem local_reachable (l r c : Bool) (a b : Fin 10) :
    (localGraph l r c).Reachable a b := by
  have h0 : ∀ s, (localGraph l r c).Reachable s 0 := by
    intro s
    rcases anchor_certificate l r c s with hs | hs
    · subst s
      exact .refl
    · exact reachable_of_chain _ s 0 (anchorTail l r c s) hs
  exact (h0 a).trans (h0 b).symm

theorem local_edge_bypass (l r c : Bool) (e : Fin 12)
    (h1 : ¬ LeafSlot l r (localEdge l r c e).1)
    (h2 : ¬ LeafSlot l r (localEdge l r c e).2) :
    ((localGraph l r c).deleteEdges
      {s((localEdge l r c e).1,(localEdge l r c e).2)}).Reachable
      (localEdge l r c e).1 (localEdge l r c e).2 :=
  reachable_of_chain _ _ _ (alternateTail l r c e) (alternate_certificate l r c e h1 h2)

end LinearCFI
