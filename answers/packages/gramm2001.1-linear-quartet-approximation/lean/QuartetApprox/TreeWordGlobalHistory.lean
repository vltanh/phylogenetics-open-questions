module
public import QuartetApprox.TreeWordGlobalHistoryData
@[expose] public section
namespace QuartetApprox.TreeWordGlobal

/-- Every prefix of the static branch family preserves all earlier
visited tokens. This is a proof invariant, not a stored runtime history. -/
theorem historyFold_prior (b R n : Nat) (xs : List (Branch b R)) (initial : List Token)
    (token : Token) (member : token∈initial) :
    token∈xs.foldl (fun history branch => historyBlock b R branch n history) initial := by
  induction xs generalizing initial with
  | nil => exact member
  | cons branch xs ih =>
    exact ih _ (historyBlock_prior b R branch n initial token member)

theorem historyFold_token (b R n : Nat) (xs : List (Branch b R)) (initial : List Token)
    (branch : Branch b R) (inBranches : branch∈xs) (tuple : List Nat)
    (member : tuple∈TreeWordEnumerate.tuples (Loops.bounds b branch.2.val n (edgeCount b))) :
    Token.mk (templateAt b branch.1) branch.2.val tuple∈
      xs.foldl (fun history branch => historyBlock b R branch n history) initial := by
  induction xs generalizing initial with
  | nil => cases inBranches
  | cons first xs ih =>
    rcases List.mem_cons.mp inBranches with same | tail
    · subst first
      exact historyFold_prior b R n xs (historyBlock b R branch n initial) _
        (historyBlock_token b R branch n initial tuple member)
    · exact ih (historyBlock b R first n initial) tail

theorem fullHistory_prior (b R n : Nat) (initial : List Token) (token : Token) (member : token∈initial) :
    token∈fullHistory b R n initial := historyFold_prior b R n (branches b R) initial token member

theorem fullHistory_token (b R n : Nat) (initial : List Token) (branch : Branch b R) (tuple : List Nat)
    (member : tuple∈TreeWordEnumerate.tuples (Loops.bounds b branch.2.val n (edgeCount b))) :
    Token.mk (templateAt b branch.1) branch.2.val tuple∈fullHistory b R n initial :=
  historyFold_token b R n (branches b R) initial branch (branches_mem b R branch) tuple member

/-- Every source template/count/tuple witness occurs in the exact full
history of the actual finite family chain. No representation is changed. -/
theorem source_history_complete (b R n : Nat) (T : Tree Nat) (templateMem : T∈templates b)
    (count : Nat) (countR : count≤R) (tuple : List Nat)
    (member : tuple∈TreeWordEnumerate.tuples (Loops.bounds b count n (edgeCount b))) :
    Token.mk T count tuple∈fullHistory b R n [] := by
  obtain ⟨i,hi,templateEq⟩ := List.getElem_of_mem templateMem
  let branch : Branch b R := (⟨i,hi⟩,⟨count,by omega⟩)
  have hit := fullHistory_token b R n [] branch tuple member
  simpa only [branch,templateAt,Fin.val_mk,templateEq] using hit

end QuartetApprox.TreeWordGlobal
