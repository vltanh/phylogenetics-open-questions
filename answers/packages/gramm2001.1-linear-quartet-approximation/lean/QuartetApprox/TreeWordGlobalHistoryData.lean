module
public import QuartetApprox.TreeWordGlobalTemplates
@[expose] public section
namespace QuartetApprox.TreeWordGlobal

/-- The actual static family is template index outside, correction count
inside; neither coordinate depends on the runtime profile. -/
abbrev Branch (b R : Nat) := Fin (templates b).length×Fin (R+1)
def branches (b R : Nat) : List (Branch b R) :=
  (List.finRange (templates b).length).flatMap
    (fun i => (List.finRange (R+1)).map (fun count => (i,count)))

theorem branches_mem (b R : Nat) (branch : Branch b R) : branch∈branches b R :=
  List.mem_flatMap.mpr ⟨branch.1,List.mem_finRange _,List.mem_map.mpr ⟨branch.2,List.mem_finRange _,Prod.eta branch⟩⟩

@[simp] theorem branches_length (b R : Nat) : (branches b R).length=(templates b).length*(R+1) := by
  simp [branches,List.length_flatMap]

def historyBlock (b R : Nat) (branch : Branch b R) (n : Nat) (visited : List Token) : List Token :=
  TreeWordEnumerate.fold (fun tuple history => Token.mk (templateAt b branch.1) branch.2.val tuple::history)
    (Loops.bounds b branch.2.val n (edgeCount b)) visited

def fullHistory (b R n : Nat) (initial : List Token) : List Token :=
  (branches b R).foldl (fun history branch => historyBlock b R branch n history) initial

/-- A cons-only history fold visits exactly the original enumeration
order, recording its reverse followed by all previous tokens. -/
theorem fold_history_cons {α β : Type} (f : α → β) (xs : List α) (initial : List β) :
    xs.foldl (fun history x => f x::history) initial=(xs.map f).reverse++initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append]

theorem historyBlock_eq (b R : Nat) (branch : Branch b R) (n : Nat) (visited : List Token) :
    historyBlock b R branch n visited=
      ((TreeWordEnumerate.tuples (Loops.bounds b branch.2.val n (edgeCount b))).map
        (fun tuple => Token.mk (templateAt b branch.1) branch.2.val tuple)).reverse++visited := by
  exact fold_history_cons _ _ _

theorem historyBlock_prior (b R : Nat) (branch : Branch b R) (n : Nat) (visited : List Token)
    (token : Token) (member : token∈visited) : token∈historyBlock b R branch n visited := by
  rw [historyBlock_eq]
  exact List.mem_append_right _ member

theorem historyBlock_token (b R : Nat) (branch : Branch b R) (n : Nat) (visited : List Token)
    (tuple : List Nat) (member : tuple∈TreeWordEnumerate.tuples (Loops.bounds b branch.2.val n (edgeCount b))) :
    Token.mk (templateAt b branch.1) branch.2.val tuple∈historyBlock b R branch n visited := by
  rw [historyBlock_eq]
  apply List.mem_append_left
  exact List.mem_reverse.mpr (List.mem_map.mpr ⟨tuple,member,rfl⟩)

end QuartetApprox.TreeWordGlobal
