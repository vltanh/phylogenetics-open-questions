module
public import QuartetApprox.MinCutWordFind
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

/-- The flag disambiguates absence from vertex zero, whose unary word is empty. -/
def FoundCode {n : Nat} (value : Option (Fin n × Fin n)) (r : RegisterFile 16) : Prop :=
  match value with
  | none => r 14=[]
  | some (x,y) => r 14=[true] ∧ r 15=nodeWord x ∧ r 16=nodeWord y

def considerPair {α : Type} (eligible : α → Bool) (old : Option α) (e : α) : Option α :=
  match old with
  | some a => some a
  | none => if eligible e then some e else none

theorem pairResult_found {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (capacityBound : ∀ x y,c x y≤W)
    (skew : ∀ x y,f x y= -f y x) (bound : ∀ x y,f x y≤(c x y : Int))
    (s : Fin n) (state : Flow.SearchState (Fin n)) (good : Flow.GoodSearch c f s state)
    (x y : Fin n) (old : Option (Fin n × Fin n)) (r : RegisterFile 16)
    (found : FoundCode old r) (hx : r 3=nodeWord x) (hy : r 4=nodeWord y) :
    FoundCode (considerPair (Flow.eligible c f state) old (x,y))
      (pairResult c f W state x y r) := by
  have flag := candidateFlag_correct c f W capacityBound skew bound s state good x y
  cases old with
  | none =>
    have empty : r 14=[] := found
    by_cases eligible : Flow.eligible c f state (x,y)=true
    · have flag' : fetchFlag (candidateTerminal c f W state x y)=true := flag.mpr eligible
      have h14 := (remembered_values (pairFetched c f W state x y r)).1
      have h15 := (remembered_values (pairFetched c f W state x y r)).2.1
      have h16 := (remembered_values (pairFetched c f W state x y r)).2.2
      have flagOut : remembered (pairFetched c f W state x y r) 14=[true] := by
        rw [h14,pairFetched_high c f W state x y r 14 (by decide),empty]
      have xOut : remembered (pairFetched c f W state x y r) 15=nodeWord x := by
        rw [h15]
        exact (pairFetched_low c f W state x y r 3).trans hx
      have yOut : remembered (pairFetched c f W state x y r) 16=nodeWord y := by
        rw [h16]
        exact (pairFetched_low c f W state x y r 4).trans hy
      simpa only [considerPair,eligible,ite_true,pairResult,empty,triedPair,flag',FoundCode]
        using And.intro flagOut (And.intro xOut yOut)
    · have flag' : fetchFlag (candidateTerminal c f W state x y)≠true :=
        fun h => eligible (flag.mp h)
      simpa only [considerPair,eligible,ite_false,pairResult,empty,ite_true,triedPair,flag',Bool.false_eq_true,FoundCode]
        using (pairFetched_high c f W state x y r 14 (by decide)).trans empty
  | some e =>
    obtain ⟨a,b⟩ := e
    have nonempty : r 14≠[] := by rw [found.1]; decide
    simpa only [considerPair,pairResult,nonempty,ite_false] using found

theorem considerPair_fold_some {α : Type} (eligible : α → Bool) (a : α) (xs : List α) :
    xs.foldl (considerPair eligible) (some a)=some a := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.foldl,considerPair] using ih

/-- Scanning in order and retaining the first success is exactly List.find?. -/
theorem considerPair_fold_none {α : Type} (eligible : α → Bool) (xs : List α) :
    xs.foldl (considerPair eligible) none=xs.find? eligible := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : eligible x
    · simpa [List.foldl,considerPair,hx] using ih
    · simp only [List.foldl,considerPair,hx,ite_true,considerPair_fold_some,List.find?_cons,hx]

theorem considerPair_fold {α : Type} (eligible : α → Bool) (old : Option α) (xs : List α) :
    xs.foldl (considerPair eligible) old=old.or (xs.find? eligible) := by
  cases old with
  | none => exact considerPair_fold_none eligible xs
  | some a => exact considerPair_fold_some eligible a xs

theorem considerPair_row_major {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (state : Flow.SearchState (Fin n)) :
    ((List.finRange n).flatMap (fun x => (List.finRange n).map (fun y => (x,y)))).foldl
        (considerPair (Flow.eligible c f state)) none=
      Flow.nextEdge (List.finRange n) c f state :=
  considerPair_fold_none _ _

end QuartetApprox.MinCut.Word
