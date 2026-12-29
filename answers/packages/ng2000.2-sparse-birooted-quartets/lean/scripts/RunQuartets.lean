module

public import SparseBirooted.Tabulate
public import SparseBirooted.Orders
public meta import SparseBirooted.Defs
public meta import SparseBirooted.CoreDefs
public meta import SparseBirooted.BalanceDefs
public meta import SparseBirooted.DenseDefs
public meta import SparseBirooted.SearchDefs
public meta import SparseBirooted.TableDefs
public meta import SparseBirooted.OrderDefs
public import Lean.Data.Json
public meta import Lean.Data.Json

@[expose] public section

open SparseBirooted SparseBirooted.Order Lean

structure Query where
  n : Nat
  records : List (Array Nat)
  p : Nat
  clauses : Array (Array (Nat × Bool))
  deriving FromJson

def dump {α : Type} (f : α → Nat) (qs : List (Quartet α)) : Json :=
  toJson (qs.map (fun q => [f q.a,f q.b,f q.c,f q.d]))

def pointIndex (n m : Nat) : Point Nat m → Nat
  | .origin => 0
  | .anchor (.inl v) b => 1 + 2*v + b.toNat
  | .anchor (.inr none) b => 1 + 2*n + b.toNat
  | .anchor (.inr (some i)) b => 1 + 2*(n+1+i.val) + b.toNat
  | .port i b j => 1 + 2*(n+1+m) + 6*i.val + 3*b.toNat + j.val

def runQuery (q : Query) : Json :=
  let L := List.range q.n
  let Q : List (Quartet Nat) := q.records.map (fun a => ⟨a[0]!, a[1]!, a[2]!, a[3]!⟩)
  let balanced : Expanded Nat → Nat :=
    Sum.elim id (fun (i,b,j) => q.n + 6*i + 3*b.toNat + j.val)
  let dense : Nat ⊕ Nat → Nat := Sum.elim id (fun i => q.n + i)
  let cherry : Padded Nat → Nat := Sum.elim id (fun (i,b) => q.n + 2*i + b.toNat)
  let formulas : Fin q.clauses.size → Clause Nat := fun i =>
    let c := q.clauses[i]
    ⟨c[0]!,c[1]!,c[2]!⟩
  let toId := pointIndex q.n q.clauses.size
  Json.arr #[toJson (solve L Q 0 1), toJson (decideTable L Q 0 1),
    toJson (coreTaxa L Q 0 1), dump id (core Q 0 1),
    toJson [slack L Q 0 1,excess L Q 0 1,overlap Q 0 1],
    dump balanced (balancedInput Q 0 1 q.p), dump dense (denseInput L Q 0 1 q.p),
    dump cherry (padInput Q 0 2 q.p),
    toJson ((SparseBirooted.Order.encode formulas).map
      (fun (a,b,c) => [toId a,toId b,toId c]))]

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let queries : Array Query ← IO.ofExcept ((Json.parse input).bind fromJson?)
  IO.println (toJson (queries.map runQuery)).compress
