module

public import HaplotypeCuts.Solve
public import HaplotypeCuts.Mixed
public import HaplotypeCuts.Examples
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public meta import HaplotypeCuts.SolveDefs
public meta import HaplotypeCuts.MixedDefs
public meta import HaplotypeCuts.ExampleDefs

@[expose] public section

open HaplotypeCuts

def pickByOrder {α : Type} [LinearOrder α] : Pick α :=
  fun s h => ⟨s.min' h, s.min'_mem h⟩

def chooseHap {n : ℕ} : Pick (Haplotype (Fin n)) := fun s h =>
  let code := (s.image List.ofFn).min' (h.image _)
  let value := fun i : Fin n => code[i.val]?.getD false
  ⟨value, by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ((s.image List.ofFn).min'_mem (h.image _))
    have eq : value = x := by
      funext i
      simp [value, code, ← he]
    exact eq.symm ▸ hx⟩

def choosePeel {n : ℕ} : Pick (Peel (Fin n)) :=
  letI : LinearOrder (Genotype (Fin n)) := LinearOrder.lift' List.ofFn List.ofFn_injective
  letI : LinearOrder (Fin n × Bool) := LinearOrder.lift' toLex toLex.injective
  letI : LinearOrder (Peel (Fin n)) := LinearOrder.lift' toLex toLex.injective
  pickByOrder

def report {n : ℕ} (H : Vertices (Fin n)) : String :=
  let values := H.image fun x => (List.ofFn x).foldr (fun a v => 2 * v + a.toNat) 0
  String.intercalate "," ((values.sort (· ≤ ·)).map toString)

def process (m : ℕ) (rows : List ℕ) : String :=
  let g : Fin rows.length → Genotype (Fin m) := fun e j =>
    ⟨rows[e.val] / 3 ^ j.val % 3, Nat.mod_lt _ (by decide)⟩
  let S := Finset.univ.image g
  let result := mpph chooseHap choosePeel S
  let perfect := result.elim "x" report
  report (mixed chooseHap g) ++ "|" ++ perfect

def main (args : List String) : IO Unit := do
  let square := greedy squareG Finset.univ
  let triangles := greedy exampleG Finset.univ
  unless square.haplotypes.card = 4 ∧ square.pairs = 2 ∧ square.unmatched.card = 0 ∧
      (∀ i, squareH i ∈ square.haplotypes) ∧ triangles.haplotypes.card = 7 ∧
      triangles.pairs = 3 ∧ triangles.unmatched.card = 0 ∧
      (∀ i, exampleH i ∈ triangles.haplotypes) do
    throw (IO.userError "Greedy example mismatch")
  if args.isEmpty then
    IO.println "Greedy examples passed."
  else
    let lines ← IO.FS.lines args.head!
    for line in lines do
      match (line.splitOn " ").map String.toNat! with
      | [] => throw (IO.userError "Missing column count")
      | m :: rows => IO.println (process m rows)
