module
public import QuartetBootstrap.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetBootstrap
open Finset
open scoped Classical

structure Datum where
  count : Counts
  mass : ℕ
  pick : Option Split
  raw : Split
  lo : PairIndex → ℕ
  edge : ℕ
  tips : Taxon → ℕ

namespace Datum

def split (a : Datum) := a.pick.getD 0

def disagrees (a : Datum) : Bool := a.pick.isSome && a.raw != a.split

def rad (a : Datum) (b : Bool) (r : PairIndex) : ℕ :=
  let f (i : Fin 5) := (a.count i).val * (chord b r i)^2
  f 0 + (f 1 + (f 2 + (f 3 + f 4)))

def weight (a : Datum) : ℕ :=
  let f (i : Fin 5) := (a.count i).val.factorial
  120 / (f 0 * (f 1 * (f 2 * (f 3 * f 4))))

def pairs (a : Datum) : Taxon → Taxon → ℕ :=
  ![![0, a.lo 0, a.lo 1, a.lo 2],
    ![a.lo 0, 0, a.lo 3, a.lo 4],
    ![a.lo 1, a.lo 3, 0, a.lo 5],
    ![a.lo 2, a.lo 4, a.lo 5, 0]]

def tot (a : Datum) (i : Taxon) :=
  a.pairs i 0 + a.pairs i 1 + a.pairs i 2 + a.pairs i 3

def opp (a : Datum) : Split → ℕ :=
  ![a.lo 0 + a.lo 5, a.lo 1 + a.lo 4, a.lo 2 + a.lo 3]

def gap (a : Datum) : Split → ℕ :=
  ![Nat.dist (a.opp 1) (a.opp 2), Nat.dist (a.opp 0) (a.opp 2),
    Nat.dist (a.opp 0) (a.opp 1)]

def total (a : Datum) := a.opp 0 + a.opp 1 + a.opp 2

def valid (a : Datum) (b : Bool) : Bool :=
  a.mass == a.weight &&
  (List.finRange 6).all (fun r =>
    let v := a.rad b r * 10^28
    decide (a.lo r ^ 2 ≤ v) && decide (v < (a.lo r + 1)^2)) &&
  (List.finRange 4).all (fun i =>
    let j := partner a.split i
    a.tips i + a.tot j == 2 * a.pairs i j + a.tot i) &&
  (if a.pick.isSome then
    (List.finRange 3).all (fun s => s == a.split || decide (a.opp a.split + 2 < a.opp s)) &&
    (List.finRange 3).all (fun s => s == a.raw || decide (a.gap a.raw + 4 < a.gap s)) &&
    (List.finRange 4).all (fun i => decide (4 ≤ a.tips i)) &&
    (a.raw == a.split || decide (a.total + 6 < 3 * a.opp a.raw)) &&
    (a.edge + 3 * a.opp a.split == a.total)
  else
    a.rad b 0 == 0 && a.rad b 1 == 0 && a.rad b 3 == 0 &&
    a.rad b 2 == a.rad b 4 && a.rad b 4 == a.rad b 5 &&
    a.edge == 0)

theorem weight_eq (a : Datum) : a.weight = multiplicity a.count := by
  simp [weight,multiplicity,Fin.prod_univ_succ]
  rfl

theorem rad_eq (a : Datum) (b : Bool) (r : PairIndex) :
    resampled b a.count r = Real.sqrt (a.rad b r) / 10000 := by
  simp [rad,resampled,Fin.sum_univ_succ]

end Datum
end QuartetBootstrap
