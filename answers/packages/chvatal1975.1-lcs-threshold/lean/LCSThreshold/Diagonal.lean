module
public import LCSThreshold.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset
open scoped Classical

def common (x y : List Bool) : ℕ :=
  ((range (x.length+1)).filter fun k =>
    ∃ l : List Bool, l.length = k ∧ l.Sublist x ∧ l.Sublist y).sup id

def pref {n : ℕ} (i : Fin (n+1)) (p : WordPair n) : ℝ :=
  common ((List.ofFn p.1).take i.val) ((List.ofFn p.2).take (n-i.val))

def swapRev {n : ℕ} (p : WordPair n) : WordPair n :=
  (fun j => p.2 j.rev, fun j => p.1 j.rev)

def diff {n : ℕ} (i : Fin (n+1)) (p : WordPair n) :=
  pref i p - pref i (swapRev p)

def diagonal {n : ℕ} (p : WordPair n) : ℝ :=
  univ.sup' univ_nonempty (fun i => pref i p)

def neighbors {n : ℕ} (p p' : WordPair n) :=
  (oneBitApart p.1 p'.1 ∧ p.2 = p'.2) ∨ (p.1 = p'.1 ∧ oneBitApart p.2 p'.2)

end LCSThreshold
