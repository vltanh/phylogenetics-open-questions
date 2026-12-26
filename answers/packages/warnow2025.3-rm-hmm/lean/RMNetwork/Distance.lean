module
public import RMNetwork.Arbor
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

def dist (A : Arbor X V) (P : V → V) (u v : V) : ℕ :=
  if u = v then 0
  else if A.rank v ≤ A.rank u then
    if A.rank (P u) < A.rank u then dist A P (P u) v + 1 else 0
  else
    if A.rank (P v) < A.rank v then dist A P u (P v) + 1 else 0
termination_by A.rank u + A.rank v

def length (A : Arbor X V) (P : V → V) (x y : X) : ℕ :=
  A.dist P (A.tip x) (A.tip y)

variable {P : V → V}

lemma self (A : Arbor X V) (P : V → V) (u : V) : A.dist P u u = 0 := by
  rw [dist, ite_eq_left rfl]

lemma down_left (h : A.Sound) (e : A.edge (P u) u) (ne : u ≠ v)
    (le : A.rank v ≤ A.rank u) :
    A.dist P u v = A.dist P (P u) v + 1 := by
  rw [dist, ite_eq_right ne, ite_eq_left le, ite_eq_left (h.order e)]

lemma down_right (h : A.Sound) (e : A.edge (P v) v) (ne : u ≠ v)
    (lt : A.rank u < A.rank v) :
    A.dist P u v = A.dist P u (P v) + 1 := by
  rw [dist, ite_eq_right ne, ite_eq_right (not_le.mpr lt), ite_eq_left (h.order e)]

end Arbor
end RMNetwork
