module
public import WernQuartets.SelectorDefs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

def bottomSet {n : ℕ} (Q : Profile n) (x a b c : Fin n) : Set (Fin n) :=
  {z | ¬conflict Q x a b z ∧ ¬conflict Q x a c z ∧ ¬conflict Q x b c z}

def selectedContacts {n : ℕ} (Q : Profile n) : Set (Set (Fin n) × Set (Fin n)) :=
  {p | ∃ x y a b c d, panel Q x y a b c d ∧ p = (bottomSet Q x a b c,bottomSet Q y a b c)}

def portBlock {n s : ℕ} (S : Scaffold n s) (i : Fin S.count) (u : Fin (S.size i)) :
    Set (Fin n) :=
  {x | onPath S.tree (S.center i) (S.tree.leaf x) (S.port i u)}

def contactBlocks {n s : ℕ} (S : Scaffold n s) : Set (Set (Fin n) × Set (Fin n)) :=
  {p | ∃ (i : Fin S.count) (u v : Fin (S.size i)), u ≠ v ∧ u.val < 2 ∧ v.val < 2 ∧
    p = (portBlock S i u,portBlock S i v)}

end WernQuartets
