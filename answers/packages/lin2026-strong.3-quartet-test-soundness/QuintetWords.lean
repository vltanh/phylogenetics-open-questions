import Mathlib

namespace QuartetSoundness.Cyclic
open Finset
set_option autoImplicit false
abbrev Word := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- The four subsets and five subsets are stored in increasing taxon order. -/
@[ext] structure Four (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  ab : a < b
  bc : b < c
  cd : c < d
  deriving DecidableEq, Fintype

@[ext] structure Five (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  e : Fin n
  ab : a < b
  bc : b < c
  cd : c < d
  de : d < e
  deriving DecidableEq, Fintype

abbrev System (n : ℕ) := Four n → Fin 3
def d0 {n : ℕ} (z : Five n) : Four n := ⟨z.b,z.c,z.d,z.e,z.bc,z.cd,z.de⟩
def d1 {n : ℕ} (z : Five n) : Four n := ⟨z.a,z.c,z.d,z.e,z.ab.trans z.bc,z.cd,z.de⟩
def d2 {n : ℕ} (z : Five n) : Four n := ⟨z.a,z.b,z.d,z.e,z.ab,z.bc.trans z.cd,z.de⟩
def d3 {n : ℕ} (z : Five n) : Four n := ⟨z.a,z.b,z.c,z.e,z.ab,z.bc,z.cd.trans z.de⟩
def d4 {n : ℕ} (z : Five n) : Four n := ⟨z.a,z.b,z.c,z.d,z.ab,z.bc,z.cd⟩
def restriction {n : ℕ} (Q : System n) (z : Five n) : Word :=
  (Q (d0 z),Q (d1 z),Q (d2 z),Q (d3 z),Q (d4 z))

/-- A digit identifies the partner of the smallest taxon among the other three
in increasing order. These are the fifteen possible five-taxon tree words. -/
def words : List Word := [
 (0,0,0,0,0), (0,0,0,1,1), (0,0,0,2,2), (0,1,1,2,2), (0,2,2,2,2),
 (1,0,2,1,1), (1,1,0,0,0), (1,1,1,0,2), (1,1,2,0,1), (1,2,2,2,1),
 (2,0,1,1,1), (2,1,1,1,2), (2,2,0,0,0), (2,2,1,1,0), (2,2,2,2,0)]

def TreeLike {n : ℕ} (Q : System n) : Prop := ∀ z, restriction Q z ∈ words

def ordered (n : ℕ) : System n := fun _ => 0
theorem ordered_treeLike (n : ℕ) : TreeLike (ordered n) := fun _ => by
  change (0,0,0,0,0) ∈ words
  decide


end QuartetSoundness.Cyclic
