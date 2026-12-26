import Mathlib

/-!
Definitions for exact sparse likelihoods of single-origin insertion characters.
The algebra is over an arbitrary commutative semiring; probability models use ℝ,
and the independent executable checks use ℚ. No conclusion is a structure field.
-/
namespace SparseInsertion

abbrev Vec (R : Type*) (d : ℕ) := Fin d → R
abbrev Transfer (R : Type*) [CommSemiring R] (d : ℕ) := Vec R d →ₗ[R] Vec R d
abbrev Source (R : Type*) [CommSemiring R] (d : ℕ) := Vec R d →ₗ[R] R

variable {R : Type*} [CommSemiring R] {d : ℕ}

def diagonal (h : Vec R d) : Transfer R d where
  toFun x := h * x
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp [smul_eq_mul, mul_left_comm]

structure Summary (R : Type*) (d : ℕ) where
  empty : Bool
  vector : Vec R d
  intensity : R

def mergeSummary (b : Source R d) (kl : Transfer R d) (dl : Vec R d)
    (l : Summary R d) (kr : Transfer R d) (dr : Vec R d)
    (r : Summary R d) : Summary R d :=
  let x := kl l.vector + if l.empty then dl else 0
  let y := kr r.vector + if r.empty then dr else 0
  ⟨l.empty && r.empty, x * y,
    b (x * y) + (if r.empty then l.intensity else 0) +
      (if l.empty then r.intensity else 0)⟩

inductive Tree (R : Type*) [CommSemiring R] (d : ℕ) where
  | leaf (birth : Source R d) (observation : Option (Vec R d))
  | fork (birth : Source R d) (kl : Transfer R d) (dl : Vec R d)
      (left : Tree R d) (kr : Transfer R d) (dr : Vec R d) (right : Tree R d)

def Tree.eval : Tree R d → Summary R d
  | .leaf _ none => ⟨true, 0, 0⟩
  | .leaf b (some x) => ⟨false, x, b x⟩
  | .fork b kl dl l kr dr r => mergeSummary b kl dl l.eval kr dr r.eval

def Tree.support : Tree R d → ℕ
  | .leaf _ none => 0
  | .leaf _ (some _) => 1
  | .fork _ _ _ l _ _ r => l.support + r.support

inductive Skeleton (R : Type*) [CommSemiring R] (d : ℕ) where
  | tip (observation : Vec R d)
  | fork (kl : Transfer R d) (left : Skeleton R d)
      (kr : Transfer R d) (right : Skeleton R d)

def Skeleton.eval : Skeleton R d → Vec R d
  | .tip x => x
  | .fork kl l kr r => kl l.eval * kr r.eval

def Skeleton.tips : Skeleton R d → ℕ
  | .tip _ => 1
  | .fork _ l _ r => l.tips + r.tips

def Skeleton.nodes : Skeleton R d → ℕ
  | .tip _ => 1
  | .fork _ l _ r => 1 + l.nodes + r.nodes

structure Packed (R : Type*) [CommSemiring R] (d : ℕ) where
  transport : Transfer R d
  source : Source R d
  shape : Skeleton R d

inductive Result (R : Type*) [CommSemiring R] (d : ℕ) where
  | vacant (gapVector : Vec R d) (invisibleIntensity : R)
  | active (packed : Packed R d)

def Result.eval : Result R d → Summary R d
  | .vacant x a => ⟨true, x, a⟩
  | .active p => ⟨false, p.transport p.shape.eval, p.source p.shape.eval⟩

def Result.tips : Result R d → ℕ
  | .vacant _ _ => 0
  | .active p => p.shape.tips

def Result.nodes : Result R d → ℕ
  | .vacant _ _ => 0
  | .active p => p.shape.nodes

/- The only contractions: all-gap pruning, unary-path composition, and a
   genuine fork when both sides contain observed residues. -/
def compileNode (b : Source R d) (kl : Transfer R d) (dl : Vec R d)
    (l : Result R d) (kr : Transfer R d) (dr : Vec R d)
    (r : Result R d) : Result R d :=
  match l, r with
  | .vacant x a, .vacant y c =>
      let f := (kl x + dl) * (kr y + dr)
      .vacant f (b f + a + c)
  | .active p, .vacant y _ =>
      let m := (diagonal (kr y + dr)).comp (kl.comp p.transport)
      .active ⟨m, p.source + b.comp m, p.shape⟩
  | .vacant x _, .active p =>
      let m := (diagonal (kl x + dl)).comp (kr.comp p.transport)
      .active ⟨m, p.source + b.comp m, p.shape⟩
  | .active p, .active q =>
      .active ⟨LinearMap.id, b,
        .fork (kl.comp p.transport) p.shape (kr.comp q.transport) q.shape⟩

def Tree.compile : Tree R d → Result R d
  | .leaf _ none => .vacant 0 0
  | .leaf b (some x) => .active ⟨LinearMap.id, b, .tip x⟩
  | .fork b kl dl l kr dr r => compileNode b kl dl l.compile kr dr r.compile

def pathTransfer : List (Transfer R d) → Transfer R d
  | [] => LinearMap.id
  | m :: rest => m.comp (pathTransfer rest)

def pathApply : List (Transfer R d) → Vec R d → Vec R d
  | [], x => x
  | m :: rest, x => m (pathApply rest x)

def pushSource (birth ancestor : Source R d) (m : Transfer R d) : Source R d :=
  birth + ancestor.comp m

def sourcePath : Source R d → List (Source R d × Transfer R d) → Source R d
  | a, [] => a
  | a, (b, m) :: rest => sourcePath (pushSource b a m) rest

def pathBirths : List (Source R d × Transfer R d) → Vec R d → R
  | [], _ => 0
  | (b, _) :: rest, x => b (pathApply (rest.map Prod.snd) x) + pathBirths rest x

/-- One possible precomputed path chunk for each inspected binary digit. -/
def selectedChunks : List (Bool × List (Transfer R d)) → List (List (Transfer R d))
  | [] => []
  | (false, _) :: rest => selectedChunks rest
  | (true, chunk) :: rest => chunk :: selectedChunks rest

end SparseInsertion
