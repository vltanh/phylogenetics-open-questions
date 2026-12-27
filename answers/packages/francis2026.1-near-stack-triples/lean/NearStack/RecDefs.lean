module

public import NearStack.Defs

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

abbrev R (A : Finset Arc) := ReflTransGen (rel A)

def Cl (A : Finset Arc) (x y z : ℤ) :=
  ∃ v, R A v x ∧ R A v y ∧ ¬ R A v z

def Pair (N : Network) (x y z : ℤ) :=
  ∃ A, N.Switching A ∧ Cl A x y z

structure Four (N : Network) (a c y u : ℤ) : Prop where
  left : a ∈ N.leaves
  right : c ∈ N.leaves
  first : y ∈ N.leaves
  last : u ∈ N.leaves
  ne : a ≠ c
  acy : ¬ Pair N a c y
  acu : ¬ Pair N a c u
  yua : ¬ Pair N y u a
  yuc : ¬ Pair N y u c

structure Test (N : Network) (a b : ℤ) (W : Finset ℤ) (c : ℤ) : Prop where
  ne : a ≠ b
  left : a ∈ N.leaves
  right : b ∈ N.leaves
  chosen : c ∈ W
  inside : ∀ c ∈ W, c ∈ N.leaves ∧ c ≠ a ∧ c ≠ b
  all : ∀ y ∈ N.leaves, y ≠ a → y ≠ b → Pair N a b y
  other : ∀ c ∈ W, ∀ y ∈ N.leaves, y ∉ W → y ≠ b → Pair N b c y
  forbid : ∀ c ∈ W, ¬ Pair N a c b
  exclude : ∀ c ∈ W, ∀ w ∈ W, ¬ Pair N b c w
  outA : ∀ x ∈ N.leaves, ∀ y ∈ N.leaves, x ≠ b → y ≠ b →
    Pair N x y a → Pair N x y b
  outC : ∀ x ∈ N.leaves, ∀ y ∈ N.leaves, x ≠ b → y ≠ b →
    Pair N x y c → Pair N x y b
  moveA : ∀ x ∈ N.leaves, ∀ y ∈ N.leaves, x ≠ b → y ≠ b →
    Pair N a x y → Pair N b x y
  moveC : ∀ x ∈ N.leaves, ∀ y ∈ N.leaves, x ≠ b → y ≠ b →
    Pair N c x y → Pair N b x y ∨ ∃ w ∈ W, Pair N c x w
  pullA : ∀ x ∈ N.leaves, x ≠ b → Pair N b x c → Pair N a x b
  pullC : ∀ x ∈ N.leaves, x ≠ b → Pair N b x a → Pair N c x b

def Possible (N : Network) (a b y : ℤ) :=
  y ∈ N.leaves ∧ y ≠ a ∧ y ≠ b ∧ ¬ Pair N a y b

noncomputable def candidates (N : Network) (a b : ℤ) : Finset ℤ := by
  classical
  exact N.leaves.filter fun c =>
    Possible N a b c ∧ ∀ x, Possible N a b x → ¬ Pair N b x c

noncomputable def pick (W : Finset ℤ) : ℤ :=
  if h : W.Nonempty then W.min' h else 0

def Accepts (N : Network) (a b : ℤ) :=
  let W := candidates N a b
  Test N a b W (pick W)

end Recognition
end NearStackProof
