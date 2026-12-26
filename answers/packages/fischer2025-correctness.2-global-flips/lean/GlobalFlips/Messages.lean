module
public import GlobalFlips.Model
@[expose] public noncomputable section
namespace GlobalFlips

abbrev Msg := Fin 3

def joinMsg (a b : Msg) : Msg :=
  if a = 2 then b else if b = 2 ∨ a = b then a else 2

def conflict (a b : Msg) : ℕ := if a ≠ 2 ∧ b ≠ 2 ∧ a ≠ b then 1 else 0

def atEdge (p q a b c : Msg) : ℕ :=
  if a = p ∧ joinMsg b c = q then 1 else 0

def incident (p q a b c : Msg) : ℕ :=
  atEdge p q a b c + atEdge p q b c a + atEdge p q c a b

def freq (p a b c : Msg) : ℕ :=
  (if a = p then 1 else 0) + (if b = p then 1 else 0) + (if c = p then 1 else 0)

def classB (p a b c : Msg) : ℕ :=
  if freq p a b c = 2 ∧ freq 2 a b c = 1 then 1 else 0

def classC (p a b c : Msg) : ℕ :=
  if freq p a b c = 2 ∧ freq 2 a b c = 0 then 1 else 0

def classD (a b c : Msg) : ℕ :=
  if freq 0 a b c = 1 ∧ freq 1 a b c = 1 then 1 else 0

def classE (p a b c : Msg) : ℕ :=
  if freq p a b c = 1 ∧ freq 2 a b c = 2 then 1 else 0

def combine (z : ℤ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1*v.1 + u.1*v.2 + u.2*v.1, u.2*v.2 + 2*z*u.1*v.1)

def compatible {n : ℕ} (p q : Fin n → Bool) : Prop :=
  ∃ a b, ∀ i, p i ≠ a ∨ q i ≠ b

def swapAt {n : ℕ} (p : Fin n → Bool) (i k : Fin n) := if k = i then !(p k) else p k

def large {n : ℕ} (p : Fin n → Bool) : Prop :=
  ∀ a, ∃ i j, i ≠ j ∧ p i = a ∧ p j = a

def weight {n : ℕ} (p : Fin n → Bool) : ℤ :=
  ∑ i, if p i then (1:ℤ) else 0

end GlobalFlips
