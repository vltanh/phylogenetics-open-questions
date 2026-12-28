module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Image
@[expose] public noncomputable section
namespace RFOrder
open Finset Relation
open scoped Classical

structure Net (V L : Type) where
  arc : V → V → Prop
  tip : L → V
  proper : ∀ a b, arc a b → a ≠ b
  anti : ∀ a b, ReflTransGen arc a b → ReflTransGen arc b a → a = b
  terminal : ∀ i b, ReflTransGen arc (tip i) b → tip i = b

variable {V W L : Type}

def reach (G : Net V L) := ReflTransGen G.arc

def cover (G : Net V L) (x y : V) : Prop :=
  reach G x y ∧ x ≠ y ∧ ∀ z, reach G x z → reach G z y → x = z ∨ z = y

def extra (G : Net V L) (x y : V) := G.arc x y ∧ ¬cover G x y

def token (G : Net V L) (x : V) : Prop :=
  (∃! y, cover G x y) ∧ ∀ u v, cover G u x → cover G v x → u = v

def reduced (G : Net V L) : Prop :=
  ∀ x, (∃! y, G.arc x y) → (∀ u v, G.arc u x → G.arc v x → u = v) → False

structure Rule (G : Net V L) (m : V → Prop) : Prop where
  ends : ∀ x y, extra G x y → m x ∧ m y
  nearest : ∀ x y, extra G x y → ∀ z, m z → reach G z y → z ≠ y → reach G z x
  stop : ∀ x y z, extra G x y → extra G y z → False

def completeMarks (G : Net V L) (m : V → Prop) : Prop :=
  ∀ x, m x → (∃ y, extra G x y) ∨ (∃ y, extra G y x)

def sameOrder (G : Net V L) (H : Net W L) (e : V ≃ W) :=
  ∀ x y, reach G x y ↔ reach H (e x) (e y)

def Iso (G : Net V L) (H : Net W L) :=
  ∃ e : V ≃ W, (∀ i, e (G.tip i) = H.tip i) ∧ ∀ x y, G.arc x y ↔ H.arc (e x) (e y)

def size [Fintype V] (G : Net V L) (x : V) :=
  (univ.filter fun z => reach G x z).card

def hybrid (G : Net V L) (x : V) : Prop :=
  ∃ a b, G.arc a x ∧ G.arc b x ∧ a ≠ b

def treeChild (G : Net V L) : Prop :=
  ∀ x, (∃ i, G.tip i = x) ∨ ∃ y, G.arc x y ∧ ¬ hybrid G y

def timeLaw (G : Net V L) (time : V → ℕ) : Prop :=
  ∀ x y, G.arc x y → (hybrid G y → time x = time y) ∧ (¬hybrid G y → time x < time y)

def noStack (G : Net V L) : Prop :=
  ∀ x y, G.arc x y → hybrid G x → hybrid G y → False

def cap (G : Net V L) (d : ℕ) : Prop :=
  ∀ x, hybrid G x → ∀ s : Finset V, (∀ y ∈ s, G.arc x y) → s.card ≤ d

def twoParents (G : Net V L) : Prop :=
  ∀ x, hybrid G x → ∃ a b, a ≠ b ∧ ∀ z, G.arc z x ↔ z = a ∨ z = b

def rooted (G : Net V L) : Prop :=
  ∃ r, ∀ v, reach G r v

def family (G : Net V L) (d : ℕ) : Prop :=
  rooted G ∧ Function.Injective G.tip ∧ reduced G ∧ treeChild G ∧
  (∃ t, timeLaw G t) ∧ cap G d

variable [Fintype L]

def cl (G : Net V L) (x : V) : Finset L :=
  univ.filter fun i => reach G x (G.tip i)

def PCC (G : Net V L) : Prop :=
  ∀ x y, cl G y ⊆ cl G x → reach G x y ∨ reach G y x

def fiber [Fintype V] (G : Net V L) (c : Finset L) :=
  univ.filter fun x => cl G x = c

def below [Fintype V] (G : Net V L) (x : V) :=
  (fiber G (cl G x)).filter fun z => reach G x z ∧ x ≠ z

def rank [Fintype V] (G : Net V L) (x : V) := (below G x).card

def code [Fintype V] (G : Net V L) (x : V) := (cl G x, rank G x)

def gap (x y : ℕ) := x - y + (y - x)

def twice [Fintype V] [Fintype W] (G : Net V L) (H : Net W L) :=
  ∑ c : Finset L, gap (fiber G c).card (fiber H c).card

end RFOrder
