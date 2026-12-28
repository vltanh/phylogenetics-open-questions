module

public import MasnHardness.Groups
public import MasnHardness.Code
public import MasnHardness.GraftLaws

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ} {M : Finset (Triple q)}

def ticket (q t : ℕ) : Token q t → ℕ :=
  Fin.val ∘ Fintype.equivFin (Token q t)

lemma ticket_inj (q t : ℕ) : Function.Injective (ticket q t) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

def routing (hq : 0 < q) (h : DegreeThree M) (t : ℕ) : Instance :=
  (number (canonical (base h t) (base_sound h t)) _ (ticket_inj q t),
    number (board hq t) _ (ticket_inj q t))

def singletonInstance : Instance :=
  let T := number (canonical (.leaf (0 : ℕ)) trivial) id Function.injective_id
  (T,T)

def guardLength (M : Finset (Triple q)) := Offset M - (2*(q+1)+2)

def offsetBuild (q : ℕ) (M : Finset (Triple q)) :=
  if g : 0 < q ∧ DegreeThree M then routing g.1 g.2 (guardLength M) else singletonInstance

def compactBuild (q : ℕ) (M : Finset (Triple q)) :=
  if g : 0 < q ∧ DegreeThree M then routing g.1 g.2 (9*(q+1)-2) else singletonInstance

def Good (I : Instance) := IsInstance I ∧ forked I.1 ∧ forked I.2

def cost (I : Instance) := I.1.vertices.card + I.2.vertices.card

def points (I : Instance) := AgreementOpt I.1 I.2

def mergeLabel (x : ℕ × ℕ) := Nat.pair x.1 x.2

lemma merge_inj : Function.Injective mergeLabel := by
  intro x y h
  exact Prod.ext (Nat.pair_eq_pair.mp h).1 (Nat.pair_eq_pair.mp h).2

def compose (I J : Instance) : Instance :=
  (number (graft I.1 J.1) mergeLabel merge_inj,
    number (graft I.2 J.2) mergeLabel merge_inj)

/-- Index j represents the nonempty product with exponent j+1. -/
def power (I : Instance) : ℕ → Instance
  | 0 => I
  | n+1 => compose (power I n) I

def prediction (δ : ℚ) (q n : ℕ) : ℚ :=
  ((11 * (q+1) + q : ℕ) * (1-δ/23))^(n+1)

def separatedBuild (δ : ℚ) (n q : ℕ) (M : Finset (Triple q)) :=
  (power (compactBuild q M) n, prediction δ q n)

end
end MasnHardnessChallenge
