module

public import LeafBudget.Defs

@[expose] public section
namespace LeafBudget
noncomputable section
attribute [local instance] Classical.propDecidable
open Finset

abbrev Labels := Finset ℕ
abbrev Family := Finset Labels

/-- Hierarchies padded by the empty set include the empty tree. -/
structure Full (S : Labels) (H : Family) : Prop where
  nil : ∅ ∈ H
  root : S ∈ H
  leaves : ∀ x ∈ S, {x} ∈ H
  sub : ∀ X ∈ H, X ⊆ S
  nest : Laminar H

def trace (H : Family) (C : Labels) : Family :=
  H.image (fun X => X ∩ C)

def Highest (H : Family) (C X : Labels) : Prop :=
  ∀ Y ∈ H, Y ∩ C = X ∩ C → Y ⊆ X

def Lowest (H : Family) (C X : Labels) : Prop :=
  ∀ Y ∈ H, Y ∩ C = X ∩ C → X ⊆ Y

structure Paired (H K : Family) (C A B : Labels) : Prop where
  left : A ∈ H
  right : B ∈ K
  overlap : A ∩ C = B ∩ C
  free : A ∩ C = ∅ → A = ∅ ∨ B = ∅
  align : (A ∩ C).Nonempty → Highest H C A ∨ Lowest K C B

def splice (H K : Family) (C : Labels) : Family :=
  ((H ×ˢ K).filter fun p => Paired H K C p.1 p.2).image fun p => p.1 ∪ p.2

abbrev Objective := Labels → Family → ℚ

def Row (U J : Labels) (f : Objective) (A : Labels) (G : Family) (n : ℕ) (q : ℚ) : Prop :=
  ∃ S ⊆ U, ∃ H, Full S H ∧ S ∩ J = A ∧ trace H A = G ∧ S.card = n ∧ q ≤ f S H

def combine (U V : Labels) (f g : Objective) : Objective :=
  fun S H => f (S ∩ U) (trace H (S ∩ U)) + g (S ∩ V) (trace H (S ∩ V))

def supported {ι : Type*} (I : Finset ι) (t : ι → Triplet) (U : Labels) : Prop :=
  ∀ i ∈ I, support (t i) ⊆ U

abbrev Table := Labels → Family → ℕ → ℚ → Prop

def start (U : Labels) (f : Objective) : Table :=
  fun A G n q => A ⊆ U ∧ Full A G ∧ A.card = n ∧ q ≤ f A G

def project (C : Labels) (T : Table) : Table :=
  fun A G n q => ∃ D K, T D K n q ∧ D ∩ C = A ∧ trace K A = G

def attachTable (D : Labels) (L M : Table) : Table :=
  fun A G n q => ∃ i j l r, n + (A ∩ D).card = i + j ∧ q ≤ l + r ∧
    L (A ∩ D) (trace G (A ∩ D)) i l ∧ M A G j r

/-- The indices give the covered labels, exposed bag, scored observations and table. -/
inductive Plan {ι : Type*} [DecidableEq ι] (t : ι → Triplet) (w : ι → ℚ) :
    Labels → Labels → Finset ι → Table → Prop
  | atom {U : Labels} {I : Finset ι} (hi : supported I t U) :
      Plan t w U U I (start U (score I t w))
  | hide {U B C : Labels} {I : Finset ι} {L : Table}
      (child : Plan t w U B I L) (a : C ⊆ B) : Plan t w U C I (project C L)
  | attach {U V B : Labels} {I J : Finset ι} {L M : Table}
      (left : Plan t w U (U ∩ V) I L) (right : Plan t w V B J M)
      (share : U ∩ V ⊆ B) (disj : Disjoint I J) :
      Plan t w (U ∪ V) B (I ∪ J) (attachTable (U ∩ V) L M)

def fork (A B : Labels) (H K : Family) := insert (A ∪ B) (H ∪ K)

def Cross (A B : Labels) (u : Triplet) : Prop :=
  support u ⊆ A ∪ B ∧ ¬ support u ⊆ A ∧ ¬ support u ⊆ B ∧
    ((u.left ∈ A ∧ u.right ∈ A) ∨ (u.left ∈ B ∧ u.right ∈ B))

def cutWeight {ι : Type*} (I : Finset ι) (t : ι → Triplet) (w : ι → ℚ) (A B : Labels) : ℚ :=
  ∑ i ∈ I, if Cross A B (t i) then w i else 0

def reachable {ι : Type*} (I : Finset ι) (t : ι → Triplet) (w : ι → ℚ)
    (S : Labels) (q : ℚ) : Prop :=
  ∃ H, TreeOn S H ∧ q ≤ score I t w S H

def firstWeight {ι : Type*} (I : Finset ι) (t : ι → Triplet) (w : ι → ℚ)
    (S : Labels) (x : ℕ) : ℚ :=
  ∑ i ∈ I, if support (t i) ⊆ S ∧ (t i).out = x then w i else 0

def credit {ι : Type*} (I : Finset ι) (t : ι → Triplet) (w : ι → ℚ)
    (S : Labels) (x : ℕ) :=
  3 * firstWeight I t w S x - (mass I t w S - mass I t w (S.erase x))

inductive Comb : Labels → Family → Prop
  | endLeaf (x : ℕ) : Comb {x} {{x}}
  | step {S : Labels} {H : Family} (x : ℕ) (fresh : x ∉ S) (tail : Comb S H) :
      Comb ({x} ∪ S) (fork {x} S {{x}} H)

end
end LeafBudget
