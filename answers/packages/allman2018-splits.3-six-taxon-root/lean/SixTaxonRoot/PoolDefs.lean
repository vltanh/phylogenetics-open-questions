module

public import SixTaxonRoot.Defs
public import SixTaxonRoot.SiteDefs

@[expose] public section

noncomputable section
namespace SixTaxonRoot

open Finset

/-- Six-bit masks of nontrivial splits. Either side represents a split. -/
abbrev Compatible (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a &&& b = 0 ∨ a &&& b = a ∨ a &&& b = b ∨ a ||| b = 63

def pairMask (i : Fin 3) : ℕ :=
  if i = 0 then 3 else if i = 1 then 12 else 48

def triples (i : Fin 3) : Finset ℕ :=
  if i = 0 then {13, 14} else if i = 1 then {7, 11} else {19, 35}

def acrossPairs (i : Fin 3) : Finset ℕ :=
  if i = 0 then {20, 24, 36, 40} else if i = 1 then {17, 18, 33, 34} else {5, 6, 9, 10}

def losses (i : Fin 3) : Finset ℕ := insert (pairMask i) (triples i)

/-- Mean of the linear score over within-cherry exchanges of taxa. -/
def pooledScore (S : Finset ℕ) (i : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * #((acrossPairs i) ∩ S) - #((losses i) ∩ S)

def presence (S : Finset ℕ) (a : ℕ) : ℝ := if a ∈ S then 1 else 0

/-- Population probabilities of the individual split masks. -/
def Marginals {A : Type} [Fintype A] (p : A → ℝ) (S : A → Finset ℕ) (d : SplitData) : Prop :=
  ∀ i,
    (avg p (fun a => presence (S a) (pairMask i)) = d.cherry i) ∧
    (∀ u ∈ triples i, avg p (fun a => presence (S a) u) = d.triple i) ∧
    (∀ u ∈ acrossPairs i, avg p (fun a => presence (S a) u) = d.across i)

def rootMiss {A : Type} {n : ℕ} (S : A → Finset ℕ) (root : Fin 3) (b : ℝ)
    (sample : Fin n → A) : Prop :=
  ∃ i, i ≠ root ∧
    estimate (fun a => pooledScore (S a) root) sample + b ≤ estimate (fun a => pooledScore (S a) i) sample

end SixTaxonRoot
