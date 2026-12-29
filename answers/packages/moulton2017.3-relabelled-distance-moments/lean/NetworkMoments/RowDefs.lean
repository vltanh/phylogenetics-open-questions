module

public import NetworkMoments.Defs

@[expose] public section

namespace NetworkMoments
open Finset
noncomputable section

section Rows
variable {α κ τ ι ι' : Type*}

abbrev Row (α κ τ : Type*) := τ × (α → κ)

def joint (A : ι → Row α κ τ) (x : ι × ι) : Row α (κ × κ) (τ × τ) :=
  (((A x.1).1, (A x.2).1), fun a => ((A x.1).2 a, (A x.2).2 a))

variable [Fintype α] [DecidableEq κ] [DecidableEq τ]

def hit (p q : Row α κ τ) (e : Equiv.Perm α) : ℚ :=
  if p.1 = q.1 ∧ ∀ a, p.2 (e a) = q.2 a then 1 else 0

def tally (s : Finset ι) (t : Finset ι') (A : ι → Row α κ τ)
    (B : ι' → Row α κ τ) (e : Equiv.Perm α) : ℚ :=
  ∑ x ∈ s, ∑ y ∈ t, hit (A x) (B y) e

def rowKey (A : ι → Row α κ τ) (x : ι) : τ × (κ → ℕ) :=
  ((A x).1, colourProfile (A x).2)

variable [Fintype κ]

def contract (s : Finset ι) (t : Finset ι') (A : ι → Row α κ τ)
    (B : ι' → Row α κ τ) : ℚ :=
  ∑ k ∈ s.image (rowKey A),
    (histogram s (rowKey A) k : ℚ) * histogram t (rowKey B) k *
      profileWeight (Fintype.card α) k.2

def jointContract (s : Finset ι) (t : Finset ι') (A : ι → Row α κ τ)
    (B : ι' → Row α κ τ) : ℚ :=
  contract (s ×ˢ s) (t ×ˢ t) (joint A) (joint B)

end Rows

section Restrictions
variable {α I τ : Type*} [Fintype I] [DecidableEq α]

def coincidence (z : (I → α) × (I → α)) : Finset (I × I) :=
  univ.filter fun p => z.1 p.1 = z.2 p.2

def leftAxis (P : Finset (I × I)) (x : I → α) (p : P) := x p.val.1
def rightAxis (P : Finset (I × I)) (x : I → α) (p : P) := x p.val.2

def marks (u : I → α) (a : α) : Finset I := univ.filter (fun i => u i = a)

def displayRow (A : (I → α) → τ) (u : I → α) : Row α (Finset I) τ :=
  (A u, marks u)

variable [Fintype α] [DecidableEq τ]

/-- One ordered representative per queried subset. Each unequal restriction contributes two. -/
def localDistance (s : Finset (I → α)) (A B : (I → α) → τ) (e : Equiv.Perm α) : ℚ :=
  ∑ u ∈ s, if A u = B (e.symm ∘ u) then 0 else 2

end Restrictions

section Laws
variable {S Ω : Type*} [Fintype S] [Fintype Ω]

def mixedMean (p : S → ℚ) (f : S → Ω → ℚ) : ℚ := ∑ i, p i * average (f i)

def mixedVariance (p : S → ℚ) (f : S → Ω → ℚ) : ℚ :=
  ∑ i, p i * average (fun w => (f i w - mixedMean p f)^2)

end Laws
end
end NetworkMoments
