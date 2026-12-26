module

public import TaxonSplits.Defs

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

def defect (T : Display n) (A : Finset (Split n)) : ℝ :=
  (∑ s ∈ A, T.deficit s) - 1 + ∏ s ∈ A, (1 - T.deficit s)

def productError {n z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ) : ℝ :=
  ((n-2).choose 2 : ℝ)/3 * (∑ k, w k * (2 * defect (tree k) (tree k).splits))

def IntervalSide (p : Fin n → ℕ) (s : Split n) : Prop :=
  ∀ a ∈ s.val, ∀ b ∈ s.val, ∀ x, p a ≤ p x → p x ≤ p b → x ∈ s.val

def Circular (w : Split n → ℝ) : Prop :=
  ∃ p : Fin n → ℕ, Function.Injective p ∧ (∀ x, x.val = 0 → p x = 0) ∧
    ∀ t, w t ≠ 0 → IntervalSide p t

def crossing (s : Split n) (i j : Fin n) : ℝ := if splitType s i j then 0 else 1

def paths (w : Split n → ℝ) (i j : Fin n) : ℝ :=
  ∑ t : Split n, w t * crossing t i j

def Represents (F : Distance n) (w : Split n → ℝ) (u : Fin n → ℝ) : Prop :=
  (∀ i, F i i = 0) ∧ ∀ i j, i ≠ j → F i j = u i + u j + paths w i j

def pendant {n z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ) (i : Fin n) : ℝ :=
  5 * ((n-2).choose 2 : ℝ)/6 +
    ∑ k, w k * ∑ s ∈ (tree k).splits, (tree k).deficit s * leafOffset s i

def CenteredApprox {n d : ℕ} (F : Distance n) (a : ℝ) (ρ : Fin d → ℝ)
    (u : Fin d → Fin n → ℝ) (L : ℝ) : Prop :=
  ∀ v : Fin n → ℝ, Centered v →
    |dot v (mul F v) - (a * dot v v + ∑ k, ρ k * (dot v (u k))^2)| ≤ L * dot v v

def proxy {n d : ℕ} (a : ℝ) (ρ : Fin d → ℝ) (u : Fin d → Fin n → ℝ) : Distance n :=
  fun i j => if i = j then 0 else -a - (∑ k, ρ k * (u k i - u k j)^2) / 2

def Recovers {n z : ℕ} (tree : Fin z → Display n) (obs : Distance n) (c : ℝ) : Prop :=
  ∀ s : Split n, (∃ t, IsIndex (D obs) s t ∧ c < t) ↔ ∃ k, s ∈ (tree k).splits

end TaxonSplitsProof
