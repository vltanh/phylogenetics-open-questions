module
public import WernQuartets.Rules
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

def quad {n : ℕ} (a b c d : Fin n) (h : Apart a b c d) : Quartet n :=
  ⟨![a,b,c,d],by
    unfold Apart at h
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)⟩

lemma apart_quartet {n : ℕ} (q : Quartet n) : Apart (q 0) (q 1) (q 2) (q 3) :=
  ⟨q.injective.ne (by decide),q.injective.ne (by decide),q.injective.ne (by decide),
    q.injective.ne (by decide),q.injective.ne (by decide),q.injective.ne (by decide)⟩

lemma resolve_mem {n : ℕ} (Q : Profile n) (q : Quartet n) :
    resolve Q (q 0) (q 1) (q 2) (q 3) ↔ q ∈ Q := by
  constructor
  · rintro ⟨u,hu,h0,h1,h2,h3⟩
    have e : u = q := by
      apply Function.Embedding.ext
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    exact e ▸ hu
  · exact fun h => ⟨q,h,rfl,rfl,rfl,rfl⟩

lemma resolve_quad {n : ℕ} (Q : Profile n) {a b c d : Fin n} (h : Apart a b c d) :
    resolve Q a b c d ↔ quad a b c d h ∈ Q :=
  resolve_mem Q (quad _ _ _ _ h)

lemma resolve_profile {n : ℕ} (R : Rule (Fin n)) {a b c d : Fin n} (h : Apart a b c d) :
    resolve (asProfile R) a b c d ↔ R a b c d :=
  resolve_quad (asProfile R) h

end WernQuartets
