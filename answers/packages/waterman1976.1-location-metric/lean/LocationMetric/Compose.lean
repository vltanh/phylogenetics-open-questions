module
public import LocationMetric.Cancel
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open Finset
open scoped ENNReal NNReal

variable {α : Type} [DecidableEq α]

namespace Join

variable {d : Prices α} {f s : Spacing} {k : ℕ} {x z : List α}

def fee (d : Prices α) (s : Spacing) (k : ℕ) (a b : Option α) : ℝ≥0 :=
  d a b + if a = b then 0 else s k

theorem parent (price : PriceMetric d) (lower : f ≤ s) (m : Monotone s)
    (k : ℕ) (a b : Option α) (A : List (Column α)) :
    fee d s k a b + staged d f f 0 A ≤ staged d f s k (emit a b A) := by
  by_cases eq : a = b
  · subst b
    simp only [fee,ite_true,(price.1 a a).mpr rfl,zero_add]
    cases a with
    | none => exact current d lower m k A
    | some a => simpa [emit,staged] using current d lower m (k+1) A
  · have live : ¬(a = none ∧ b = none) := fun e => eq (e.1.trans e.2.symm)
    simp [fee,eq,emit,live,staged]

theorem event (price : PriceMetric d) (lower : f ≤ s) (m : Monotone s)
    (hs : ∀ j, s j ≤ s 0 + f j) (safe : Safe d f s)
    (a b c : Option α) (change : ¬(a = b ∧ b = c))
    {value : ℝ≥0} (rest : Budget d f f 0 x z value) (k : ℕ) :
    Budget d f s k (put a x) (put c z) (fee d s k a b + fee d s k b c + value) := by
  by_cases equal : a = c
  · subst c
    have ne : a ≠ b := fun e => change ⟨e,e.symm⟩
    simp only [fee,ne,Ne.symm ne,ite_false]
    exact (cancel price m hs safe a b ne rest k).raise
      (add_le_add (add_le_add le_rfl
        (add_le_add le_rfl ((lower 0).trans (m (Nat.zero_le k))))) le_rfl)
  · obtain ⟨A,ok,le⟩ := rest.done
    have valid : (a,c) ≠ (none,none) := by
      rintro he
      simp only [Prod.mk.injEq] at he
      exact equal (he.1.trans he.2.symm)
    refine ⟨_,cons_ok ok a c valid,.inl ?_⟩
    simp only [staged,equal,ite_false]
    apply add_le_add _ le
    unfold fee
    rw [add_add_add_comm]
    apply add_le_add (price.2.2 _ _ _)
    by_cases ab : a = b
    · have bc : b ≠ c := fun e => change ⟨ab,e⟩
      simp [ab,bc]
    · simp [ab]

theorem compose (price : PriceMetric d) (mon : Monotone f) {A B : List (Column α)}
    (glued : Weave A B) (s : Spacing) (lower : f ≤ s) (m : Monotone s)
    (hs : ∀ j, s j ≤ s 0 + f j) (safe : Safe d f s) (k : ℕ) :
    Budget d f s k (A.filterMap Prod.fst) (B.filterMap Prod.snd)
      (staged d f s k A + staged d f s k B) := by
  induction glued generalizing s k with
  | empty => exact ⟨[],by simp [IsAlignment],.inl (by simp [staged])⟩
  | @step a b c A B live _ ih =>
    rw [(sides a b A).1,(sides b c B).2]
    by_cases eq : a = b ∧ b = c
    · obtain ⟨rfl,rfl⟩ := eq
      cases a with
      | none => simp at live
      | some a =>
        simpa [emit,put,staged] using
          (ih s lower m hs safe (k+1)).matching a
    · have sf : Safe d f f := by
        rcases safe with ⟨_,sub⟩|unif
        · exact .inl ⟨rfl,sub⟩
        · exact .inr unif
      have tick (j : ℕ) : f j ≤ f 0 + f j := le_add_left le_rfl
      have tail := ih f le_rfl mon tick sf 0
      have p := add_le_add (parent price lower m k a b A) (parent price lower m k b c B)
      rw [add_add_add_comm] at p
      exact (event price lower m hs safe a b c eq tail k).raise p

end Join

end LocationMetric
