module

public import FixedTierMixing.Recover

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

lemma rigid (σ : Equiv.Perm ℕ) (root : σ 0 = 0) (labels : ∀ i, σ (2*i+1) = 2*i+1)
    {k : ℕ} (x y : Word k) (eq : rename σ (encode k x) = encode k y) :
    x = y ∧ ∀ v ≤ 2*k+1, σ v = v := by
  induction k with
  | zero =>
    refine ⟨by funext i; exact Fin.elim0 i,?_⟩
    intro v hv
    have h : v = 0 ∨ v = 1 := by omega
    rcases h with rfl|rfl
    · exact root
    exact labels 0
  | succ k ih =>
    have leaf : σ (2*k+3) = 2*k+3 := by
      rw [show 2*k+3 = 2*(k+1)+1 by omega]
      exact labels _
    obtain ⟨split,choice,base⟩ := recover_last σ x y leaf eq
    obtain ⟨prefixEq,fixed⟩ := ih _ _ base
    rw [fixed (target x) ((mem_roster k _).mp (target_ok x)).2] at choice
    constructor
    · funext j
      induction j using Fin.lastCases with
      | last =>
        apply Fin.ext
        exact Nat.succ.inj choice
      | cast i => exact congrFun prefixEq i
    intro v hv
    rcases show v ≤ 2*k+1 ∨ v = 2*k+2 ∨ v = 2*k+3 by omega with h|rfl|rfl
    · exact fixed _ h
    · exact split
    · exact leaf

/-- `lem:word` -/
theorem code_unique (k : ℕ) (x y : Word k)
    (iso : LabelledIso (encode k x) (encode k y)) : x = y := by
  obtain ⟨σ,h,l,e⟩ := iso
  exact (rigid σ h l x y e).1

/-- `lem:word` -/
theorem tree_embedding {V : Type*} [Fintype V] (N : V → Finset V)
    (k : ℕ) (J : ArcBag → V)
    (action : TailAction N (roster k) (branches k) J)
    (reflects : ∀ A B, TreeOn (roster k) (branches k) A →
      TreeOn (roster k) (branches k) B → J A = J B → LabelledIso A B) :
    Embedding3 N (J ∘ encode k) := by
  refine ⟨?_,code_path N k J action⟩
  intro x y e
  exact code_unique k x y (reflects _ _ (encoded_tree k x) (encoded_tree k y) e)

end FixedTierMixing.Proof
