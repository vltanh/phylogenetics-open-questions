module

public import SpectralRecovery.LayerData

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

/-- `lem:packing` Each chosen incoming multiplicity can be partitioned into the requested number of packets. -/
theorem packet_sizes (n m : ℕ) (hm : 0 < m) (h : 3*m ≤ n) :
    ∃ s : Fin m → ℕ, (∀ i, 3 ≤ s i) ∧ Nonempty (Fin n ≃ (Σ i, Fin (s i))) := by
  let a : Fin m := ⟨0,hm⟩
  let s (i : Fin m) := 3 + if i = a then n-3*m else 0
  refine ⟨s,fun i => Nat.le_add_right _ _,⟨Fintype.equivOfCardEq ?_⟩⟩
  simp [s,Fintype.card_sigma,sum_add_distrib]
  omega

/-- `lem:packing` Consecutive power windows in adjacent epochs leave room for every packet. -/
theorem adjacent_sizes (K d x y : ℕ) (hd : 0 < d) (hx : x < K) (hy : y < K) :
    3 ≤ 4^d*K+y ∧ 3*(4^d*K+y) ≤ 4^(d+1)*K+x ∧
    4^(d+1)*K+x ≤ (4^(d+1)+1)*K := by
  have hpow : 4 ≤ 4^d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) hd
  have aux := Nat.mul_le_mul_right K hpow
  rw [pow_succ,add_mul,one_mul,mul_right_comm (4^d) 4 K]
  omega

private lemma sort_nat {U : Type} [Fintype U] (f : U → ℕ) :
    ∃ _ : LinearOrder U, Monotone f := by
  let g (x : U) := toLex (f x, Fintype.equivFin U x)
  have inj : Function.Injective g := by
    intro a b e
    exact (Fintype.equivFin U).injective (congrArg (fun p => (ofLex p).2) e)
  let ord : LinearOrder U := LinearOrder.lift' g inj
  refine ⟨inferInstance,fun a b ab => ?_⟩
  have e : g a ≤ g b := ab
  rcases Prod.Lex.le_iff.mp e with h|h
  · exact le_of_lt h
  · exact le_of_eq h.1

variable {P E : Type} [Fintype P] [Fintype E]

private lemma ranked (x : P → E) (B : Batch P) :
    ∃ r : E ≃ Fin (Fintype.card E), Monotone (fun i =>
      ∑ p, if x p = r.symm i then B.size p else 0) := by
  let f (e : E) := ∑ p, if x p = e then B.size p else 0
  obtain ⟨ord,h⟩ := sort_nat f
  let e := Fintype.orderIsoFinOfCardEq E (rfl : Fintype.card E = _)
  exact ⟨e.symm.toEquiv,h.comp e.monotone⟩

/-- `lem:packing` Population groups can be ordered by initial load with prescribed first packets. -/
theorem packet_order (x : P → E) (a : E → P) (ha : ∀ e, x (a e) = e) (B : Batch P) :
    ∃ (_ : LinearOrder P) (r : E ≃ Fin (Fintype.card E)), B.Ordered (r ∘ x) (a ∘ r.symm) := by
  obtain ⟨r,hr⟩ := ranked x B
  let key (p : P) := 2*(r (x p)).val + if p = a (x p) then 0 else 1
  obtain ⟨ord,hord⟩ := sort_nat key
  have first (p : P) : a (x p) ≤ p := by
    by_contra! h
    have := hord h.le
    simp [key,ha,h.ne] at this
  refine ⟨ord,r,by simp [ha],?_,by simpa using first,?_⟩
  · intro p q hp
    have := hord hp
    change (r (x p)).val ≤ (r (x q)).val
    unfold key at this
    split_ifs at this <;> omega
  have eq (b : Fin (Fintype.card E)) : B.load (r ∘ x) ((a ∘ r.symm) b) =
      ∑ p, if x p = r.symm b then B.size p else 0 := by
    refine sum_congr rfl fun p _ => ?_
    have e : r (x p) = b ↔ x p = r.symm b := r.eq_symm_apply.symm
    simp only [Function.comp_apply,ha,Equiv.apply_symm_apply,e]
    by_cases h : x p = r.symm b
    · have le : a (r.symm b) ≤ p := h ▸ first p
      simp [Batch.left, h,le.not_gt]
    · simp [h]
  simpa only [eq] using hr

end
end SpectralRecovery.Packets
