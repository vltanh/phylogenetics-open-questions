module

public import SparseMasn.Shortcut

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}


variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}


variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}


variable {t : State v → State w → ℕ}

theorem border_reads (cg : Closed G) (ch : Closed H)
    (agree : ∀ a c, Reaches G.Edge u a → Reaches H.Edge z c →
      Border B C a c → s a c = t a c) :
    shortcut G B H C s u z = shortcut G B H C t u z := by
  unfold shortcut
  apply congrArg₂ max
  · apply Finset.sup_congr rfl
    intro x hx
    have k := (mem_filter.mp hx).2
    exact agree _ _ k.down (.refl _) (.inl k.2)
  · apply congrArg₂ max
    · apply Finset.sup_congr rfl
      intro r hr
      have k := (mem_filter.mp hr).2
      exact agree _ _ (.refl _) k.down (.inr k.2)
    · apply Finset.sup_congr rfl
      intro p hp
      obtain ⟨i,j⟩ := mem_product.mp hp
      have f := (mem_filter.mp i).2
      have k := (mem_filter.mp j).2
      apply congrArg₂ Nat.add
      · apply Finset.sup_congr rfl
        intro a ha
        exact agree a _ ((mem_filter.mp ha).2.down cg) k.down (.inr k.2)
      · apply Finset.sup_congr rfl
        intro c hc
        exact agree _ c f.down ((mem_filter.mp hc).2.down ch) (.inl f.2)

theorem resolve_best (h : Best G H t) (cg : Closed G) (ch : Closed H)
    (lg : Linear G B) (lh : Linear H C)
    (agree : ∀ u z, Retain G B H C u z → s u z = t u z) :
    resolve G B H C s = t := by
  funext u z
  unfold resolve
  split
  · exact agree _ _ (by assumption)
  · rename_i k
    rw [border_reads (t := t) cg ch (fun a b _ _ p => agree a b (.inl p))]
    exact (shortcut_exact h cg ch lg lh (not_not.mp (fun j => k (.inr j)))).symm

theorem masked_consistent (vn : N.Valid) (ng : G.Represents N) (ch : Closed H)
    (lg : Linear G B) (lh : Linear H C) :
    Consistent G B H C (masked G B H C) := by
  have h := best_exists vn ng H
  have same : ∀ u z, Retain G B H C u z → masked G B H C u z = optimum G H u z :=
    fun _ _ k => ite_eq_left k
  intro u z k
  rw [same _ _ k,resolve_best h ng.closed ch lg lh same]
  exact h.fixed ng.closed ch u z

theorem dependency (vn : N.Valid) (ng : G.Represents N) (p : Reaches G.Edge u a)
    (ne : u ≠ a) : #(N.descendants a.1) < #(N.descendants u.1) := by
  obtain ⟨x,e,k⟩ := p.first.resolve_left ne
  have below : N.Below x.1 a.1 := k.map Prod.fst (fun t => ng.2.2.2.1 _ _ t)
  exact lt_of_le_of_lt (card_le_card (fun _ i =>
    Network.mem_desc.mpr (below.trans (Network.mem_desc.mp i))))
    (Network.down vn (ng.2.2.2.1 _ _ e))

theorem compressed_exact (vn : N.Valid) (vm : M.Valid)
    (ng : G.Represents N) (mh : H.Represents M) (lg : Linear G B) (lh : Linear H C)
    (ok : Consistent G B H C s) : resolve G B H C s = optimum G H := by
  have h := best_exists vn ng H
  funext u
  induction u using WellFounded.induction (measure (fun u : State v => #(N.descendants u.1))).wf with
  | h u ih =>
    funext z
    induction z using WellFounded.induction
        (measure (fun z : State w => #(M.descendants z.1))).wf with
    | h z jh =>
      by_cases k : Retain G B H C u z
      · have left : ∀ a, G.Edge u a → ∀ b, resolve G B H C s a b = optimum G H a b :=
          fun a e b => congrFun (ih a (Network.down vn (ng.2.2.2.1 _ _ e))) b
        have right : ∀ b, H.Edge z b → resolve G B H C s u b = optimum G H u b :=
          fun b e => jh b (Network.down vm (mh.2.2.2.1 _ _ e))
        rw [resolve,ite_eq_left k,ok u z k,h.fixed ng.closed mh.closed u z]
        exact le_antisymm
          (recurrence_le ng.closed (fun a e b => (left a e b).le) (fun b e => (right b e).le))
          (recurrence_le ng.closed (fun a e b => (left a e b).ge) (fun b e => (right b e).ge))
      · have ap := not_not.mp (show ¬¬Apart G B H C u z from fun j => k (.inr j))
        rw [resolve,ite_eq_right k,shortcut_exact h ng.closed mh.closed lg lh ap]
        apply border_reads ng.closed mh.closed
        intro a b p q t
        have same : resolve G B H C s a b = optimum G H a b := by
          by_cases e : u = a
          · subst a
            exact jh b (dependency vm mh q (fun z' => k (.inl (z'.symm ▸ t))))
          · exact congrFun (ih a (dependency vn ng p e)) b
        rw [resolve,ite_eq_left (show Retain G B H C a b from .inl t)] at same
        exact same

end SparseMasn
