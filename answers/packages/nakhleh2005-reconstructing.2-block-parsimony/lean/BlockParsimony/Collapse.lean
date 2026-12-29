module

public import BlockParsimony.Peel
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A : Type} {g : Net V} {p : Piece V} {vs : List V}
variable {m : LiftCost A} {d : A → A → ℕ}

def Piece.code (p : Piece V) (g : Net V) (s : Switch V) : ↥(p.bits g) → Bool :=
  fun v => s v.1

theorem selected {v : V} (hv : v ∈ p.nodes) (s : Switch V) :
    g.parent v (p.decode g (p.code g s) v) = g.parent v (s v) := by
  by_cases h : g.retic v
  · have hh : v ∈ p.bits g := by simp [Piece.bits,hv,h]
    simp [Piece.decode,hh,Piece.code]
  · have he : g.parent v false = g.parent v true := not_not.mp h
    cases p.decode g (p.code g s) v <;> cases s v <;> simp [he]

theorem peel_agree {s t : Switch V}
    (h : ∀ v ∈ vs, g.parent v (s v) = g.parent v (t v)) (q : Table V A) :
    peel g m s q vs = peel g m t q vs := by
  induction vs generalizing q with
  | nil => rfl
  | cons u vs ih =>
    have hp : push g m s u q = push g m t u q := by
      funext v x
      simp only [push,h u (by simp)]
    rw [peel,peel,hp,ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

theorem peel_away {v : V} (h : ∀ u ∈ vs, ∀ b, g.parent u b ≠ v)
    (q : Table V A) (s : Switch V) : peel g m s q vs v = q v := by
  induction vs generalizing q with
  | nil => rfl
  | cons u vs ih =>
    rw [peel,ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    funext a
    simp [push,h u (by simp)]

theorem pulled {v : V} (hp : p.closed g) (hv : v ∉ p.nodes)
    (q : Table V A) (m : LiftCost A) (a : A) (z : ↥(p.bits g) → Bool) :
    collapse g m q p v a ≤ peel g m (p.decode g z) q p.nodes v a := by
  by_cases h : v = p.port
  · rw [collapse,ite_eq_left h]
    exact mn_le _ z
  · have hw : ∀ u ∈ p.nodes, ∀ b, g.parent u b ≠ v := by
      intro u hu b he
      rcases hp _ hu b with h'|h'
      · exact hv (he ▸ h')
      · exact h (he.symm.trans h')
    rw [collapse,ite_eq_right h,peel_away hw]

theorem pulled_attain (hp : p.closed g) (q : Table V A) (m : LiftCost A)
    (x : V → A) :
    ∃ z, ∀ v ∉ p.nodes,
      peel g m (p.decode g z) q p.nodes v (x v) = collapse g m q p v (x v) := by
  obtain ⟨z,hz⟩ := attain fun z => peel g m (p.decode g z) q p.nodes p.port (x p.port)
  refine ⟨z,?_⟩
  intro v hv
  by_cases h : v = p.port
  · subst v
    simpa [collapse] using hz
  · have hw : ∀ u ∈ p.nodes, ∀ b, g.parent u b ≠ v := by
      intro u hu b he
      rcases hp _ hu b with h'|h'
      · exact hv (he ▸ h')
      · exact h (he.symm.trans h')
    rw [collapse,ite_eq_right h,peel_away hw]

theorem bill_mono {s t : Switch V} {q r : Table V A} {x : V → A}
    (hs : ∀ u ∈ vs, s u = t u)
    (hq : ∀ u, u ∈ vs ∨ u = g.sink → q u (x u) ≤ r u (x u)) :
    bill g d vs q s x ≤ bill g d vs r t x := by
  refine Nat.add_le_add (hq _ (Or.inr rfl)) (sum_le_sum fun u hu => ?_)
  replace hu := List.mem_toFinset.mp hu
  exact Nat.add_le_add (hq _ (Or.inl hu)) (by simp [arc,hs u hu])

variable [Nonempty A]

theorem collapse_exact (hm : Transforms m d) (hp : p.closed g)
    (h : g.Ordered (p.nodes ++ vs)) (q : Table V A) :
    optimum g d vs (collapse g m q p) = optimum g d (p.nodes ++ vs) q := by
  have fresh (v : V) (hv : v ∈ vs ∨ v = g.sink) : v ∉ p.nodes := by
    rcases hv with hv|rfl
    · exact h.separate hv
    · exact fun e => h.free (List.mem_append.mpr (Or.inl e))
  unfold optimum
  apply Nat.le_antisymm
  · refine le_mn fun s => (mn_le _ s).trans ?_
    rw [← peel_exact hm h]
    refine le_mn fun x => (mn_le _ x).trans ?_
    have he := peel_agree (m:=m) (fun v hv => selected (p:=p) (g:=g) hv s) q
    rw [← he]
    exact bill_mono (fun _ _ => rfl)
      (fun u hu => pulled hp (fresh u hu) q m _ (p.code g s))
  · refine le_mn fun s => le_mn fun x => ?_
    obtain ⟨z,hz⟩ := pulled_attain hp q m x
    let t := fun v => if v ∈ p.nodes then p.decode g z v else s v
    refine (mn_le _ t).trans ?_
    rw [← peel_exact hm h]
    refine (mn_le _ x).trans ?_
    have ht : peel g m t q p.nodes = peel g m (p.decode g z) q p.nodes := by
      exact peel_agree (fun u hu => by simp [t,hu]) q
    rw [ht]
    exact bill_mono (fun v hv => by simp [t,h.separate hv])
      fun v hv => (hz _ (fresh v hv)).le

theorem reduce_exact {l : List (Piece V)} (hm : Transforms m d)
    (h : g.Ordered (layout l)) (hc : Piece.legal g l) (q : Table V A) :
    reduce g m q l = optimum g d (layout l) q := by
  induction l generalizing q with
  | nil =>
    simp only [reduce,layout,List.flatMap_nil,optimum]
    apply Nat.le_antisymm
    · refine le_mn fun s => le_mn fun x => ?_
      simpa [bill] using mn_le (q g.sink) (x g.sink)
    · refine le_mn fun a => ?_
      refine (mn_le _ (fun _ => false)).trans ((mn_le _ (fun _ => a)).trans ?_)
      simp [bill]
  | cons p l ih =>
    have he : layout (p::l) = p.nodes ++ layout l := rfl
    rw [he] at h ⊢
    rw [reduce,ih h.tail (fun u hu => hc u (by simp [hu])),
      collapse_exact hm (hc p (by simp)) h]

theorem words_exact {I : Type} [Fintype I] {l : List (Piece V)}
    (h : g.Ordered (layout l)) (hc : Piece.legal g l)
    (w : I → ℕ) (order : List I) (ho : order.Nodup) (ht : ∀ i, i ∈ order)
    (q : Table V (I → A)) :
    words g l w order q = optimum g (distance w) (layout l) q :=
  reduce_exact (scan_correct w order ho ht) h hc q

end
end BlockParsimony
