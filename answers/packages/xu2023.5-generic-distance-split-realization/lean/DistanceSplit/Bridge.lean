module

public import DistanceSplit.BridgeDefs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push

@[expose] public section

namespace DistanceSplit.Gate

open Finset

variable {V S : Type*} [DecidableEq V]

/-- `lem:bridge` A root-side path cannot use a vertex on the far side. -/
theorem outside (N : Forest V S) (h : Valid N) (t : V → Bool) (b : V)
    (hb : ∀ s v, v ≠ N.root → v ≠ b → t (N.parent s v) = t v)
    (s : S) (x v : V) (hx : t x ≠ t b) (hv : t v = t b) :
    v ∉ N.path s x := by
  by_cases hr : x = N.root
  · simp [hr, h.1]
  have hp := h.2.1 s x hr
  rw [hp, List.mem_cons, not_or]
  refine ⟨fun he => hx (he ▸ hv), outside N h t b hb s (N.parent s x) v ?_ hv⟩
  rw [hb s x hr (fun e => hx (congrArg t e))]
  exact hx
termination_by (N.path s x).length
decreasing_by simp [hp]

/-- `lem:bridge` All far-side paths agree on membership of root-side vertices. -/
theorem inside (N : Forest V S) (h : Valid N) (t : V → Bool) (b : V)
    (hr : t N.root ≠ t b) (hb : ∀ s v, v ≠ N.root → v ≠ b → t (N.parent s v) = t v)
    (s : S) (x v : V) (hx : t x = t b) (hv : t v ≠ t b) :
    v ∈ N.path s x ↔ v ∈ N.path s b := by
  by_cases he : x = b
  · rw [he]
  have hn : x ≠ N.root := fun e => hr (e ▸ hx)
  have hp := h.2.1 s x hn
  have hne : v ≠ x := fun e => hv (e ▸ hx)
  rw [hp, List.mem_cons, or_iff_right hne]
  exact inside N h t b hr hb s (N.parent s x) v ((hb s x hn he).trans hx) hv
termination_by (N.path s x).length
decreasing_by simp [hp]

/-- `lem:bridge` Every switched edge cut is compatible with the bridge. -/
theorem switched_cuts (N : Forest V S) (h : Valid N) (hB : Bridge N) (s : S) (v : V) :
    Compatible (cut N s v) := by
  obtain ⟨t,b,hr,ht,hb⟩ := hB
  have same (i j : Six) (hij : target i = target j) (hne : t (N.leaf i) ≠ t v) :
      cut N s v i = cut N s v j := by
    have he := (ht i j).mpr hij
    unfold cut
    congr 1
    apply propext
    by_cases hv : t v = t b
    · have ha := outside N h t b hb s (N.leaf i) v (by rwa [← hv]) hv
      have hc := outside N h t b hb s (N.leaf j) v (by rwa [← he, ← hv]) hv
      simp [ha,hc]
    have hi : t (N.leaf i) = t b := by
      cases ht₁ : t (N.leaf i) <;> cases ht₂ : t v <;> cases ht₃ : t b <;> simp_all
    exact (inside N h t b hr hb s _ v hi hv).trans (inside N h t b hr hb s _ v (he.symm.trans hi) hv).symm
  by_cases hv : t (N.leaf 4) = t v
  · have hn (i : Six) (hi : target i = false) : t (N.leaf i) ≠ t v := by
      rw [← hv, ne_eq, ht, hi]
      decide
    exact Or.inr ⟨same 0 1 rfl (hn 0 rfl), same 1 2 rfl (hn 1 rfl), same 2 3 rfl (hn 2 rfl)⟩
  exact Or.inl (same 4 5 rfl hv)

/-- `lem:cut` Compatible binary cuts satisfy the separating inequality. -/
theorem cut_bound (c : Coloring) (hc : Compatible c) : Left (δ c) ≤ Right (δ c) := by
  have ht : ∀ a b k d e f : Bool, e = f ∨ (a = b ∧ b = k ∧ k = d) →
      Left (δ ![a,b,k,d,e,f]) ≤ Right (δ ![a,b,k,d,e,f]) := by decide
  have hEq : ![c 0,c 1,c 2,c 3,c 4,c 5] = c := by
    funext i
    fin_cases i <;> rfl
  simpa only [hEq] using ht _ _ _ _ _ _ hc

/-- `thm:bound` The separating inequality holds for any nonnegative switched-tree law with this bridge. -/
theorem bridge_bound [Fintype V] [Fintype S] (N : Forest V S) (h : Valid N)
    (hB : Bridge N) : Left (distance N) ≤ Right (distance N) := by
  unfold Left Right distance
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left ?_ (h.2.2 s v)
  have hi := cut_bound _ (switched_cuts N h hB s v)
  unfold Left Right at hi
  exact_mod_cast hi

end DistanceSplit.Gate
