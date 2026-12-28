module

public import BlockParsimony.Collapse
public import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {A V I J B : Type}

theorem piece_choices (g : Net V) (p : Piece V) :
    Fintype.card (↥(p.bits g) → Bool) = 2 ^ (p.bits g).card := by
  simp

theorem ward (g : Net V) (d : A → A → ℕ) (vs : List V) (s : Switch V)
    (x : V → A) (K : ℕ) (allow : V → A → Prop) (h : g.Ordered vs) :
    bill g d vs (observe g K allow) s x ≤ K ↔
      respects vs allow x ∧ energy g d vs.toFinset s x ≤ K := by
  have eq : bill g d vs (observe g K allow) s x =
      (∑ v ∈ vs.toFinset, observe g K allow v (x v)) +
      energy g d vs.toFinset s x := by
    unfold bill energy
    rw [sum_add_distrib]
    simp [observe]
  rw [eq]
  constructor
  · intro he
    refine ⟨?_,by omega⟩
    intro v hv
    by_contra ha
    have hn : v ≠ g.sink := by rintro rfl; exact h.free hv
    have hb := single_le_sum (f:=fun u => observe g K allow u (x u))
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hv)
    have hx : observe g K allow v (x v) = K+1 := by simp [observe,ha,hn]
    rw [hx] at hb
    omega
  · rintro ⟨ha,he⟩
    have hz : ∑ v ∈ vs.toFinset, observe g K allow v (x v) = 0 := by
      exact sum_eq_zero fun u hu => by simp [observe,ha u (List.mem_toFinset.mp hu)]
    rwa [hz,zero_add]

variable [Fintype I]

theorem split_arc (g : Net V) (w : I → ℕ) (s : Switch V) (x : V → I → A) (v : V) :
    arc g (distance w) s x v =
    ∑ i, w i * arc g mismatch s (fun v => x v i) v := by
  by_cases h : g.parent v (s v) = g.sink <;> simp [arc,distance,mismatch,h]

theorem split_energy (g : Net V) (w : I → ℕ) (S : Finset V)
    (s : Switch V) (x : V → I → A) :
    energy g (distance w) S s x = ∑ i, w i * energy g mismatch S s (fun v => x v i) := by
  simp only [energy, split_arc,mul_sum]
  rw [sum_comm]

theorem split_bill (g : Net V) (w : I → ℕ) (s : Switch V) (vs : List V)
    (q : I → Table V A) (x : V → I → A) :
    bill g (distance w) vs (pack w q) s x =
      ∑ i, w i * bill g mismatch vs (q i) s (fun v => x v i) := by
  simp only [bill,pack,split_arc,mul_add,sum_add_distrib,mul_sum]
  congr 1
  rw [sum_comm (s:=vs.toFinset),sum_comm (s:=vs.toFinset)]

theorem frequency_sum [Fintype J] (π : J → I) (k : I → ℕ) :
    ∑ i, frequency π i * k i = ∑ j, k (π j) := by
  rw [←sum_fiberwise univ π (fun j => k (π j))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr (g:=fun _ => k i) rfl
    (fun j hj => congrArg k (mem_filter.mp hj).2),sum_const,nsmul_eq_mul]
  rfl

variable [Nonempty A]

theorem columns_independent (g : Net V) (w : I → ℕ) (s : Switch V)
    (vs : List V) (q : I → Table V A) :
    mn (bill g (distance w) vs (pack w q) s) =
      ∑ i, w i * site g vs (q i) s := by
  apply Nat.le_antisymm
  · choose x hx using fun i => attain (bill g mismatch vs (q i) s)
    refine (mn_le _ (fun v i => x i v)).trans ?_
    rw [split_bill]
    exact (sum_congr rfl (fun i _ => congrArg (w i * ·) (hx i))).le
  · refine le_mn fun x => ?_
    rw [split_bill]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (mn_le _ _)

theorem rename_site (g : Net V) (vs : List V) (s : Switch V)
    (q : Table V A) (e : A ≃ A) :
    site g vs (fun v a => q v (e a)) s = site g vs q s := by
  have perm (x : V → A) :
      bill g mismatch vs (fun v a => q v (e a)) s x =
      bill g mismatch vs q s (fun v => e (x v)) := by
    simp [bill,arc,mismatch,Ne, e.injective.eq_iff]
  apply Nat.le_antisymm
  · refine le_mn fun x => (mn_le _ (fun v => e.symm (x v))).trans ?_
    rw [perm]
    simp
  · refine le_mn fun x => ?_
    rw [perm]
    exact mn_le _ _

theorem compressed [Fintype J] (g : Net V) (vs : List V)
    (π : J → I) (rename : J → A ≃ A) (q : I → Table V A) (s : Switch V) :
    mn (bill g (distance (frequency π)) vs (pack (frequency π) q) s) =
    expanded g vs π rename q s := by
  rw [columns_independent,frequency_sum (k:=fun i => site g vs (q i) s)]
  simp [expanded,rename_site]

theorem solve_expanded [Fintype J] {g : Net V} {l : List (Piece V)}
    (h : g.Ordered (layout l)) (hc : Piece.legal g l) (π : J → I)
    (rename : J → A ≃ A) (q : I → Table V A) (order : List I)
    (ho : order.Nodup) (ht : ∀ i, i ∈ order) :
    words g l (frequency π) order (pack (frequency π) q) =
      mn (expanded g (layout l) π rename q) := by
  rw [words_exact h hc _ order ho ht]
  exact congrArg mn (funext (compressed g _ π rename q))

theorem block_optima [Fintype B] (cost : B → Switch V → ℕ) :
    ∑ b, mn (cost b) = mn (fun t : B → Switch V => ∑ b, cost b (t b)) := by
  apply Nat.le_antisymm
  · exact le_mn fun t => sum_le_sum fun b _ => mn_le _ _
  · choose t ht using fun b => attain (cost b)
    exact (mn_le _ t).trans (sum_congr rfl fun b _ => ht b).le

theorem block_lower [Fintype B] (π : I → B) (cost : I → Switch V → ℕ)
    (s : Switch V) :
    ∑ b, mn (fun t : Switch V => ∑ i with π i = b, cost i t) ≤ ∑ i, cost i s := by
  rw [← sum_fiberwise univ π (fun i => cost i s)]
  exact sum_le_sum fun _ _ => mn_le _ s

end
end BlockParsimony
