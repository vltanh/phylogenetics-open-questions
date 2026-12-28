module

public import BlockParsimony.Charge

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A B : Type} {g : Net V} {vs : List V} {P : Partition V B}
variable {k : ℕ} {v : V} {s t : Switch V} {x y : V → A} {fixed : V → Prop}

def inflow (g : Net V) (S : Finset V) (f : V → ℕ) (v : V) :=
  ∑ u ∈ g.parents v, if u ∈ S then f u else 0

theorem incidence (g : Net V) (S : Finset V) (f : V → ℕ) :
    (∑ v ∈ S, (g.children S v).card * f v) = ∑ v ∈ S, inflow g S f v := by
  have hh (u : V) :
      (g.children S u).card * f u = ∑ v ∈ S, if u ∈ g.parents v then f u else 0 := by
    rw [← sum_filter, sum_const,nsmul_eq_mul];rfl
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  unfold inflow
  rw [←sum_filter,←sum_filter]
  exact sum_congr (by ext; simp [and_comm]) (fun _ _ => rfl)

theorem incoming_bound (H : Split P g vs k) (hv : v ∈ vs)
    (s t : Switch V) (x y : V → A) :
    inflow g vs.toFinset (change x y) v + bit (g.retic v) * change x y v ≤
    change x y v + load g s t x y v +
      2 * (bit (g.retic v) * active P vs x y (P.tag v)) := by
  by_cases hr : g.retic v
  · have hne : v ≠ P.entry (P.tag v) := fun e =>
      H.single (P.tag v) (by rw [← e];exact hr)
    have hi : inflow g vs.toFinset (change x y) v ≤ 2 * active P vs x y (P.tag v) := by
      have h₀ := H.inside _ hv hne false
      have h₁ := H.inside _ hv hne true
      unfold inflow Net.parents
      rw [sum_insert (by simpa [Net.retic] using hr),sum_singleton,ite_eq_left,ite_eq_left]
      · rw [two_mul]
        exact Nat.add_le_add (activated h₀ _ _) (activated h₁ _ _)
      · exact List.mem_toFinset.mpr (mem_body.mp h₁).1
      · exact List.mem_toFinset.mpr (mem_body.mp h₀).1
    rw [show bit (g.retic v) = 1 from by simp [bit,hr]]
    omega
  · have he := parent_eq hr true
    simp only [inflow,Net.parents,he,mem_singleton,insert_eq_of_mem,sum_singleton]
    by_cases hp : g.parent v false ∈ vs.toFinset
    · rw [ite_eq_left hp]
      have hn : g.parent v false ≠ g.sink :=
        fun e => H.ordered.free (e ▸ List.mem_toFinset.mp hp)
      have h := edge_change _ false hr hn s t x y
      rw [show bit (g.retic v) = 0 from by simp [bit,hr]]
      omega
    · simp [hp,bit,hr]

theorem charge_retics [Fintype B] (H : Split P g vs k) (x y : V → A) :
    ∑ v ∈ vs.toFinset, bit (g.retic v) * active P vs x y (P.tag v) ≤
    k * ∑ b, active P vs x y b := by
  rw [←sum_fiberwise _ P.tag,mul_sum]
  refine sum_le_sum fun b _ => ?_
  have same :
      ∑ v ∈ body P vs b, bit (g.retic v) * active P vs x y (P.tag v) =
      ∑ v ∈ body P vs b, bit (g.retic v) * active P vs x y b := by
    refine sum_congr rfl fun v hv => ?_
    rw [(mem_body.mp hv).2]
  rw [← show body P vs b = vs.toFinset.filter (fun i => P.tag i = b) from rfl,same,←sum_mul,sum_bit]
  exact Nat.mul_le_mul_right _ (H.width b)

variable [Fintype B]

theorem Normal.balance (H : Normal P g vs k fixed) (ha : agrees fixed x y) :
    2 * ∑ v ∈ vs.toFinset, change x y v ≤
    (∑ v ∈ vs.toFinset, inflow g vs.toFinset (change x y) v) +
    ∑ v ∈ vs.toFinset, bit (g.retic v) * change x y v := by
  rw [←incidence,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [←add_mul]
  by_cases hf : fixed v
  · simp [change,bit,ha v hf]
  · exact Nat.mul_le_mul_right _ (H.lower v (List.mem_toFinset.mp hv) hf)

theorem Normal.scalar (H : Normal P g vs k fixed) (ha : agrees fixed x y)
    (s t : Switch V) :
    ∑ v ∈ vs.toFinset, change x y v ≤ widthLoss k *
      (energy g mismatch vs.toFinset s x + energy g mismatch vs.toFinset t y) := by
  have hi := sum_le_sum (s:=vs.toFinset)
    (fun _ hv => incoming_bound H.toSplit (List.mem_toFinset.mp hv) s t x y)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum] at hi
  have hr := (charge_retics H.toSplit x y).trans (Nat.mul_le_mul_left k (H.touched ha s t))
  have he : ∑ v ∈ vs.toFinset, load g s t x y v =
      energy g mismatch vs.toFinset s x + energy g mismatch vs.toFinset t y := by
    simp [load,energy,sum_add_distrib]
  rw [he] at hi
  have hb := H.balance ha
  unfold widthLoss
  nlinarith

theorem Normal.word {I : Type} [Fintype I] (H : Normal P g vs k fixed)
    (w : I → ℕ) (s t : Switch V) (X Y : V → I → A) (ha : agrees fixed X Y) :
    ∑ v ∈ vs.toFinset, distance w (X v) (Y v) ≤ widthLoss k *
      (energy g (distance w) vs.toFinset s X + energy g (distance w) vs.toFinset t Y) := by
  rw [split_energy,split_energy,←sum_add_distrib,mul_sum]
  simp only [distance]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sum,←mul_add,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (H.scalar
    (x:=fun v => X v i) (y:=fun v => Y v i) (fun v hv => congrFun (ha v hv) i) s t)

end
end BlockParsimony
