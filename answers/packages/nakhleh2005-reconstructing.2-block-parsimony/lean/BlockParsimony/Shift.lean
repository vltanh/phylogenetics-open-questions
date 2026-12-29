module

public import BlockParsimony.Difference

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A I B R C : Type} {g : Net V} {vs : List V} {P : Partition V B}
variable {k : ℕ} {p : Plan V R C} {fixed : V → Prop}
variable [Fintype I]

theorem hit_triangle (a b c d : A) :
    bit (a ≠ b) ≤ bit (c ≠ d) + bit (a ≠ c) + bit (b ≠ d) := by
  by_cases hh : a = b
  · simp [bit,hh]
  by_cases ha : a = c
  · by_cases hb : b = d
    · subst a b
      simp [bit,hh]
    · have hx := bit_le (a ≠ b)
      rw [show bit (b ≠ d) = 1 from by simp [bit,hb]]
      omega
  · have hx := bit_le (a ≠ b)
    rw [show bit (a ≠ c) = 1 from by simp [bit,ha]]
    omega

theorem distance_triangle (w : I → ℕ) (a b c d : I → A) :
    distance w a b ≤ distance w c d + distance w a c + distance w b d := by
  unfold distance
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_add,←mul_add]
  exact Nat.mul_le_mul_left _ (hit_triangle _ _ _ _)

theorem arc_triangle (ho : g.Ordered vs) (w : I → ℕ) (t : Switch V)
    (X Y : V → I → A) (v : V) (hv : v ∈ vs) :
    arc g (distance w) t X v ≤ arc g (distance w) t Y v +
      distance w (X v) (Y v) +
      inflow g vs.toFinset (fun u => distance w (X u) (Y u)) v := by
  by_cases he : g.parent v (t v) = g.sink
  · simp [arc,he]
  have hp := List.mem_toFinset.mpr (pinned_parent ho hv he)
  have bound := single_le_sum
      (f:=fun u => if u ∈ vs.toFinset then distance w (X u) (Y u) else 0)
      (fun _ _ => Nat.zero_le _) (parent_mem g (t v) v)
  rw [ite_eq_left hp] at bound
  simp only [arc,ite_eq_right he]
  exact (distance_triangle w _ _ _ _).trans (Nat.add_le_add_left bound _)

theorem Normal.patch_bound [Fintype B] (H : Normal P g vs k fixed)
    (w : I → ℕ) (t : Switch V) (X Y : V → I → A) :
    energy g (distance w) vs.toFinset t X ≤ energy g (distance w) vs.toFinset t Y +
    3 * ∑ v ∈ vs.toFinset, distance w (X v) (Y v) := by
  have h := sum_le_sum (s:=vs.toFinset)
    (fun _ hv => arc_triangle H.ordered w t X Y _ (List.mem_toFinset.mp hv))
  rw [sum_add_distrib,sum_add_distrib,←incidence] at h
  have ht : ∑ v ∈ vs.toFinset, (g.children vs.toFinset v).card * distance w (X v) (Y v) ≤
      2 * ∑ v ∈ vs.toFinset, distance w (X v) (Y v) := by
    rw [mul_sum]
    exact sum_le_sum fun _ hv =>
      Nat.mul_le_mul_right _ (H.upper _ (List.mem_toFinset.mp hv))
  unfold energy
  omega

theorem frozen_fee (w : I → ℕ) (X Y : V → I → A) (f : V → Prop) (v : V) :
    distance w (patch f X Y v) (Y v) = bit (f v) * distance w (X v) (Y v) := by
  by_cases hv : f v <;> simp [patch,bit,hv,distance]

theorem summed_fee [Fintype R] (hs : p.sparse vs.toFinset) (w : I → ℕ)
    (X Y : V → I → A) :
    (∑ r, ∑ v ∈ vs.toFinset, distance w (patch (p.pin r) X Y v) (Y v)) ≤
      2 * ∑ v ∈ vs.toFinset, distance w (X v) (Y v) := by
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun v hv => ?_
  simp_rw [frozen_fee]
  rw [←sum_mul]
  exact Nat.mul_le_mul_right _ (hs _ hv)

theorem pinned_patch (p : Plan V R C) (r : R) {X Y : V → A} (ha : agrees fixed X Y) :
    pinned p fixed r X (patch (p.pin r) X Y) := by
  rintro v (h|h)
  · by_cases hp : p.pin r v <;> simp [patch,hp,ha v h]
  · simp [patch,h]

variable [Fintype B] [Fintype R]

theorem Normal.mean (H : Normal P g vs k fixed) (hs : p.sparse vs.toFinset)
    (w : I → ℕ) (s t : Switch V) (X Y : V → I → A) (ha : agrees fixed X Y) :
    (∑ r, energy g (distance w) vs.toFinset t (patch (p.pin r) X Y)) ≤
      Fintype.card R * energy g (distance w) vs.toFinset t Y +
      scale k * (energy g (distance w) vs.toFinset s X +
        energy g (distance w) vs.toFinset t Y) := by
  have h := sum_le_sum (s:=univ) (fun r _ => H.patch_bound w t (patch (p.pin r) X Y) Y)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  have e := (summed_fee hs w X Y).trans
    (Nat.mul_le_mul_left 2 (H.word w s t X Y ha))
  unfold scale
  nlinarith

theorem Normal.gap (H : Normal P g vs k fixed) (hs : p.sparse vs.toFinset)
    (w : I → ℕ) (s t : Switch V) (X Y : V → I → A) (ha : agrees fixed X Y)
    (hc : stable p g (distance w) vs.toFinset fixed s X) :
    Fintype.card R * energy g (distance w) vs.toFinset s X ≤
      Fintype.card R * energy g (distance w) vs.toFinset t Y +
      scale k * (energy g (distance w) vs.toFinset s X +
        energy g (distance w) vs.toFinset t Y) := by
  refine le_trans ?_ (H.mean hs w s t X Y ha)
  simpa using sum_le_sum (s:=univ) (fun r _ => hc r t _ (pinned_patch p r ha))

theorem rearrange {a b h c t : ℕ} (hc : 0 < c)
    (hh : c * (2*t+1) ≤ h) (ha : h*a ≤ h*b + c*(a+b)) :
    t*a ≤ (t+1)*b := by
  by_cases e : a ≤ b
  · nlinarith [Nat.mul_le_mul_left t e]
  · apply Nat.le_of_mul_le_mul_left _ hc
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge e)
    nlinarith [Nat.mul_le_mul_right m hh]

end
end BlockParsimony
