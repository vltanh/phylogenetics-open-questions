module

public import WeightedOrchardMu.Front

set_option autoImplicit false

@[expose] public section

namespace WeightedOrchardMu

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Circuit

variable {G H : Circuit V} {S : Finset V} {x t p a : V}

def sole (G : Circuit V) (S : Finset V) (a p : V) : Prop :=
  a ∈ G.child p ∧ p ∉ S ∧ ∀ y ∉ S, a ∈ G.child y → y = p

lemma sole.port_at (ha : G.sole S a p) (x : V) :
    G.port S x a = (if x = a then 1 else 0) + G.path x p := by
  unfold port
  rw [sum_eq_single_of_mem p (mem_compl.mpr ha.2.1), ite_eq_left ha.1]
  exact fun y hy h => ite_eq_right (fun ht => h (ha.2.2 y (mem_compl.mp hy) ht))

lemma sole.ports (ha : G.sole S a p) :
    (Sᶜ.filter fun y => a ∈ G.child y) = {p} := by
  ext y
  simp only [mem_filter, mem_compl, mem_singleton]
  exact ⟨fun ⟨h,k⟩ => ha.2.2 y h k, by rintro rfl; exact ⟨ha.2.1, ha.1⟩⟩

lemma Known.count (k : Known G H S) (ha : a ∈ S) :
    (Sᶜ.filter fun y => a ∈ G.child y).card = (Sᶜ.filter fun y => a ∈ H.child y).card := by
  have h := G.degree a
  rw [k.ext, k.charges a ha, ← H.degree] at h
  have e := Nat.add_right_cancel h
  have d (K : Circuit V) :
      #{y ∈ S | a ∈ K.child y} + #{y ∈ Sᶜ | a ∈ K.child y} = #{y | a ∈ K.child y} := by
    simpa only [sum_boole, Nat.cast_id] using
      (sum_add_sum_compl S fun y => if a ∈ K.child y then (1 : ℕ) else 0)
  have hi : (S.filter fun y => a ∈ G.child y) = (S.filter fun y => a ∈ H.child y) :=
    filter_congr fun y hy => by rw [k.children y hy]
  rw [← d G, ← d H, hi] at e
  exact Nat.add_left_cancel e

lemma Known.sole_eq (k : Known G H S) (ha : a ∈ S)
    (u : G.sole S a p) (e : G.child p = H.child p) : H.sole S a p := by
  have hp : a ∈ H.child p := e ▸ u.1
  have hc := k.count ha
  rw [u.ports, card_singleton] at hc
  obtain ⟨q,hq⟩ := card_eq_one.mp hc.symm
  have he : p = q := mem_singleton.mp (hq ▸
    (mem_filter.mpr ⟨mem_compl.mpr u.2.1, hp⟩ : p ∈ Sᶜ.filter fun y => a ∈ H.child y))
  refine ⟨hp, u.2.1, fun y hy h => ?_⟩
  have hmem : y ∈ Sᶜ.filter fun z => a ∈ H.child z := mem_filter.mpr ⟨mem_compl.mpr hy, h⟩
  rw [hq, mem_singleton] at hmem
  exact hmem.trans he.symm

lemma cost_ready (hs : G.closed S) (hp : p ∉ S) (hc : G.child p ⊆ S) :
    G.cost S p = G.charge p := by
  rw [G.cost_rec hp, sum_eq_zero (fun y hy => cost_inside hs (hc hy)), add_zero]

lemma size_ready (hs : G.closed S) (hp : p ∉ S) (hc : G.child p ⊆ S) :
    G.size S p = (G.child p).card := by
  rw [G.size_rec hp]
  simpa using (sum_congr (s₁ := G.child p) rfl (fun _ hy => size_inside hs (hc hy)))

lemma port_ready (hs : G.closed S) (hp : p ∉ S) (hc : G.child p ⊆ S) (ha : a ∈ S) :
    G.port S p a = if a ∈ G.child p then 1 else 0 := by
  rw [G.port_rec hp ha, ← sum_ite_eq' (G.child p) a (fun _ => (1 : ℕ))]
  exact sum_congr rfl fun z hz => port_inside hs (hc hz) a

lemma small_fork (hs : G.closed S) (h : G.tips ⊆ S) (hp : p ∉ S)
    (hc : G.cost S p = 0) (hz : G.size S p = 2) : G.child p ⊆ S := by
  rw [G.cost_rec hp] at hc
  have hdeg := fork_or_unary h hp
  have hd : (G.child p).card = 2 := by omega
  rw [G.size_rec hp] at hz
  have he : ∑ _z ∈ G.child p, 1 = ∑ z ∈ G.child p, G.size S z := by simp [hz, hd]
  intro z hz'
  by_contra hn
  have he' := (sum_eq_sum_iff_of_le (fun y _ => size_pos hs h y)).mp he z hz'
  have hz0 : G.cost S z ≤ ∑ u ∈ G.child p, G.cost S u :=
    single_le_sum (fun _ _ => Nat.zero_le _) hz'
  rw [G.cost_rec hn] at hz0
  have hdz := fork_or_unary h hn
  have hb := arity_le hs h hn
  omega

lemma sole.lower (u : G.sole S a p) (ha : a ∈ S) (hx : x ∉ S) (h : G.port S x a = 1) :
    G.charge p ≤ G.cost S x := by
  have hne : x ≠ a := fun he => hx (he.symm ▸ ha)
  rw [u.port_at, ite_eq_right hne, zero_add] at h
  have he : G.path x p * G.charge p ≤ G.cost S x :=
    single_le_sum (f := fun y => G.path x y * G.charge y)
      (fun _ _ => Nat.zero_le _) (mem_compl.mpr u.2.1)
  rwa [h, one_mul] at he

end Circuit
end WeightedOrchardMu
