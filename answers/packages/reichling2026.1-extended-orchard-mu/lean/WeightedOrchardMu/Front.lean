module

public import WeightedOrchardMu.PeelDefs

set_option autoImplicit false

@[expose] public section

namespace WeightedOrchardMu

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Circuit

variable {G H : Circuit V} {S : Finset V} {x t p a : V}

lemma blocked (hs : G.closed S) (hx : x ∈ S) (ht : t ∉ S) :
    G.path x t = 0 := by
  induction x using (measure G.rank).wf.induction with
  | h x ih =>
    rw [G.first x t, ite_eq_right (show x ≠ t from fun h => ht (h ▸ hx)), zero_add]
    exact sum_eq_zero fun y hy => ih y (G.below x y hy) (hs x hx hy)

lemma port_inside (hs : G.closed S) (hx : x ∈ S) (t : V) :
    G.port S x t = if x = t then 1 else 0 := by
  unfold port
  refine add_eq_left.mpr (sum_eq_zero fun y hy => ?_)
  simp [blocked hs hx (mem_compl.mp hy)]

lemma cost_inside (hs : G.closed S) (hx : x ∈ S) : G.cost S x = 0 := by
  exact sum_eq_zero fun y hy => by simp [blocked hs hx (mem_compl.mp hy)]

lemma size_inside (hs : G.closed S) (hx : x ∈ S) : G.size S x = 1 := by
  simp [size, port_inside hs hx, hx]

lemma first_sum (G : Circuit V) (hx : x ∉ S) (f : V → ℕ) :
    (∑ y ∈ Sᶜ, G.path x y * f y) =
    f x + ∑ z ∈ G.child x, ∑ y ∈ Sᶜ, G.path z y * f y := by
  calc
    _ = ∑ y ∈ Sᶜ, ((if x = y then 1 else 0) + ∑ z ∈ G.child x, G.path z y) * f y :=
      sum_congr rfl fun y _ => by rw [← G.first]
    _ = _ := by
      simp only [add_mul, sum_add_distrib, sum_mul, ite_mul, one_mul, zero_mul,
        sum_ite_eq, mem_compl, ite_eq_left hx]
      rw [sum_comm]

lemma cost_rec (G : Circuit V) (hx : x ∉ S) :
    G.cost S x = G.charge x + ∑ z ∈ G.child x, G.cost S z :=
  G.first_sum hx G.charge

lemma port_rec (G : Circuit V) (hx : x ∉ S) (ht : t ∈ S) :
    G.port S x t = ∑ z ∈ G.child x, G.port S z t := by
  have h := G.first_sum hx (fun y => if t ∈ G.child y then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  simp only [port, ite_eq_right (show x ≠ t from fun he => hx (he.symm ▸ ht)), zero_add,
    sum_add_distrib, sum_ite_eq']
  exact h

lemma size_rec (G : Circuit V) (hx : x ∉ S) :
    G.size S x = ∑ z ∈ G.child x, G.size S z := by
  unfold size
  rw [sum_comm (s := G.child x)]
  exact sum_congr rfl fun _ ht => G.port_rec hx ht

lemma fork_or_unary (h : G.tips ⊆ S) (hx : x ∉ S) :
    ((G.child x).card = 2 ∧ G.charge x = 0) ∨
    ((G.child x).card = 1 ∧ 0 < G.charge x) := by
  rcases G.shape x with ⟨he | hb, hz⟩ | hu
  · exact False.elim (hx (h (mem_filter.mpr ⟨mem_univ _, he⟩)))
  · exact .inl ⟨hb, hz⟩
  · exact .inr hu

lemma size_pos (hs : G.closed S) (h : G.tips ⊆ S) (x : V) :
    1 ≤ G.size S x := by
  induction x using (measure G.rank).wf.induction with
  | h x ih =>
    by_cases hx : x ∈ S
    · exact (size_inside hs hx).ge
    rw [G.size_rec hx]
    have hd := fork_or_unary h hx
    calc
      1 ≤ (G.child x).card := by omega
      _ = ∑ _z ∈ G.child x, 1 := by simp
      _ ≤ _ := sum_le_sum fun z hz => ih z (G.below x z hz)

lemma arity_le (hs : G.closed S) (h : G.tips ⊆ S) (hx : x ∉ S) :
    (G.child x).card ≤ G.size S x := by
  rw [G.size_rec hx]
  simpa using
    (sum_le_sum (s := G.child x) (fun z _ => size_pos hs h z))

lemma Known.port_eq (k : Known G H S) (ht : t ∈ S) (x : V) :
    G.port S x t = H.port S x t := by
  have h := k.columns t ht x
  rw [G.last x t, H.last x t, ← sum_add_sum_compl S, ← sum_add_sum_compl S
    (fun y => if t ∈ H.child y then H.path x y else 0)] at h
  have hi : (∑ y ∈ S, if t ∈ G.child y then G.path x y else 0) =
      ∑ y ∈ S, if t ∈ H.child y then H.path x y else 0 :=
    sum_congr rfl fun y hy => by rw [k.children y hy, k.columns y hy]
  rw [hi] at h
  exact congrArg ((if x = t then 1 else 0) + ·) (Nat.add_left_cancel (Nat.add_left_cancel h))

lemma Known.cost_eq (k : Known G H S) (x : V) : G.cost S x = H.cost S x := by
  have h := congrFun k.weights x
  unfold weight at h
  rw [← sum_add_sum_compl S, ← sum_add_sum_compl S (fun y => H.path x y * H.charge y)] at h
  have hi : (∑ y ∈ S, G.path x y * G.charge y) = ∑ y ∈ S, H.path x y * H.charge y :=
    sum_congr rfl fun y hy => by rw [k.charges y hy, k.columns y hy]
  rw [hi] at h
  exact Nat.add_left_cancel h

lemma Known.size_eq (k : Known G H S) (x : V) : G.size S x = H.size S x :=
  sum_congr rfl fun _ ht => k.port_eq ht x

end Circuit
end WeightedOrchardMu
