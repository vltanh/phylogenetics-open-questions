module

public import WeightedOrchardMu.Peel

set_option autoImplicit false

@[expose] public section

namespace WeightedOrchardMu

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Circuit

variable {G H : Circuit V} {S : Finset V} {x t p a : V}

variable {U I : Type*} [Fintype U] [DecidableEq U] {K : Circuit U}

def pull (K : Circuit U) (e : V ≃ U) : Circuit V where
  child x := (K.child (e x)).map e.symm.toEmbedding
  charge x := K.charge (e x)
  outside x := K.outside (e x)
  rank x := K.rank (e x)
  below x y h := K.below _ _ (by simpa only [mem_map_equiv, Equiv.symm_symm] using h)
  degree v := by
    simp only [mem_map_equiv, Equiv.symm_symm, card_filter]
    have h := K.degree (e v)
    rw [card_filter, ← e.sum_comp] at h
    exact h
  shape v := by simpa using K.shape (e v)
  path x y := K.path (e x) (e y)
  first x t := by
    rw [K.first]
    simp only [Equiv.apply_eq_iff_eq, sum_map, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  last x t := by
    rw [K.last, ← e.sum_comp]
    simp only [Equiv.apply_eq_iff_eq, mem_map_equiv, Equiv.symm_symm]

lemma pull_weight (e : V ≃ U) (x : V) : (K.pull e).weight x = K.weight (e x) :=
  e.sum_comp (fun z => K.path (e x) z * K.charge z)

lemma pull_tip (e : V ≃ U) (x : V) : x ∈ (K.pull e).tips ↔ e x ∈ K.tips := by
  simp [tips, pull]

omit [DecidableEq V] [DecidableEq U] in
lemma same_rows {A : Type*} (f : V → A) (g : U → A)
    (h : univ.val.map f = univ.val.map g) : ∃ e : V ≃ U, ∀ x, f x = g (e x) := by
  classical
  have hcard (a : A) : Fintype.card {x // f x = a} = Fintype.card {x // g x = a} := by
    have q := congrArg (fun s => Multiset.card (Multiset.filter (· = a) s)) h
    simp only [Multiset.filter_map, Multiset.card_map] at q
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact q
  let d := fun a => Fintype.equivOfCardEq (hcard a)
  exact ⟨Equiv.ofFiberEquiv d, fun x => (Equiv.ofFiberEquiv_map d x).symm⟩

lemma terminal_path (h : x ∈ G.tips) (y : V) : G.path x y = if x = y then 1 else 0 := by
  rw [G.first, (tip h).1, sum_empty, add_zero]

lemma terminal_weight (h : x ∈ G.tips) : G.weight x = 0 := by
  simp [weight, terminal_path h, ite_mul, (tip h).2]

lemma port_tip (G : Circuit V) (x a : V) : G.port G.tips x a = G.path x a := by
  rw [G.last x a, ← sum_add_sum_compl G.tips]
  have h : (∑ y ∈ G.tips, if a ∈ G.child y then G.path x y else 0) = 0 :=
    sum_eq_zero fun y hy => by simp [(tip hy).1]
  rw [h, zero_add]
  rfl

lemma recognize (l : G.Labelling I) (i : I) (hw : G.weight x = 0)
    (hc : ∀ j, G.path x (l j).val = if (l i).val = (l j).val then 1 else 0) :
    x = (l i).val := by
  have hi := (l i).property
  have he (t : V) (ht : t ∈ G.tips) :
      G.port G.tips x t = if (l i).val = t then 1 else 0 := by
    rw [G.port_tip]
    obtain ⟨j,hj⟩ := l.surjective ⟨t, ht⟩
    simpa only [hj] using hc j
  have hsize : G.size G.tips x = 1 := by
    unfold size
    rw [sum_congr rfl he, sum_ite_eq, ite_eq_left hi]
  by_cases hx : x ∈ G.tips
  · have h := hc i
    rw [terminal_path hx, ite_eq_left rfl] at h
    by_contra hn
    simp [hn] at h
  have hg : G.closed G.tips := fun y hy => by rw [(tip hy).1]; exact empty_subset _
  have hs := arity_le hg Subset.rfl hx
  have hz : G.charge x = 0 := by
    have h0 := G.first x x
    rw [ite_eq_left rfl] at h0
    have h1 : G.path x x * G.charge x ≤ G.weight x :=
      single_le_sum (f := fun y => G.path x y * G.charge y) (fun _ _ => Nat.zero_le _) (mem_univ x)
    rw [hw, h0, add_mul, one_mul] at h1
    omega
  have ht := fork_or_unary (G := G) Subset.rfl hx
  omega

lemma match_leaf (l : G.Labelling I) (m : K.Labelling I) (i : I) {y : U}
    (h : G.readout l (l i).val = K.readout m y) : y = (m i).val := by
  obtain ⟨hw,hc⟩ := Prod.mk.inj (Prod.mk.inj h).2
  refine recognize m i (hw.symm.trans (terminal_weight (l i).property)) (fun j => ?_)
  rw [← congrFun hc j, terminal_path (l i).property]
  have e : (l i).val = (l j).val ↔ (m i).val = (m j).val := by
    constructor
    · intro a
      rw [l.injective (Subtype.ext a)]
    · intro a
      rw [m.injective (Subtype.ext a)]
  simp only [e]

end Circuit
end WeightedOrchardMu
