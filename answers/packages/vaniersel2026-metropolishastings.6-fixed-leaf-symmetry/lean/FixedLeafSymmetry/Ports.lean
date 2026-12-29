module

public import FixedLeafSymmetry.Orders
public import FixedLeafSymmetry.Log

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

namespace Ports

def qty (n r : ℕ) : Kind n → ℕ
  | .tree => treeCount n r
  | .ret => r
  | _ => 1

abbrev Label (n r : ℕ) := Σ k : Kind n, Fin (qty n r k)
abbrev Out (n r : ℕ) := Σ v : Label n r, Fin v.1.out
abbrev In (n r : ℕ) := Σ v : Label n r, Fin v.1.inn

abbrev Edge (G : Net n) := {p : G.V × G.V // 0 < G.w p.1 p.2}
abbrev Names (G : Net n) (r : ℕ) :=
  ∀ k : Kind n, {x // G.K x = k} ≃ Fin (qty n r k)
abbrev OutSlots (G : Net n) := ∀ x : G.V, {y // 0 < G.w x y} ≃ Fin (G.K x).out
abbrev InSlots (G : Net n) := ∀ x : G.V, {y // 0 < G.w y x} ≃ Fin (G.K x).inn
abbrev Decoration (G : Net n) (r : ℕ) := Names G r × OutSlots G × InSlots G

variable {G H : Net n}

theorem fibres (hr : G.rank = r) (k : Kind n) :
    Fintype.card {x // G.K x = k} = qty n r k := by
  rw [Fintype.card_subtype]
  cases k with
  | root => exact G.root_count
  | leaf i => exact G.leaf_count i
  | tree => exact G.count_trees.trans (by rw [hr]; rfl)
  | ret => exact hr

theorem size_names (hr : G.rank = r) :
    Fintype.card (Names G r) = (treeCount n r).factorial * r.factorial := by
  have eq (k : Kind n) :
      Fintype.card ({x // G.K x = k} ≃ Fin (qty n r k)) =
      (if k = .tree then (treeCount n r).factorial else 1) *
        (if k = .ret then r.factorial else 1) := by
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (fibres hr k)), fibres hr k]
    cases k <;> simp [qty]
  rw [Fintype.card_pi]
  simp_rw [eq]
  rw [prod_mul_distrib]
  simp

theorem out_count (h : G.Simple) (x : G.V) :
    Fintype.card {y // 0 < G.w x y} = (G.K x).out := by
  have he : ∑ y, (if 0 < G.w x y then (1 : ℕ) else 0) = ∑ y, G.w x y :=
    sum_congr rfl fun y _ => by have := h x y; split <;> omega
  simpa [Fintype.card_subtype, G.row] using he

theorem in_count (h : G.Simple) (x : G.V) :
    Fintype.card {y // 0 < G.w y x} = (G.K x).inn := by
  have he : ∑ y, (if 0 < G.w y x then (1 : ℕ) else 0) = ∑ y, G.w y x :=
    sum_congr rfl fun y _ => by have := h y x; split <;> omega
  simpa [Fintype.card_subtype, G.col] using he

theorem size_out (h : G.Simple) : Fintype.card (OutSlots G) = 2 ^ treeCount n G.rank := by
  have eq (x : G.V) : Fintype.card ({y // 0 < G.w x y} ≃ Fin (G.K x).out) =
      if G.K x = .tree then 2 else 1 := by
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (out_count h x)), out_count h x]
    cases G.K x <;> simp [Kind.out]
  rw [Fintype.card_pi]
  simp_rw [eq]
  rw [← prod_filter, prod_const, ← G.count_trees]
  rfl

theorem size_in (h : G.Simple) : Fintype.card (InSlots G) = 2 ^ G.rank := by
  have eq (x : G.V) : Fintype.card ({y // 0 < G.w y x} ≃ Fin (G.K x).inn) =
      if G.K x = .ret then 2 else 1 := by
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (in_count h x)), in_count h x]
    cases G.K x <;> simp [Kind.inn]
  rw [Fintype.card_pi]
  simp_rw [eq]
  rw [← prod_filter, prod_const, Net.rank]

def multiplicity (n r : ℕ) :=
  2 ^ (treeCount n r + r) * (treeCount n r).factorial * r.factorial

theorem size (h : G.Simple) (hr : G.rank = r) :
    Fintype.card (Decoration G r) = multiplicity n r := by
  rw [Fintype.card_prod, Fintype.card_prod, size_names hr, size_out h, size_in h, hr,
    multiplicity, pow_add]
  ring

def number (d : Decoration G r) : G.V ≃ Label n r :=
  (Equiv.sigmaFiberEquiv G.K).symm.trans (Equiv.sigmaCongrRight d.1)

def outputs (d : Decoration G r) : Edge G ≃ Out n r :=
  let f (z : Edge G) : Out n r := ⟨number d z.val.1, d.2.1 _ ⟨z.val.2, z.property⟩⟩
  Equiv.ofBijective f (by
    constructor
    · rintro ⟨⟨x,y⟩,h⟩ ⟨⟨u,v⟩,g⟩ e
      have ex : x = u := (number d).injective (congrArg Sigma.fst e)
      subst u
      have ey : (⟨y,h⟩ : {y // 0 < G.w x y}) = ⟨v,g⟩ :=
        (d.2.1 x).injective (eq_of_heq (Sigma.mk.inj e).2)
      exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val ey))
    rintro ⟨l,i⟩
    obtain ⟨x,rfl⟩ := (number d).surjective l
    obtain ⟨⟨y,h⟩,hy⟩ := (d.2.1 x).surjective i
    exact ⟨⟨(x,y), h⟩, congrArg (Sigma.mk (number d x)) hy⟩)

def inputs (d : Decoration G r) : Edge G ≃ In n r :=
  let f (z : Edge G) : In n r := ⟨number d z.val.2, d.2.2 _ ⟨z.val.1, z.property⟩⟩
  Equiv.ofBijective f (by
    constructor
    · rintro ⟨⟨x,y⟩,h⟩ ⟨⟨u,v⟩,g⟩ e
      have ey : y = v := (number d).injective (congrArg Sigma.fst e)
      subst v
      have ex : (⟨x,h⟩ : {x // 0 < G.w x y}) = ⟨u,g⟩ :=
        (d.2.2 y).injective (eq_of_heq (Sigma.mk.inj e).2)
      exact Subtype.ext (Prod.ext (congrArg Subtype.val ex) rfl)
    rintro ⟨l,i⟩
    obtain ⟨y,rfl⟩ := (number d).surjective l
    obtain ⟨⟨x,h⟩,hx⟩ := (d.2.2 y).surjective i
    exact ⟨⟨(x,y), h⟩, congrArg (Sigma.mk (number d y)) hx⟩)

def pairing (d : Decoration G r) := (outputs d).symm.trans (inputs d)

theorem paired (d : Decoration G r) (c : Decoration H r) (he : pairing d = pairing c)
    (z : Edge G) :
    ∃ w : Edge H, outputs c w = outputs d z ∧ inputs c w = inputs d z := by
  refine ⟨(outputs c).symm (outputs d z), (outputs c).apply_symm_apply _, ?_⟩
  change pairing c (outputs d z) = _
  rw [← he]
  simp [pairing]

theorem endpoints {d : Decoration G r} {c : Decoration H r} {z : Edge G} {w : Edge H}
    (ho : outputs c w = outputs d z) (hi : inputs c w = inputs d z) :
    number c w.val.1 = number d z.val.1 ∧ number c w.val.2 = number d z.val.2 :=
  ⟨congrArg Sigma.fst ho, congrArg Sigma.fst hi⟩

theorem positive (d : Decoration G r) (c : Decoration H r) (he : pairing d = pairing c)
    {x y : G.V} (h : 0 < G.w x y) :
    0 < H.w ((number c).symm (number d x)) ((number c).symm (number d y)) := by
  obtain ⟨w,ho,hi⟩ := paired d c he ⟨(x,y),h⟩
  obtain ⟨e,f⟩ := endpoints ho hi
  have ex := (number c).eq_symm_apply.mpr e
  have ey := (number c).eq_symm_apply.mpr f
  exact (congrArg₂ H.w ex ey) ▸ w.property

def iso (h : G.Simple) (j : H.Simple)
    (d : Decoration G r) (c : Decoration H r) (he : pairing d = pairing c) :
    G.Iso H where
  f := (number d).trans (number c).symm
  kind x := congrArg Sigma.fst ((number c).apply_symm_apply (number d x))
  arc x y := by
    by_cases hxy : 0 < G.w x y
    · have hh := positive d c he hxy
      change H.w ((number c).symm (number d x)) ((number c).symm (number d y)) = _
      have := h x y
      have := j ((number c).symm (number d x)) ((number c).symm (number d y))
      omega
    apply le_antisymm
    · refine le_trans ?_ (Nat.zero_le _)
      apply Nat.eq_zero_of_not_pos ?_ |>.le
      intro hh
      exact hxy (by simpa using positive c d he.symm hh)
    exact (Nat.eq_zero_of_not_pos hxy).le.trans (Nat.zero_le _)

theorem names_eq {d c : Decoration G r} (h : number d = number c) : d.1 = c.1 := by
  funext k
  apply Equiv.ext
  rintro ⟨x,rfl⟩
  have he := Equiv.congr_fun h x
  exact eq_of_heq (Sigma.mk.inj he).2

theorem equal {d c : Decoration G r} (h : number d = number c)
    (he : pairing d = pairing c) : d = c := by
  have edge (z : Edge G) : outputs c z = outputs d z ∧ inputs c z = inputs d z := by
    obtain ⟨w,ho,hi⟩ := paired d c he z
    obtain ⟨e,f⟩ := endpoints ho hi
    rw [h] at e f
    have hw : w = z := Subtype.ext (Prod.ext ((number c).injective e) ((number c).injective f))
    subst w
    exact ⟨ho,hi⟩
  obtain ⟨l,l₁,l₂⟩ := d
  obtain ⟨m,m₁,m₂⟩ := c
  have e : l = m := names_eq h
  subst m
  refine Prod.ext rfl ?_
  apply Prod.ext
  · funext x
    apply Equiv.ext
    rintro ⟨y,hy⟩
    exact eq_of_heq (Sigma.mk.inj (edge ⟨(x,y),hy⟩).1.symm).2
  funext y
  apply Equiv.ext
  rintro ⟨x,hx⟩
  exact eq_of_heq (Sigma.mk.inj (edge ⟨(x,y),hx⟩).2.symm).2

def rangeOf (G : Net n) (r : ℕ) := univ.image (pairing (G := G) (r := r))

theorem fiber_count (h : G.Simple) (p : Out n r ≃ In n r) :
    #{d : Decoration G r | pairing d = p} ≤ G.order := by
  by_cases he : ∃ c : Decoration G r, pairing c = p
  · obtain ⟨c,hc⟩ := he
    let T := {d : Decoration G r // pairing d = p}
    let k (d : T) := iso h h d.val c (d.property.trans hc.symm)
    have hi : Function.Injective k := by
      intro x y e
      refine Subtype.ext (equal ?_ (x.property.trans y.property.symm))
      exact Equiv.ext fun z => (number c).symm.injective (congrArg (fun d : G.Iso G => d.f z) e)
    simpa [T, Fintype.card_subtype, Net.order] using Nat.card_le_card_of_injective k hi
  push Not at he
  simp [he]

theorem record_bound (h : G.Simple) (hr : G.rank = r) :
    multiplicity n r ≤ (rangeOf G r).card * G.order := by
  let f := pairing (G := G) (r := r)
  rw [← size h hr, ← card_univ, card_eq_sum_card_fiberwise (f := f) (t := rangeOf G r)
    (by intro x hx; exact mem_image_of_mem f hx), ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ _ => fiber_count h _

abbrev SimpleTier (n r : ℕ) := {x : Tier n r // x.rep.Simple}

theorem sum_range (n r : ℕ) :
    (∑ x : SimpleTier n r, (rangeOf x.val.rep r).card) ≤ (arcCount n r).factorial := by
  by_cases h : Nonempty (SimpleTier n r)
  · let x := h.some
    have hp : 0 < Fintype.card (Decoration x.val.rep r) := by
      rw [size x.property x.val.rep_rank, multiplicity]
      positivity
    let d := (Fintype.card_pos_iff.mp hp).some
    have hm : Fintype.card (Out n r) = arcCount n r := by
      rw [← Fintype.card_congr (outputs d)]
      simpa only [Edge, Fintype.card_subtype, Net.edges, x.val.rep_rank]
        using x.val.rep.edge_count.2 x.property
    have dis : (↑(univ : Finset (SimpleTier n r)) : Set (SimpleTier n r)).PairwiseDisjoint
        (fun i => rangeOf i.val.rep r) := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro e hi hj
      obtain ⟨a, _, ha⟩ := mem_image.mp hi
      obtain ⟨b, _, hb⟩ := mem_image.mp hj
      exact hij (Subtype.ext (Tier.eq_of_iso (iso i.property j.property a b (ha.trans hb.symm))))
    rw [← card_biUnion dis]
    exact (card_le_univ _).trans_eq (by rw [Fintype.card_equiv (pairing d), hm])
  have : IsEmpty (SimpleTier n r) := not_nonempty_iff.mp h
  simp

def aut (x : SimpleTier n r) := x.val.rep.order

theorem matching_bound (n r : ℕ) :
    weightSum (aut (n := n) (r := r)) * (2 : ℚ)^(treeCount n r + r) *
      ((treeCount n r).factorial : ℚ) * (r.factorial : ℚ) ≤ (arcCount n r).factorial := by
  have hb : weightSum (aut (n := n) (r := r)) * (multiplicity n r : ℚ) ≤
      ((arcCount n r).factorial : ℚ) := by
    rw [weightSum, sum_mul]
    refine le_trans ?_ (Nat.cast_le.mpr (sum_range n r))
    rw [Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    have hn : 0 < aut x := x.val.rep.order_pos
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    exact_mod_cast record_bound x.property x.val.rep_rank
  unfold multiplicity at hb
  push_cast at hb
  simpa only [mul_assoc] using hb

end Ports

/-- `lem:port` -/
theorem Proof.topology_bound (n r : ℕ) :
    simple n r * 2 ^ treeCount n r * (treeCount n r).factorial * r.factorial ≤
      (arcCount n r).factorial := by
  have h (x : Ports.SimpleTier n r) : 0 < Ports.aut x ∧ Ports.aut x ≤ 2 ^ r := by
    have he := order_divides x.property
    rw [x.val.rep_rank] at he
    exact ⟨x.val.rep.order_pos, Nat.le_of_dvd (by positivity) he⟩
  rw [simple, Nat.card_eq_fintype_card]
  exact port_pairing_count n r _ h (Ports.matching_bound n r)

end
end FixedLeafSymmetry
