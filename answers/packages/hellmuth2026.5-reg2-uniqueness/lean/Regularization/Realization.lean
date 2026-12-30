module

public import Regularization.Readout

public noncomputable section

namespace Regularization

open Finset

private structure Copy (Leaf : Type*) where
  mask : Finset Leaf
  side : Bool

variable {Leaf : Type*}

private instance [Fintype Leaf] : Finite (Copy Leaf) :=
  Finite.of_injective (fun c => (c.mask, c.side)) (by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp)

private instance : PartialOrder (Copy Leaf) where
  le a b := a = b ∨ a.mask ⊂ b.mask
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro a b c (rfl | h) k
    · exact k
    rcases k with rfl | g
    · exact Or.inr h
    · exact Or.inr ⟨h.1.trans g.1, fun e => h.2 (g.1.trans e)⟩
  le_antisymm := by
    rintro a b (rfl | h) k
    · rfl
    rcases k with rfl | g
    · rfl
    · exact (h.2 g.1).elim

variable [DecidableEq Leaf]

private abbrev Node (t : MaskTable Leaf) :=
  {c : Copy Leaf // (c.mask ∈ ClusterFamily t ∧ c.side = false) ∨
      ∃ p, t p = none ∧ c.mask = p.val}

private def original (t : MaskTable Leaf) (a : Finset Leaf)
    (h : a ∈ ClusterFamily t) : Node t := ⟨⟨a,false⟩, Or.inl ⟨h,rfl⟩⟩

private def twin (t : MaskTable Leaf) (p : PairMask Leaf) (h : t p = none)
    (b : Bool) : Node t := ⟨⟨p.val,b⟩,Or.inr ⟨p,h,rfl⟩⟩

private def leaf (t : MaskTable Leaf) (x : Leaf) : Node t :=
  original t {x} (Or.inl ⟨x,rfl⟩)

variable {t : MaskTable Leaf}

private theorem mask_mono {c d : Node t} (h : c ≤ d) :
    c.val.mask ⊆ d.val.mask := by
  change c.val = d.val ∨ c.val.mask ⊂ d.val.mask at h
  rcases h with he | hlt
  · rw [he]
  · exact hlt.1

private theorem contents (valid : Closed t) (c : Node t) :
    c.val.mask.Nonempty := by
  rcases c.property with ⟨(⟨x,h⟩ | ⟨p,h⟩), _⟩ | ⟨p, _, h⟩
  · simp [h]
  · exact card_pos.mp (lt_of_lt_of_le (by rw [p.property]; decide)
      (card_le_card (valid.1 p _ h)))
  · exact card_pos.mp (by rw [h, p.property]; decide)

private theorem singleton_unique (v : Node t) (x : Leaf) (h : v.val.mask = {x}) :
    v = leaf t x := by
  rcases v.property with ⟨_, side⟩ | ⟨p,_,hp⟩
  · apply Subtype.ext
    change v.val = ⟨{x},false⟩
    exact (show ∀ c : Copy Leaf, c.mask = {x} → c.side = false → c = ⟨{x},false⟩ by
      rintro ⟨a,b⟩ rfl rfl
      rfl) _ h side
  · have k := p.property
    simp [← hp, h] at k

private theorem leaf_below (v : Node t) (x : Leaf) : leaf t x ≤ v ↔ x ∈ v.val.mask := by
  constructor
  · intro h
    exact mask_mono h (mem_singleton_self x)
  · intro h
    by_cases he : v.val.mask = {x}
    · rw [singleton_unique v x he]
    · exact Or.inr ⟨singleton_subset_iff.mpr h,
        fun h' => he (Subset.antisymm h' (singleton_subset_iff.mpr h))⟩

variable [Fintype Leaf]

private def witness (t : MaskTable Leaf) (valid : Closed t) : DAG Leaf where
  Vertex := Node t
  tip := leaf t
  labels := by
    intro x y e
    have h : leaf t x ≤ leaf t y := le_of_eq e
    exact mem_singleton.mp ((leaf_below _ _).mp h)
  sink := by
    intro v x h
    obtain ⟨y,hy⟩ := contents valid v
    have hs : v.val.mask ⊆ {x} := mask_mono h
    have ey : y = x := mem_singleton.mp (hs hy)
    exact singleton_unique v x (Subset.antisymm hs (singleton_subset_iff.mpr (ey ▸ hy)))
  covers := by
    intro v
    obtain ⟨x,hx⟩ := contents valid v
    exact ⟨x,(leaf_below v x).mpr hx⟩

private theorem witness_mask (valid : Closed t) (v : Node t) :
    (witness t valid).cluster v = v.val.mask := by
  ext x
  exact (mem_cluster (witness t valid) x v).trans (leaf_below v x)

private theorem supported_lca (valid : Closed t) (p : PairMask Leaf)
    (a : Finset Leaf) (h : t p = some a) :
    (witness t valid).IsLCA p.val (original t a (Or.inr ⟨p,h⟩)) := by
  constructor
  · intro x hx
    exact (leaf_below _ x).mpr (valid.1 p a h hx)
  · intro v hv
    have hs : p.val ⊆ v.val.mask := fun x hx => (leaf_below v x).mp (hv x hx)
    rcases v.property with ⟨hf,side⟩ | ⟨q,hq,e⟩
    · rcases hf with ⟨x,hx⟩ | ⟨q,hq⟩
      · have hc := card_le_card hs
        simp [p.property,hx] at hc
      · have he := valid.2 _ _ hq p a h hs
        by_cases ha : v.val.mask ⊆ a
        · have ea := Subset.antisymm ha he
          exact Or.inl (show (⟨a,false⟩ : Copy Leaf) = v.val from
            (show ∀ c : Copy Leaf, c.mask = a → c.side = false → ⟨a,false⟩ = c by
              rintro ⟨b,d⟩ rfl rfl
              rfl) _ ea side)
        · exact Or.inr ⟨he,ha⟩
    · have hpq : p = q := Subtype.ext
        (eq_of_subset_of_card_le (e ▸ hs) (by rw [p.property, q.property]))
      simp [hpq,hq] at h

private theorem absent_no_lca (valid : Closed t) (p : PairMask Leaf) (h : t p = none) :
    ¬ ∃ v, (witness t valid).IsLCA p.val v := by
  rintro ⟨v,hv⟩
  have hs : p.val ⊆ v.val.mask := fun x hx => (leaf_below v x).mp (hv.1 x hx)
  have e (b : Bool) : v.val = (twin t p h b).val := by
    have hb : v ≤ twin t p h b := hv.2 fun x hx =>
      (leaf_below (twin t p h b) x).mpr hx
    exact (show v.val = (twin t p h b).val ∨ v.val.mask ⊂ p.val from hb).resolve_right
      fun k => k.2 hs
  have bad : false = true := congrArg Copy.side ((e false).symm.trans (e true))
  contradiction

/-- The vertex set has one copy of each retained cluster and two copies of each missing pair. -/
theorem table_realization (t : MaskTable Leaf) :
    Closed t ↔ ∃ G : DAG Leaf, G.table = t := by
  constructor
  · intro valid
    refine ⟨witness t valid, ?_⟩
    funext p
    cases h : t p with
    | some a =>
      exact (row_spec _ p a).mpr ⟨_, supported_lca valid p a h,
        witness_mask valid (original t a (Or.inr ⟨p,h⟩))⟩
    | none => simp [DAG.table, absent_no_lca valid p h]
  · rintro ⟨G,rfl⟩
    exact table_closed G

end Regularization
