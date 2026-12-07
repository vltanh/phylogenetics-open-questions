module
public import LCAMatroids.Model
import all LCAMatroids.Model
public section

namespace LCAMatroidsDraft

open Finset

variable {X V W : Type*} [DecidableEq X] [PartialOrder V] [PartialOrder W]

private theorem weak_trans (G : View X V) {p q r : Label X}
    (hpq : Weak G p q) (hqr : Weak G q r) : Weak G p r := by
  obtain ⟨u, v, hu, hv, huv⟩ := hpq
  obtain ⟨v', w, hv', hw, hvw⟩ := hqr
  have heq : v = v' := Option.some.inj (hv.symm.trans hv')
  exact ⟨u, w, hu, hw, huv.trans (heq.symm ▸ hvw)⟩

private theorem weak_candidate (G : View X V) {a : Finset (Arc X)} (h : Realizes G a) :
    Candidate a (Weak G) := by
  refine ⟨fun p q hpq => (h.2 p q hpq).1, fun _ _ _ => weak_trans G, ?_, ?_⟩
  · intro p hp
    obtain ⟨v, hv⟩ := h.1 p hp
    exact ⟨v, v, hv, hv, le_rfl⟩
  · intro p q hp hall
    obtain ⟨u, hu⟩ := h.1 p hp
    obtain ⟨x, hx⟩ := Finset.card_pos.mp p.property.1
    obtain ⟨r, ⟨vr, v, hvr, hv, _⟩, hxr⟩ := hall x hx
    refine ⟨u, v, hu, hv, ((G.lcaSpec p u).mp hu).2 v ?_⟩
    intro y hy
    obtain ⟨s, ⟨w, v', hw, hv', hwv⟩, hys⟩ := hall y hy
    have heq : v' = v := Option.some.inj (hv'.symm.trans hv)
    exact (((G.lcaSpec s w).mp hw).1 y hys).trans (heq ▸ hwv)

private theorem raw_reach_mono {a b : Finset (Arc X)} (hsub : a ⊆ b) {p q : Label X}
    (hpq : Relation.ReflTransGen (Raw a) p q) : Relation.ReflTransGen (Raw b) p q := by
  induction hpq with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact ih.tail (hsub he)

private theorem raw_reach_plus {a : Finset (Arc X)} {p q : Label X}
    (hp : Supported a p) (hpq : Relation.ReflTransGen (Raw a) p q) : Plus a p q := by
  intro rel hrel
  induction hpq with
  | refl => exact hrel.2.2.1 p hp
  | @tail v w _ he ih => exact hrel.2.1 p v w ih (hrel.1 v w he)

/-- A realizable same-closure subset also fits the original ground view. -/
theorem same_closure_realizes_in_ground_view
    (G : View X V) (H : View X W) (ground sub : Finset (Arc X))
    (hground : Realizes G ground) (hsub : sub ⊆ ground)
    (hsame : SameClosure ground sub) (hreal : Realizes H sub) :
    Realizes G sub := by
  constructor
  · intro p hp
    apply hground.1 p
    rcases hp with hs | ⟨q, hq⟩ | ⟨q, hq⟩
    · exact Or.inl hs
    · exact Or.inr (Or.inl ⟨q, hsub hq⟩)
    · exact Or.inr (Or.inr ⟨q, hsub hq⟩)
  · intro p q hpq
    obtain ⟨hweak, hret⟩ := hground.2 p q (hsub hpq)
    refine ⟨hweak, ?_⟩
    constructor
    · intro h
      exact hret.mp (raw_reach_mono hsub h)
    · intro h
      have hretG := hret.mpr h
      have hplusG := raw_reach_plus (Or.inr (Or.inr ⟨p, hsub hpq⟩)) hretG
      have hweakH := (hsame q p).mp hplusG (Weak H) (weak_candidate H hreal)
      exact (hreal.2 p q hpq).2.mpr hweakH

/-- The independent column choices satisfy basis exchange. -/
theorem partition_basis_exchange (ground a b : Finset (Arc X))
    (ha : PartitionBasis ground a) (hb : PartitionBasis ground b) (e : Arc X)
    (he : e ∈ a \ b) :
    ∃ f ∈ b \ a, PartitionBasis ground (insert f (a.erase e)) := by
  classical
  obtain ⟨hea, heb⟩ := Finset.mem_sdiff.mp he
  let q := e.2
  have hq : q.val.card = 2 := ha.2.1 e hea
  have hea' : e ∈ Column a q := Finset.mem_filter.mpr ⟨hea, rfl⟩
  have hca := ha.2.2 q hq
  have hcb := hb.2.2 q hq
  have hnone : ¬ (External ground q).Nonempty := by
    intro hex
    have hext : e ∈ External ground q := (if_pos hex ▸ hca) ▸ hea'
    have hbq : e ∈ Column b q := (if_pos hex ▸ hcb).symm ▸ hext
    exact heb (Finset.mem_filter.mp hbq).1
  rw [ite_eq_right hnone] at hca hcb
  have hqpos : 0 < (Column a q).card := Finset.card_pos.mpr ⟨e, hea'⟩
  have haone : (Column a q).card = 1 := by omega
  have hbone : (Column b q).card = 1 := hcb.trans (hca.symm.trans haone)
  obtain ⟨f, hfb'⟩ := Finset.card_pos.mp (by omega : 0 < (Column b q).card)
  obtain ⟨hfb, hfq⟩ := Finset.mem_filter.mp hfb'
  have haq : Column a q = {e} := by
    symm
    exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hea') (by simp [haone])
  have hfa : f ∉ a := by
    intro hf
    have hfcol : f ∈ Column a q := Finset.mem_filter.mpr ⟨hf, hfq⟩
    have hfe : f = e := Finset.mem_singleton.mp (haq ▸ hfcol)
    exact heb (hfe ▸ hfb)
  let changed := insert f (a.erase e)
  refine ⟨f, Finset.mem_sdiff.mpr ⟨hfb, hfa⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hez
    · exact hb.1 hfb
    · exact ha.1 (Finset.mem_erase.mp hez).2
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hez
    · exact hb.2.1 _ hfb
    · exact ha.2.1 z (Finset.mem_erase.mp hez).2
  · intro r hr
    by_cases hrq : r = q
    · subst r
      have hz : Column changed q = {f} := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzc, hzq⟩ := Finset.mem_filter.mp hz
          rcases Finset.mem_insert.mp hzc with rfl | hza
          · simp
          · obtain ⟨hze, hza⟩ := Finset.mem_erase.mp hza
            have hcol : z ∈ Column a q := Finset.mem_filter.mpr ⟨hza, hzq⟩
            exact (hze (Finset.mem_singleton.mp (haq ▸ hcol))).elim
        · intro hz
          obtain rfl := Finset.mem_singleton.mp hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hfq⟩
      rw [ite_eq_right hnone, hz, Finset.card_singleton, ← hca, haone]
    · have hz : Column changed r = Column a r := by
        ext z
        simp only [Column, changed, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hza⟩, hzr⟩
          · exact (hrq (hzr.symm.trans hfq)).elim
          · exact ⟨hza, hzr⟩
        · rintro ⟨hza, hzr⟩
          exact ⟨Or.inr ⟨fun hze => hrq (hzr.symm.trans (congrArg Prod.snd hze)), hza⟩, hzr⟩
      rw [hz]
      exact ha.2.2 r hr

/-- The root, pair, and singleton inclusion order has incomparable pair LCAs. -/
theorem arbitrary_size_positive_networks [Fintype X] (hn : 3 ≤ Fintype.card X) :
    ∃ G : View X (PairVertex X),
      (∃ root : PairVertex X, ∀ v, v ≤ root) ∧
      PairIncomparable G ∧ ∀ p : Label X, ∃ v, G.lca p = some v := by
  let vertex (p : Label X) : PairVertex X := ⟨p.val, Finset.card_pos.mp p.property.1, Or.inl p.property.2⟩
  let leaf (x : X) : PairVertex X := ⟨{x}, Finset.singleton_nonempty _, Or.inl (by simp)⟩
  let G : View X (PairVertex X) := {
    leaf := ⟨leaf, fun x y eq => Finset.singleton_injective (congrArg Subtype.val eq)⟩
    leafMinimal := by
      intro x v hv
      apply Subtype.ext
      obtain ⟨y, hy⟩ := v.property.1
      have hxy : y = x := Finset.mem_singleton.mp (hv hy)
      exact Finset.Subset.antisymm hv (Finset.singleton_subset_iff.mpr (hxy ▸ hy))
    lca := fun p => some (vertex p)
    lcaSpec := by
      intro p v
      constructor
      · rintro h
        have heq := Option.some.inj h
        subst v
        exact ⟨fun x hx => Finset.singleton_subset_iff.mpr hx,
          fun w hw x hx => Finset.singleton_subset_iff.mp (hw x hx)⟩
      · rintro ⟨hall, hleast⟩
        congr 1
        apply Subtype.ext
        exact Finset.Subset.antisymm (fun x hx => Finset.singleton_subset_iff.mp (hall x hx))
          (hleast (vertex p) fun x hx => Finset.singleton_subset_iff.mpr hx) }
  have hroot : (Finset.univ : Finset X).Nonempty := Finset.card_pos.mp (by simpa using (by omega : 0 < Fintype.card X))
  let root : PairVertex X := ⟨Finset.univ, hroot, Or.inr rfl⟩
  refine ⟨G, ⟨root, fun v => Finset.subset_univ v.val⟩, ?_, fun p => ⟨vertex p, rfl⟩⟩
  intro p q hp hq hne hw
  obtain ⟨v, w, hv, hw, hvw⟩ := hw
  have hveq : vertex p = v := Option.some.inj hv
  have hweq : vertex q = w := Option.some.inj hw
  subst v
  subst w
  apply hne
  apply Subtype.ext
  exact Finset.eq_of_subset_of_card_le hvw (by omega)

end LCAMatroidsDraft
