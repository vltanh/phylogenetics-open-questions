module
public import CanonicalConflicts.Model
import all CanonicalConflicts.Model
public section

namespace CanonicalConflictsDraft

open Finset

variable {X : Type*} [DecidableEq X]

private theorem support_mono {r s : Finset (Arc X)} (h : r ⊆ s) {p : Label X}
    (hp : Support r p) : Support s p := by
  rcases hp with hp | ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl ⟨q, h hq⟩)
  · exact Or.inr (Or.inr ⟨q, h hq⟩)

private theorem plus_mono {r s : Finset (Arc X)} (h : r ⊆ s) {p q : Label X}
    (hpq : Plus r p q) : Plus s p q := by
  intro t ht
  apply hpq t
  exact ⟨fun a b hab => ht.1 a b (h hab), ht.2.1,
    fun a ha => ht.2.2.1 a (support_mono h ha),
    fun a b ha hab => ht.2.2.2 a b (support_mono h ha) hab⟩

private theorem reach_mono {r s : Finset (Arc X)} (h : r ⊆ s) {p q : Label X}
    (hpq : Reach r p q) : Reach s p q := by
  induction hpq with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact ih.tail (h he)

private theorem reach_plus {r : Finset (Arc X)} {p q : Label X}
    (hp : Support r p) (hpq : Reach r p q) : Plus r p q := by
  intro t ht
  induction hpq with
  | refl => exact ht.2.2.1 p hp
  | @tail a b _ he ih => exact ht.2.1 p a b ih (ht.1 a b he)

private theorem kept_iff {r : Finset (Arc X)} {p q : Label X} :
    Raw (CanonicalKept r) p q ↔ Raw r p q ∧ (Plus r q p → Reach r q p) := by
  classical
  simp [Raw, CanonicalKept]

private theorem kept_subset (r : Finset (Arc X)) : CanonicalKept r ⊆ r := by
  classical
  exact Finset.filter_subset _ _

private theorem keep_return_path {r : Finset (Arc X)} {p q : Label X} (hpq : Reach r p q) :
    Reach r q p → Reach (CanonicalKept r) p q := by
  induction hpq with
  | refl => exact fun _ => Relation.ReflTransGen.refl
  | @tail a b ha hab ih =>
    intro hbp
    have hba : Reach r b a := hbp.trans ha
    have hap : Reach r a p := (Relation.ReflTransGen.single hab).trans hbp
    exact (ih hap).tail (kept_iff.mpr ⟨hab, fun _ => hba⟩)

/-- Keeping the raw edges with compatible reverse reachability gives the greatest fit. -/
theorem canonical_kept_is_greatest (r : Finset (Arc X)) :
    CanonicalRealizes r (CanonicalKept r) ∧
      ∀ s, CanonicalRealizes r s → s ⊆ CanonicalKept r := by
  refine ⟨⟨kept_subset r, ?_⟩, ?_⟩
  · intro p q h
    obtain ⟨hraw, hback⟩ := kept_iff.mp h
    constructor
    · intro hr
      exact reach_plus (Or.inr (Or.inr ⟨p, hraw⟩)) (reach_mono (kept_subset r) hr)
    · intro hc
      exact keep_return_path (hback hc) (Relation.ReflTransGen.single hraw)
  · intro s hs e he
    exact kept_iff.mpr ⟨hs.1 he, fun hp => reach_mono hs.1 ((hs.2 _ _ he).mpr hp)⟩

/-- Any admissible subset of a residual relation omits at least one core edge. -/
theorem proof_core_blocks_residual_subsets (r c : Finset (Arc X)) (e : Arc X)
    (hc : ProofCore r c e) :
    ∀ s, s ⊆ r → Admissible s → ¬ c ⊆ s := by
  intro s hs had hcs
  have he : Raw s e.1 e.2 := hcs hc.2.1
  rcases hc.2.2 with hdest | hback
  · exact hdest.1 (had.1 _ _ he hdest.2)
  · exact hback.2 (reach_mono hs (had.2 _ _ he (plus_mono hcs hback.1)))

/-- A finite residual with a designated bad edge has an inclusion-minimal core for that edge. -/
theorem fixed_edge_core_exists (r : Finset (Arc X)) (e : Arc X) (he : e ∈ r)
    (hb : (e.1 ≠ e.2 ∧ e.2.val.card = 1) ∨
      (Plus r e.2 e.1 ∧ ¬ Reach r e.2 e.1)) :
    ∃ c, ProofCore r c e ∧ ∀ d, d ⊂ c → ¬ ProofCore r d e := by
  classical
  let pool := r.powerset.filter fun c => ProofCore r c e
  have hrmem : r ∈ pool := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl _), ⟨Subset.refl _, he, hb⟩⟩
  let sizes := pool.image Finset.card
  have hsizes : sizes.Nonempty := (show pool.Nonempty from ⟨r, hrmem⟩).image _
  let m := sizes.min' hsizes
  have hm : m ∈ sizes := Finset.min'_mem _ _
  obtain ⟨c, hc, hcard⟩ := Finset.mem_image.mp hm
  refine ⟨c, (Finset.mem_filter.mp hc).2, ?_⟩
  intro d hdc hd
  have hdmem : d ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hd.1, hd⟩
  have hmin : m ≤ d.card := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hdmem)
  exact (not_lt_of_ge (hcard ▸ hmin)) (Finset.card_lt_card hdc)

/-- Deleting one edge of a conflict exhausts all alternatives within the larger budget. -/
theorem conflict_branch_exact (r c : Finset (Arc X)) (e : Arc X)
    (hc : ProofCore r c e) (k : Nat) :
    (∃ s, s ⊆ r ∧ Admissible s ∧ r.card ≤ s.card + (k + 1)) ↔
      ∃ f ∈ c, ∃ s, s ⊆ r.erase f ∧ Admissible s ∧
        (r.erase f).card ≤ s.card + k := by
  classical
  constructor
  · rintro ⟨s, hs, had, hbudget⟩
    have hdiff := proof_core_blocks_residual_subsets r c e hc s hs had
    obtain ⟨f, hfc, hfs⟩ := Finset.not_subset.mp hdiff
    have herase : s ⊆ r.erase f := fun a ha =>
      Finset.mem_erase.mpr ⟨fun h => hfs (h ▸ ha), hs ha⟩
    refine ⟨f, hfc, s, herase, had, ?_⟩
    have hcard := Finset.card_erase_add_one (hc.1 hfc)
    omega
  · rintro ⟨f, hfc, s, hs, had, hbudget⟩
    refine ⟨s, hs.trans (Finset.erase_subset _ _), had, ?_⟩
    have hcard := Finset.card_erase_add_one (hc.1 hfc)
    omega

end CanonicalConflictsDraft
