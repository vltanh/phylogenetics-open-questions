module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace LengthPriors

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- A simple directed acyclic graph presented by its arcs and a topological rank. -/
structure ArcChart (V E : Type*) where
  tail : E → V
  head : E → V
  simple : Function.Injective (fun e => (tail e, head e))
  rank : V → ℕ
  increases : ∀ e, rank (tail e) < rank (head e)

variable (N : ArcChart V E)

def incident (v : V) : Finset E := univ.filter fun e => N.tail e = v ∨ N.head e = v

omit [DecidableEq E] in
theorem mem_incident {e : E} {v : V} :
    e ∈ incident N v ↔ N.tail e = v ∨ N.head e = v := by simp [incident]

theorem overlap_one {u v : V} (hne : u ≠ v) :
    ((incident N u) ∩ (incident N v)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_inter, mem_incident] at ha hb
  have a_lt := N.increases a
  have b_lt := N.increases b
  apply N.simple
  rcases ha with ⟨h₁ | h₁, h₂ | h₂⟩ <;> rcases hb with ⟨h₃ | h₃, h₄ | h₄⟩ <;> grind

/-- Averaging any topological rank over a finite automorphism group produces
    an automorphism-invariant rank strictly increasing along all arcs. -/
def invariantRank {G : Type*} [Group G] [Fintype G] [MulAction G V] (_ : G) (v : V) : ℕ :=
  ∑ h : G, N.rank (h • v)

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem invariantRank_smul {G : Type*} [Group G] [Fintype G] [MulAction G V]
    (g : G) (v : V) : invariantRank N g (g • v) = invariantRank N g v := by
  simpa [invariantRank, mul_smul] using Equiv.sum_comp (Equiv.mulRight g) (fun h : G => N.rank (h • v))

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem invariantRank_lt {G : Type*} [Group G] [Fintype G] [MulAction G V] [MulAction G E]
    (tail : ∀ h : G, ∀ e, N.tail (h • e) = h • N.tail e)
    (head : ∀ h : G, ∀ e, N.head (h • e) = h • N.head e) (g : G) (e : E) :
    invariantRank N g (N.tail e) < invariantRank N g (N.head e) := by
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro h _
  simpa [tail, head] using N.increases (h • e)

/-- Number of independent coordinate equalities imposed by a permutation. -/
def defect (p : Equiv.Perm E) := p.support.card - p.cycleType.card

theorem support_le_twice_defect (p : Equiv.Perm E) :
    p.support.card ≤ 2 * defect p := by
  have all : ∀ s : Multiset ℕ, (∀ i ∈ s, 2 ≤ i) → 2 * s.card ≤ s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro h
      have h₁ := h a (by simp)
      have h₂ := ih (fun i hi => h i (by simp [hi]))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  have h := all p.cycleType (fun _ => Equiv.Perm.two_le_of_mem_cycleType)
  rw [Equiv.Perm.sum_cycleType] at h
  unfold defect
  omega

variable {G : Type*} [Group G] [Fintype G] [MulAction G V] [MulAction G E]
variable (tail : ∀ h : G, ∀ e, N.tail (h • e) = h • N.tail e)
variable (head : ∀ h : G, ∀ e, N.head (h • e) = h • N.head e)
variable (degree : ∀ g : G, ∀ v : V, g • v ≠ v → (incident N v).card = 3)

def arcPerm (g : G) : Equiv.Perm E := MulAction.toPerm g

include tail head

omit [Fintype G] in
theorem incident_moved (g : G) (v : V) (hv : g • v ≠ v) :
    incident N v ⊆ (arcPerm (E := E) g).support := by
  intro e he
  rw [Equiv.Perm.mem_support]
  intro fix
  change g • e = e at fix
  obtain h | h := (mem_incident N).mp he
  · exact hv (by simpa [fix, h] using (tail g e).symm)
  · exact hv (by simpa [fix, h] using (head g e).symm)

omit [DecidableEq E] in
theorem disjoint_neighbors (g : G) (v : V) (hv : g • v ≠ v) :
    Disjoint (incident N v) (incident N (g • v)) := by
  apply Finset.disjoint_left.mpr
  intro e he hge
  have lt := invariantRank_lt N tail head g e
  have eq := invariantRank_smul N g v
  rcases (mem_incident N).mp he with h | h <;> rcases (mem_incident N).mp hge with hh | hh <;> grind

include degree

theorem moved_pair (g : G) (v : V) (hv : g • v ≠ v) :
    (incident N v ∪ incident N (g • v)).card = 6 ∧
    incident N v ∪ incident N (g • v) ⊆ (arcPerm (E := E) g).support := by
  have hg : g • (g • v) ≠ g • v := fun eq => hv ((MulAction.injective g) eq)
  refine ⟨?_, Finset.union_subset (incident_moved N tail head g v hv)
    (incident_moved N tail head g _ hg)⟩
  rw [Finset.card_union_of_disjoint (disjoint_neighbors N tail head g v hv),
    degree g _ hv, degree g _ hg]

theorem cubic_lower (g : G) (v : V) (hv : g • v ≠ v) :
    3 ≤ defect (arcPerm (E := E) g) := by
  obtain ⟨hc, hs⟩ := moved_pair N tail head degree g v hv
  have one := Finset.card_le_card hs
  have two := support_le_twice_defect (arcPerm (E := E) g)
  omega

/-- At defect three every moved vertex belongs to a single transposed pair. -/
theorem cubic_only_pair (g : G) (v : V) (hv : g • v ≠ v)
    (hd : defect (arcPerm (E := E) g) = 3) (w : V) (hw : g • w ≠ w) :
    w = v ∨ w = g • v := by
  by_contra! h
  obtain ⟨hc, hs⟩ := moved_pair N tail head degree g v hv
  have bound := support_le_twice_defect (arcPerm (E := E) g)
  have same := Finset.eq_of_subset_of_card_le hs (by omega)
  have sub := incident_moved N tail head g w hw
  rw [← same] at sub
  have a := overlap_one N h.1
  have b := overlap_one N h.2
  have c := Finset.card_union_le (incident N w ∩ incident N v) (incident N w ∩ incident N (g • v))
  rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr sub, degree g w hw] at c
  omega

theorem pair_is_cubic (g : G) (v : V) (hv : g • v ≠ v)
    (only : ∀ w : V, g • w ≠ w → w = v ∨ w = g • v) :
    defect (arcPerm (E := E) g) = 3 := by
  have hgv : g • (g • v) ≠ g • v := fun h => hv (MulAction.injective g h)
  have hggv : g • (g • v) = v := by
    have hgg : g • (g • (g • v)) ≠ g • (g • v) := fun h => hgv (MulAction.injective g h)
    exact (only _ hgg).resolve_right hgv
  have invol : ∀ w : V, g • (g • w) = w := by
    intro w
    by_cases hw : g • w = w
    · rw [hw, hw]
    rcases only w hw with rfl | rfl
    · exact hggv
    · rw [hggv]
  have involE : (arcPerm (E := E) g)^2 = 1 := by
    ext e
    apply N.simple
    change (N.tail (g • (g • e)), N.head (g • (g • e))) = _
    simp [tail, head, invol]
  obtain ⟨hc, hs⟩ := moved_pair N tail head degree g v hv
  have rev : (arcPerm (E := E) g).support ⊆ incident N v ∪ incident N (g • v) := by
    intro e he
    by_contra hh
    simp only [Finset.mem_union, mem_incident, not_or] at hh
    have ht : g • N.tail e = N.tail e := by
      by_contra! h
      exact (only _ h).elim hh.1.1 hh.2.1
    have hh' : g • N.head e = N.head e := by
      by_contra! h
      exact (only _ h).elim hh.1.2 hh.2.2
    apply (Equiv.Perm.mem_support.mp he)
    apply N.simple
    change (N.tail (g • e), N.head (g • e)) = _
    simp [tail, head, ht, hh']
  have cnt : (arcPerm (E := E) g).support.card = 6 := (congrArg Finset.card (Finset.Subset.antisymm rev hs)).trans hc
  have hsum := (arcPerm (E := E) g).sum_cycleType
  have shape := Equiv.Perm.cycleType_of_pow_prime_eq_one involE
  conv_lhs at hsum => rw [shape, Multiset.sum_replicate]
  simp only [nsmul_eq_mul, Nat.cast_id] at hsum
  unfold defect
  omega

omit degree [DecidableEq E] in
/-- Distinct vertices at the same invariant rank share no incident arc. -/
theorem disjoint_equal_rank (g : G) {u v : V} (hne : u ≠ v)
    (heq : invariantRank N g u = invariantRank N g v) :
    Disjoint (incident N u) (incident N v) := by
  apply Finset.disjoint_left.mpr
  intro e hu hv
  have lt := invariantRank_lt N tail head g e
  rcases (mem_incident N).mp hu with h | h <;> rcases (mem_incident N).mp hv with hh | hh <;> grind

theorem small_support_involutive (g : G)
    (small : (arcPerm (E := E) g).support.card < 9) (w : V) : g • (g • w) = w := by
  by_contra h
  have hw : g • w ≠ w := fun e => h (by rw [e,e])
  have h1 : g • (g • w) ≠ g • w := fun e => hw (MulAction.injective g e)
  have h2 : g • (g • (g • w)) ≠ g • (g • w) := fun e => h1 (MulAction.injective g e)
  have r := invariantRank_smul N g w
  have rr := invariantRank_smul N g (g • w)
  obtain ⟨c, sub⟩ := moved_pair N tail head degree g w hw
  have sub' := Finset.union_subset sub (incident_moved N tail head g _ h2)
  have a := Finset.card_le_card sub'
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨disjoint_equal_rank N tail head g (Ne.symm h) (rr.trans r).symm,
     disjoint_equal_rank N tail head g h1.symm rr.symm⟩), c, degree g _ h2] at a
  omega

omit degree [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype G] in
theorem involutive_arcs (g : G) (inv : ∀ v : V, g • (g • v) = v) :
    (arcPerm (E := E) g)^2 = 1 := by
  ext e
  apply N.simple
  change (N.tail (g • (g • e)), N.head (g • (g • e))) = _
  simp [tail, head, inv]

theorem nontwin_support_ge_eight (g : G) (v w : V) (hv : g • v ≠ v)
    (hw : g • w ≠ w) (h₁ : w ≠ v) (h₂ : w ≠ g • v) :
    8 ≤ (arcPerm (E := E) g).support.card := by
  by_contra! small
  have inv := involutive_arcs N tail head g (small_support_involutive N tail head degree g (by omega))
  have shape := Equiv.Perm.cycleType_of_pow_prime_eq_one inv
  have sum := (arcPerm (E := E) g).sum_cycleType
  conv_lhs at sum => rw [shape, Multiset.sum_replicate]
  simp only [nsmul_eq_mul, Nat.cast_id] at sum
  have low := cubic_lower N tail head degree g v hv
  have eq : defect (arcPerm (E := E) g) = 3 := by unfold defect at *; omega
  exact (cubic_only_pair N tail head degree g v hv eq w hw).elim h₁ h₂

end LengthPriors
