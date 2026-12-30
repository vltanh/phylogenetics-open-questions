module

public import Bicomb.MarkedLaw
public import Bicomb.Observed

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

theorem allocated_represents {x : Labels} {l : List ℕ} (hl : l ∈ orders x) (a : Labels) :
    Represents x (allocate a l) (l.filter fun i => decide (i ∈ a))
      (l.filter fun i => decide (i ∉ a)) := by
  obtain ⟨hn, rfl⟩ := mem_orders.mp hl
  refine ⟨hn.filter _, hn.filter _, ?_, ?_, rfl⟩
  · rw [Finset.disjoint_left]
    intro i hi
    simp at hi
    simp [hi.2]
  · ext i
    by_cases hi : i ∈ a <;> simp [hi]

theorem allocation_history {x : Labels} {l : List ℕ} (hl : l ∈ orders x) (a : Labels) :
    ∃ w ∈ histories x, tree w = allocate a l :=
  (history_iff_represents _ _).mpr ⟨_, _, allocated_represents hl a⟩

theorem binary_allocate {x : Labels} {l : List ℕ} (hx : x.Nonempty)
    (hl : l ∈ orders x) (a : Labels) : Binary x (allocate a l) := by
  obtain ⟨w, hw, he⟩ := allocation_history hl a
  rw [← he]
  exact binary_history hx hw

theorem allocated_probability (a : Labels) : ProbabilityLaw (allocatedLaw a) := by
  intro x hx
  exact probability_uniform (xs := orders x) (f := allocate a) (fun _ => rfl) (orders_nodup x)
    (fun _ hl => binary_allocate hx hl a) (by rw [orders_length]; exact Nat.factorial_ne_zero _)

theorem allocated_support (a : Labels) : BicombSupport (allocatedLaw a) := by
  intro x _ h hh
  obtain ⟨l, hl, rfl⟩ := uniformMass_mem
    (show uniformMass (orders x) (fun l => allocate a l = h) ≠ 0 from hh)
  exact allocation_history hl a

theorem allocate_map (a : Labels) (l : List ℕ) (σ : Equiv.Perm ℕ) :
    allocate (a.image σ) (l.map σ) = (allocate a l).image (Finset.image σ) := by
  rw [allocate, allocate, ← arms_map, List.filter_map, List.filter_map]
  congr 2 <;> apply List.filter_congr <;> intro i _ <;>
    simp [Finset.mem_image, σ.injective.eq_iff]

theorem allocated_relabel (a x : Labels) (h : Hierarchy) (σ : Equiv.Perm ℕ) :
    allocatedLaw (a.image σ) (x.image σ) (h.image (Finset.image σ)) =
      allocatedLaw a x h := by
  symm
  apply uniformMass_map_perm (orders_map_perm x σ)
  intro l _
  rw [allocate_map]
  exact (Finset.image_injective (Finset.image_injective σ.injective)).eq_iff.symm

theorem allocate_restrict {x s : Labels} {l : List ℕ} (hl : l ∈ orders x)
    (hs : s.Nonempty) (hsx : s ⊆ x) (a : Labels) :
    restrictTree (allocate a l) s = allocate a (l.filter fun i => decide (i ∈ s)) := by
  have hr := allocated_represents hl a
  have he := restrict_markedWord _ _ s (show
    (((l.filter fun i => decide (i ∈ a)).toFinset ∪
      (l.filter fun i => decide (i ∉ a)).toFinset) ∩ s).Nonempty by
      rwa [hr.2.2.2.1, Finset.inter_eq_right.mpr hsx])
  rw [allocate, allocate, ← tree_markedWord, he, tree_markedWord]
  simp only [List.filter_filter, Bool.and_comm]

theorem allocated_sampling (a : Labels) : SamplingConsistent (allocatedLaw a) := by
  intro x s hs hsx t
  rw [mass_uniform (xs := orders x) (f := allocate a) (fun _ => rfl)
    (orders_nodup x) (fun _ hl => binary_allocate (hs.mono hsx) hl a)]
  refine Eq.trans ?_ (uniform_erase_order hsx (fun l => allocate a l = t))
  exact uniformMass_congr fun _ hl => by rw [allocate_restrict hl hs hsx]

theorem allocated_congr {a b x : Labels} (he : ∀ i ∈ x, i ∈ a ↔ i ∈ b) (h : Hierarchy) :
    allocatedLaw a x h = allocatedLaw b x h := by
  apply uniformMass_congr
  intro l hl
  have hx := (mem_orders.mp hl).2
  have ha : allocate a l = allocate b l := by
    unfold allocate
    congr 1 <;> apply List.filter_congr <;> intro i hi <;>
      simp [he i (hx ▸ List.mem_toFinset.mpr hi)]
  rw [ha]

end Bicomb
