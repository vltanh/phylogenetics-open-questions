import CompatibleClades
import TripleVariance
import PairedRotations

namespace ConditionalColless.Grafting
open Finset Subsets

/-- Collapsing a clade to a single taxon preserves positivity of the size
of every surviving child. -/
theorem Plan.blocks_positive {K D} (p : Plan D K) (w : ℕ→ℕ) (positive : ∀ i∈D,0<w i) :
    ∀ b∈p.blocks w, ∀ x∈b.children,0<b.weight x := by
  induction p generalizing w with
  | star X h => simpa only [Plan.blocks,List.mem_singleton,forall_eq] using positive
  | @grow oldD _ prior s h clean _ _ ih =>
    have children : s.taxa ⊆ s.expand oldD := by rw [Site.expand,if_pos h]; exact subset_union_right
    have old (x) (hx : x∈oldD) : 0<s.weights w x := by
      by_cases e : x=s.anchor
      · subst x
        simp only [Site.weights,if_pos rfl]
        exact Finset.sum_pos' (fun i _ => Nat.zero_le _) ⟨s.anchor,s.anchor_mem,positive _ (children s.anchor_mem)⟩
      · simpa only [Site.weights,if_neg e] using positive x (s.expand_contains _ hx)
    intro b mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact fun x hx => positive x (children hx)
    · exact ih _ old _ mem

/-- The iff for the variance of the actual clade-conditioned PDA law. -/
theorem compatible_variance_zero (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne : D.Nonempty)
    (comp : Compatible K) (w : ℕ→ℕ) (pos : ∀ i∈D,0<w i) :
    globalVariance K D ne w = 0 ↔
      ∀ b∈(resolutionPlan K D ne comp).blocks w, b.children.card≤2 ∨
        (b.children.card=3 ∧ ∃ v, ∀ i∈b.children,b.weight i=v) := by
  let p := resolutionPlan K D ne comp
  have transferred : globalVariance K D ne w = var (configScore (p.blocks w)) :=
    (compatible_hierarchy_moments K D ne comp w).2.trans (explicit_hierarchy_moments _).2.symm
  rw [transferred]
  exact hierarchy_variance_zero _ (p.blocks_positive w pos)

/-- Each degree-four-or-higher vertex supplies its own polynomial lower bound
on the variance of the whole sample, even in the presence of other polytomies. -/
theorem compatible_variance_lower (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne : D.Nonempty)
    (comp : Compatible K) (w : ℕ→ℕ) (pos : ∀ i∈D,0<w i) (b : Block)
    (member : b∈(resolutionPlan K D ne comp).blocks w) (four : 4≤b.children.card) :
    ∃ i∈b.children, ∃ j∈b.children.erase i,
      (∀ x∈b.children,b.weight i≤b.weight x) ∧ (∀ x∈b.children.erase i,b.weight j≤b.weight x) ∧
      (weight b.weight b.children-b.weight j)^2 ≤
        2*(2*(b.children.card:ℚ)-3)*(2*(b.children.card:ℚ)-5)*globalVariance K D ne w := by
  let p := resolutionPlan K D ne comp
  let bs := p.blocks w
  let v := fun t : Block => variance (state t.weight t.children)
  have nonneg (t : Block) : 0≤v t := by dsimp [v,variance,mass]; positivity
  have total : globalVariance K D ne w=(bs.map v).sum := by
    rw [(compatible_hierarchy_moments K D ne comp w).2]
    congr 1
    apply List.map_congr_left
    intro t _
    rw [show v t=grouped t.children t.children (localNoise t.weight)/N t.children.card from
      state_variance _ _ t.positive,grouped_explicit]
  have localBound : v b≤(bs.map v).sum := by
    exact List.single_le_sum (by simpa using fun u (_ : u∈bs)=>nonneg u) _ (List.mem_map_of_mem member)
  obtain ⟨i,hi,j,hj,low,second,bound⟩ := paired_rotation_bound _ _ four (p.blocks_positive w pos b member)
  have d : (4:ℚ)≤b.children.card := by exact_mod_cast four
  have factor : 0≤2*(2*(b.children.card:ℚ)-3)*(2*(b.children.card:ℚ)-5) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  rw [total]
  exact ⟨i,hi,j,hj,low,second,bound.trans (mul_le_mul_of_nonneg_left localBound factor)⟩

end ConditionalColless.Grafting
