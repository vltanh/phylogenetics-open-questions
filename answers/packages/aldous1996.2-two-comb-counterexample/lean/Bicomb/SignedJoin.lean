module

public import Bicomb.PascalLift

@[expose] public noncomputable section

namespace Bicomb.Lift
open scoped Classical

variable {x a b c : Labels} {t u : Hierarchy}

/-- Joint mass on a fixed survivor, by insertion. This is linear also for signed laws. -/
def cut (p : Law) (c x : Labels) (t : Hierarchy) : ℝ :=
  ∑ g ∈ trees c, ∑ d ∈ t, p (x ∪ c) (graft t c d g)

theorem cut_congr {p q : Law} (ht : Binary x t) (hd : Disjoint x c)
    (h : ∀ v, Binary (x ∪ c) v → p (x ∪ c) v = q (x ∪ c) v) :
    cut p c x t = cut q c x t :=
  Finset.sum_congr rfl fun _ hg => Finset.sum_congr rfl fun _ hv =>
    h _ (binary_graft ht (mem_trees.mp hg) hd hv)

theorem cut_add (p q : Law) (c x : Labels) (t : Hierarchy) :
    cut (fun a b => p a b + q a b) c x t = cut p c x t + cut q c x t := by
  simp only [cut, Finset.sum_add_distrib]

theorem cut_mul (r : ℝ) (p : Law) (c x : Labels) (t : Hierarchy) :
    cut (fun a b => r * p a b) c x t = r * cut p c x t := by
  simp only [cut, Finset.mul_sum]

theorem cut_prob {p : Law} (hp : ProbabilityLaw p) (ht : Binary x t) (hd : Disjoint x c) :
    cut p c x t = extensionMass p x c t :=
  (extension_sum hp ht hd).symm

/-- Sum the two orientations of a nonempty root split, with an ordered weight. -/
def branch (w : ℕ → ℕ → ℝ) (p q : Law) (x : Labels) (t : Hierarchy) : ℝ :=
  if Binary x t then
    ∑ a ∈ t.filter (fun a => x \ a ∈ t),
      w a.card (x \ a).card * p a (restrictTree t a) * q (x \ a) (restrictTree t (x \ a))
  else 0

variable (w : ℕ → ℕ → ℝ) (p q : Law)

theorem branch_tip (i : ℕ) : branch w p q {i} {{i}} = 0 := by
  simp [branch,Binary.leaf,Finset.sum_filter]

theorem branch_node (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) :
    branch w p q (a ∪ b) (fork a b t u) =
      w a.card b.card * p a t * q b u + w b.card a.card * p b u * q a t := by
  have hne : a ≠ b := by
    intro e
    obtain ⟨i, hi⟩ := Shape.tips ht
    exact Finset.disjoint_left.mp hd hi (e ▸ hi)
  have hb : restrictTree (fork a b t u) b = u := by
    rw [Shape.fork_comm, Shape.restrict_left hu ht hd.symm (Finset.Subset.refl _) (Shape.tips hu),
      restrict_binary_self hu]
  rw [branch,ite_eq_left (Binary.node ht hu hd),complementary_fork ht hu hd,Finset.sum_pair hne,
    Finset.union_sdiff_cancel_left hd,Finset.union_sdiff_cancel_right hd,hb,
    Shape.restrict_left ht hu hd (Finset.Subset.refl _) (Shape.tips ht),restrict_binary_self ht]

theorem branch_exchangeable (hp : Exchangeable p) (hq : Exchangeable q) :
    Exchangeable (branch w p q) := by
  intro x hx h σ
  by_cases hb : Binary x h
  · cases hb with
    | leaf i => simp only [Finset.image_singleton,branch_tip]
    | @node a b t u ht hu hd =>
      have hd' : Disjoint (a.image σ) (b.image σ) := by
        refine Finset.disjoint_left.mpr fun i hi hj => ?_
        obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hj
        exact Finset.disjoint_left.mp hd hj' (σ.injective he ▸ hk)
      have image : (fork a b t u).image (Finset.image σ) =
          fork (a.image σ) (b.image σ) (t.image (Finset.image σ)) (u.image (Finset.image σ)) := by
        simp only [fork,Finset.image_insert,Finset.image_union]
      rw [image,Finset.image_union,branch_node w p q ht hu hd,
        branch_node w p q (binary_image ht σ) (binary_image hu σ) hd',
        hp a (Shape.tips ht),hp b (Shape.tips hu),hq a (Shape.tips ht),hq b (Shape.tips hu)]
      simp only [Finset.card_image_of_injective _ σ.injective]
  · simp [branch,hb,mt (binary_image_iff x h σ).mp hb]

def total (p : Law) (c : Labels) : ℝ := ∑ g ∈ trees c, p c g

theorem cut_branch_tip (i : ℕ) (hd : Disjoint {i} c) :
    cut (branch w p q) c {i} {{i}} =
      w 1 c.card * p {i} {{i}} * total q c + w c.card 1 * total p c * q {i} {{i}} := by
  unfold cut total
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.sum_singleton,graft_root (Binary.leaf i),
    branch_node w p q (Binary.leaf i) (mem_trees.mp hg) hd,Finset.card_singleton]

theorem cut_branch (ht : Binary a t) (hu : Binary b u) (hab : Disjoint a b)
    (hd : Disjoint (a ∪ b) c) :
    cut (branch w p q) c (a ∪ b) (fork a b t u) =
      (w (a.card+b.card) c.card * p (a ∪ b) (fork a b t u) * total q c +
       w c.card (a.card+b.card) * total p c * q (a ∪ b) (fork a b t u)) +
      (w (a.card+c.card) b.card * cut p c a t * q b u +
       w b.card (a.card+c.card) * p b u * cut q c a t) +
      (w a.card (b.card+c.card) * p a t * cut q c b u +
       w (b.card+c.card) a.card * cut p c b u * q a t) := by
  obtain ⟨ha,hb⟩ := Finset.disjoint_union_left.mp hd
  unfold cut total
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hg' := mem_trees.mp hg
  conv_lhs => arg 1; rw [fork]
  rw [Finset.sum_insert (root_notMem_children ht hu hab),
    Finset.sum_union (child_disjoint ht hu hab),graft_root (Binary.node ht hu hab),
    branch_node w p q (Binary.node ht hu hab) hg' hd, Finset.card_union_of_disjoint hab,
    ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [graft_left ht hu hab hi,show a ∪ b ∪ c = a ∪ c ∪ b by ac_rfl,
      branch_node w p q (binary_graft ht hg' ha hi) hu
        (Finset.disjoint_union_left.mpr ⟨hab,hb.symm⟩), Finset.card_union_of_disjoint ha]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [graft_right ht hu hab hi,Finset.union_assoc,
      branch_node w p q ht (binary_graft hu hg' hb hi)
        (Finset.disjoint_union_right.mpr ⟨hab,ha⟩), Finset.card_union_of_disjoint hb]

end Bicomb.Lift
