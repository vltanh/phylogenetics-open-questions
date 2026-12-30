module

public import Bicomb.RootModel
public import Bicomb.PdaGraft
public import Bicomb.PdaImage

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {x y s c : Labels} {t u g : Hierarchy} {p : Law} {w : ℕ → ℕ → ℝ}

theorem has_tree (hx : x.Nonempty) : ∃ t, Binary x t :=
  ⟨_,binary_order hx (mem_orders.mpr ⟨x.sort_nodup (· ≤ ·),Finset.sort_toFinset _ _⟩)⟩

theorem has_split (s : Labels) {i j : ℕ} (hn : s.card = i+j+2) :
    ∃ x y : Labels, ∃ t u : Hierarchy, Binary x t ∧ Binary y u ∧ Disjoint x y ∧
      x ∪ y = s ∧ x.card = i+1 ∧ y.card = j+1 := by
  obtain ⟨x,hx,hs⟩ := Finset.exists_subset_card_eq (show i+1 ≤ s.card by omega)
  have hsize : (s \ x).card = j+1 := by rw [Finset.card_sdiff_of_subset hx]; omega
  obtain ⟨t,ht⟩ := has_tree (x := x) (Finset.card_pos.mp (by omega))
  obtain ⟨u,hu⟩ := has_tree (x := s \ x) (Finset.card_pos.mp (by omega))
  exact ⟨x,s \ x,t,u,ht,hu,Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hx,hs,hsize⟩

theorem RootWeights.symm (hw : RootWeights p w) (i j : ℕ) : w i j = w j i := by
  obtain ⟨a,b,t,u,ht,hu,hd,_,ha,hb⟩ :=
    has_split _ (Finset.card_range (i+j+2))
  have e := hw ht hu hd
  rw [Finset.union_comm,Shape.fork_comm,hw hu ht hd.symm,ha,hb] at e
  exact e.symm

theorem RootWeights.nonneg (hw : RootWeights p w) (hp : ProbabilityLaw p)
    (i j : ℕ) : 0 ≤ w i j := by
  obtain ⟨a,b,t,u,ht,hu,hd,_,ha,hb⟩ := has_split _ (Finset.card_range (i+j+2))
  have e := (hp _ (Shape.tips (Binary.node ht hu hd))).1 (fork a b t u)
  rw [hw ht hu hd,ha,hb] at e
  exact e

theorem RootWeights.exchangeable (hw : RootWeights p w) (hp : ProbabilityLaw p) :
    Exchangeable p := by
  intro x hx h σ
  by_cases hb : Binary x h
  · cases hb with
    | leaf i => simp only [Finset.image_singleton,leaf_mass hp]
    | @node a b t u ht hu hd =>
      have hd' : Disjoint (a.image σ) (b.image σ) := by
        refine Finset.disjoint_left.mpr fun i hi hj => ?_
        obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hj
        exact Finset.disjoint_left.mp hd hj' (σ.injective he ▸ hk)
      have image : (fork a b t u).image (Finset.image σ) =
          fork (a.image σ) (b.image σ) (t.image (Finset.image σ)) (u.image (Finset.image σ)) := by
        simp only [fork,Finset.image_insert,Finset.image_union]
      rw [image,Finset.image_union,hw ht hu hd,hw (binary_image ht σ) (binary_image hu σ) hd']
      simp only [Finset.card_image_of_injective _ σ.injective]
  · rw [(hp _ hx).2.1 _ hb,(hp _ (hx.image σ)).2.1 _ (mt (binary_image_iff x h σ).mp hb)]

/-- Total mass for one fixed interior and one fixed survivor, summing over attachment sites. -/
def inserted (w : ℕ → ℕ → ℝ) (i j c : ℕ) : ℝ :=
  (2*(i:ℝ)+1)*w (i+c) j + (2*(j:ℝ)+1)*w i (j+c) + w (c-1) (i+j+1)

theorem RootWeights.insertion (hw : RootWeights p w) (ht : Binary x t) (hu : Binary y u)
    (hd : Disjoint x y) (hg : Binary c g) (hc : Disjoint (x ∪ y) c) :
    (∑ v ∈ fork x y t u, p (x ∪ y ∪ c) (graft (fork x y t u) c v g)) =
      inserted w (x.card-1) (y.card-1) c.card := by
  have hxc := Finset.disjoint_of_subset_left Finset.subset_union_left hc
  have hyc := Finset.disjoint_of_subset_left Finset.subset_union_right hc
  have hx := positive_size ht
  have hy := positive_size hu
  have e₁ : (∑ v ∈ t, p (x ∪ y ∪ c) (graft (fork x y t u) c v g)) =
      (2*((x.card-1 : ℕ) : ℝ)+1)*w (x.card-1+c.card) (y.card-1) := by
    have a (v : Labels) (hv : v ∈ t) :
        p (x ∪ y ∪ c) (graft (fork x y t u) c v g) = w (x.card-1+c.card) (y.card-1) := by
      rw [graft_left ht hu hd hv,show x ∪ y ∪ c = (x ∪ c) ∪ y by ac_rfl,
        hw (binary_graft ht hg hxc hv) hu (Finset.disjoint_union_left.mpr ⟨hd,hyc.symm⟩),
        Finset.card_union_of_disjoint hxc,show x.card+c.card-1 = x.card-1+c.card by omega]
    rw [Finset.sum_congr rfl a,Finset.sum_const,nsmul_eq_mul,binary_size ht,Nat.cast_sub hx]
    push_cast
    ring
  have e₂ : (∑ v ∈ u, p (x ∪ y ∪ c) (graft (fork x y t u) c v g)) =
      (2*((y.card-1 : ℕ) : ℝ)+1)*w (x.card-1) (y.card-1+c.card) := by
    have a (v : Labels) (hv : v ∈ u) :
        p (x ∪ y ∪ c) (graft (fork x y t u) c v g) = w (x.card-1) (y.card-1+c.card) := by
      rw [graft_right ht hu hd hv,Finset.union_assoc,
        hw ht (binary_graft hu hg hyc hv) (Finset.disjoint_union_right.mpr ⟨hd,hxc⟩),
        Finset.card_union_of_disjoint hyc,show y.card+c.card-1 = y.card-1+c.card by omega]
    rw [Finset.sum_congr rfl a,Finset.sum_const,nsmul_eq_mul,binary_size hu,Nat.cast_sub hy]
    push_cast
    ring
  conv_lhs => arg 1; rw [fork]
  rw [Finset.sum_insert (root_notMem_children ht hu hd),
    Finset.sum_union (child_disjoint ht hu hd),e₁,e₂,graft_root (Binary.node ht hu hd),
    hw (Binary.node ht hu hd) hg hc,hw.symm _ (c.card-1),root_card ht hu hd,inserted]
  exact add_comm _ _

end Bicomb
