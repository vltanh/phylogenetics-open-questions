module

public import Bicomb.ChildConditional
public import Bicomb.ChildTransfer

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical
open GroupElimination (Weights split clade)

variable {p q : Law} {W V : Weights} {s c x : Labels} {t : Hierarchy}

theorem Kernel.exchangeable (hk : Kernel p W) (hp : ProbabilityLaw p) : Exchangeable p := by
  intro x hx h σ
  by_cases hb : Binary x h
  · clear hx
    induction hb with
    | leaf i => simp only [Finset.image_singleton,leaf_mass hp]
    | @node a b t u ht hu hd iha ihb =>
      have hd' : Disjoint (a.image σ) (b.image σ) := by
        refine Finset.disjoint_left.mpr fun i hi hj => ?_
        obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hj
        exact Finset.disjoint_left.mp hd hj' (σ.injective he ▸ hk)
      have image : (fork a b t u).image (Finset.image σ) =
          fork (a.image σ) (b.image σ) (t.image (Finset.image σ)) (u.image (Finset.image σ)) := by
        simp only [fork,Finset.image_insert,Finset.image_union]
      rw [image,Finset.image_union,hk ht hu hd,hk (binary_image ht σ) (binary_image hu σ) hd',
        iha,ihb]
      simp only [Finset.card_image_of_injective _ σ.injective]
  · rw [(hp _ hx).2.1 _ hb,(hp _ (hx.image σ)).2.1 _ (mt (binary_image_iff x h σ).mp hb)]

theorem Kernel.same_prefix (hk : Kernel p W) (hl : Kernel q V)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) {n : ℕ}
    (he : ∀ i j : ℕ, 0 < i → 0 < j → i+j ≤ n → split W i j = split V i j) :
    SameThrough p q n := by
  intro x hx hn h
  by_cases hb : Binary x h
  · clear hx
    induction hb with
    | leaf i => rw [leaf_mass hp,leaf_mass hq]
    | @node a b t u ht hu hd iha ihb =>
      rw [Finset.card_union_of_disjoint hd] at hn
      rw [hk ht hu hd,hl ht hu hd,he _ _ (positive_size ht) (positive_size hu) hn,
        iha (by omega),ihb (by omega)]
  · rw [(hp _ hx).2.1 _ hb,(hq _ hx).2.1 _ hb]

theorem Kernel.unique (hk : Kernel p W) (hl : Kernel q W)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) : SameFamily p q :=
  fun x hx => hk.same_prefix hl hp hq (fun _ _ _ _ _ => rfl) x hx le_rfl

theorem split_down (W : Weights) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    split W 1 (i+j) * split W i j + split W (i+1) j + split W i (j+1) = split W i j := by
  obtain ⟨R,hR⟩ := GroupElimination.pascal_representation W
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [show a+1+(b+1) = a+b+1+1 by omega,show 1 = 0+1 from rfl]
  rw [← hR 0 (a+b+1),← hR a b,← hR (a+1) b,← hR a (b+1)]
  linarith [R.sampling a b]

theorem Kernel.factor (hk : Kernel p W) (hp : ProbabilityLaw p)
    (hc : c.Nonempty) (hd : Disjoint s c) (ht : Binary s t)
    (r : ℕ → ℝ) (h₁ : r 1 = split W 1 c.card)
    (h : ∀ i j : ℕ, 0 < i → 0 < j → i+j ≤ s.card →
      split W c.card (i+j) * split W i j +
        split W (i+c.card) j * r i + split W i (j+c.card) * r j =
        r (i+j) * split W i j) :
    extensionMass p s c t = r s.card * p s t := by
  induction ht with
  | leaf i =>
    rw [extension_leaf hp,HasChildren.edge_mass hk hp hp hc
      (Finset.disjoint_singleton_left.mp hd),leaf_mass hp,Finset.card_singleton,mul_one,h₁]
  | @node a b t u ha hb hab iha ihb =>
    rw [Finset.card_union_of_disjoint hab] at h ⊢
    obtain ⟨ha',hb'⟩ := Finset.disjoint_union_left.mp hd
    rw [HasChildren.joint hk hp hp ha hb hab hc hd,hk ha hb hab,
      iha ha' (fun i j hi hj b => h i j hi hj (by omega)),
      ihb hb' (fun i j hi hj b => h i j hi hj (by omega))]
    linear_combination (p a t * p b u) * h _ _ (positive_size ha) (positive_size hb) le_rfl

theorem Kernel.sampling (hk : Kernel p W) (hp : ProbabilityLaw p) : SamplingConsistent p := by
  apply sampling_from_singleton hp
  intro x c hc hcx
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
  refine (elimination_of_joint hp (Finset.singleton_nonempty i) hcx one_pos ?_).2
  intro t ht
  have e := hk.factor hp (Finset.singleton_nonempty i) Finset.sdiff_disjoint ht
    (fun _ => 1) (by simp [GroupElimination.split,GroupElimination.weight,
      GroupElimination.scale,W.unit]) (by
        intro a b ha hb _
        simpa only [Finset.card_singleton,one_mul,mul_one] using split_down W a b ha hb)
  rwa [extensionMass,Finset.sdiff_union_of_subset hcx.1] at e

end Bicomb
