module

public import Bicomb.ProductLaw

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {w : ℕ → ℕ → ℝ} {r : RootArray}
  {x c : Labels} {t u : Hierarchy}

theorem RootWeights.joint (hw : RootWeights p w) (hp : ProbabilityLaw p)
    (hc : c.Nonempty) (hcx : c ⊂ x)
    {a b : Labels} (ht : Binary a t) (hu : Binary b u)
    (hd : Disjoint a b) (he : a ∪ b = x \ c) :
    mass p x (fun h => c ∈ h ∧ restrictTree h (x \ c) = fork a b t u) =
      oddProd (c.card-1) * inserted w (a.card-1) (b.card-1) c.card := by
  have h := Binary.node ht hu hd
  have hb : Binary (x \ c) (fork a b t u) := he ▸ h
  apply joint_by_grafting hp hc hcx hb
  intro g hg
  have h₁ : Disjoint (a ∪ b) c := by rw [he]; exact Finset.sdiff_disjoint
  have e := hw.insertion ht hu hd hg h₁
  have h₂ : a ∪ b ∪ c = x := by rw [he,Finset.sdiff_union_of_subset hcx.1]
  rwa [h₂] at e

theorem tip_joint (hp : ProbabilityLaw p) (hs : SamplingConsistent p) {i : ℕ}
    (hcx : ({i} : Labels) ⊂ x) (v : Hierarchy) :
    mass p x (fun h => ({i} : Labels) ∈ h ∧ restrictTree h (x \ {i}) = v) =
      p (x \ {i}) v := by
  have hi := Finset.singleton_subset_iff.mp hcx.1
  refine (hp.mass_congr_binary ⟨i,hi⟩ ?_).trans
    (hs _ _ (Finset.sdiff_nonempty.mpr hcx.2) Finset.sdiff_subset _)
  exact fun _ hb => and_iff_right (binary_singleton hb hi)

theorem RootWeights.sampling_eq (hw : RootWeights p w) (hp : ProbabilityLaw p)
    (hs : SamplingConsistent p) (i j : ℕ) :
    w i j = (2*(i:ℝ)+1) * w (i+1) j + (2*(j:ℝ)+1) * w i (j+1) + w 0 (i+j+1) := by
  let s := Finset.range (i+j+3)
  have hcx : ({0} : Labels) ⊂ s := by
    refine ⟨by simp [s],fun h => ?_⟩
    have := Finset.card_le_card h
    simp only [s,Finset.card_range,Finset.card_singleton] at this
    omega
  obtain ⟨a,b,t,u,ht,hu,hab,he,ha,hb⟩ := has_split (s \ {0}) (i := i) (j := j) (by
    rw [Finset.card_sdiff_of_subset hcx.1,Finset.card_singleton,Finset.card_range]; omega)
  have e := hw.joint hp (Finset.singleton_nonempty 0) hcx ht hu hab he
  rw [tip_joint hp hs hcx,← he,hw ht hu hab,Finset.card_singleton,Nat.sub_self,
    oddProd_zero,one_mul,ha,hb,Nat.add_sub_cancel,Nat.add_sub_cancel] at e
  exact e

theorem RootWeights.base (hw : RootWeights p w) (hp : ProbabilityLaw p)
    (hs : SamplingConsistent p) : w 0 0 = 1 := by
  let x : Labels := {0,1}
  let c : Labels := {1}
  have hc : c.Nonempty := by decide
  have hcx : c ⊂ x := by decide
  have eq : x \ c = {0} := by decide
  have ht : Binary (x \ c) {{0}} := eq.symm ▸ Binary.leaf 0
  have e := joint_by_grafting hp hc hcx ht (d := w 0 0) (by
    intro g hg
    have hg' : g = {{1}} := by simpa [c,trees_singleton] using mem_trees.mpr hg
    subst g
    rw [Finset.sum_singleton,graft_root (Binary.leaf 0)]
    exact hw (Binary.leaf 0) (Binary.leaf 1) (by decide))
  rw [tip_joint hp hs (i := 1) hcx,eq,leaf_mass hp,show c.card = 1 by decide,Nat.sub_self,
    oddProd_zero,one_mul] at e
  exact e.symm

def RootWeights.array (hw : RootWeights p w) (hp : ProbabilityLaw p)
    (hs : SamplingConsistent p) : RootArray where
  w := w
  base := hw.base hp hs
  nonneg := hw.nonneg hp
  symm := hw.symm
  down := hw.sampling_eq hp hs

theorem RootWeights.pair_joint (hw : RootWeights p r.w) (hp : ProbabilityLaw p)
    (hc : c.card = 2) (hcx : c ⊂ x) {a b : Labels}
    (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) (he : a ∪ b = x \ c) :
    mass p x (fun h => c ∈ h ∧ restrictTree h (x \ c) = fork a b t u) =
      r.joint (a.card-1) (b.card-1) := by
  rw [hw.joint hp (Finset.card_pos.mp (by omega)) hcx ht hu hd he,hc]
  norm_num [oddProd,inserted,RootArray.joint]

theorem RootWeights.pair_test (hw : RootWeights p r.w) (hp : ProbabilityLaw p)
    (hc : c.card = 2) (hcx : c ⊂ x) (hg : Eliminate p x c)
    {k : ℕ} (hn : x.card = k+6) : r.test k := by
  have hrem := Finset.card_sdiff_of_subset hcx.1
  have e (i j : ℕ) (hij : i+j = k+2) :
      r.joint i j = mass p x (fun h => c ∈ h) * r.w i j := by
    obtain ⟨a,b,t,u,ht,hu,hd,he,ha,hb⟩ := has_split (x \ c) (i := i) (j := j) (by omega)
    have e := hw.pair_joint hp hc hcx ht hu hd he
    rw [hg.2,← he,hw ht hu hd,ha,hb,Nat.add_sub_cancel,Nat.add_sub_cancel] at e
    exact e.symm
  rw [RootArray.test,e 1 _ (by omega),e 0 _ (by omega)]
  ring

theorem pair_subset (k : ℕ) : ({0,1} : Labels) ⊂ Finset.range (k+6) := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h => ?_⟩
  · exact Finset.insert_subset (Finset.mem_range.mpr (by omega))
      (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)))
  · have := congrArg Finset.card h
    rw [Finset.card_range,show ({0,1}: Labels).card = 2 by decide] at this
    omega

theorem RootWeights.tests (hw : RootWeights p r.w) (hp : ProbabilityLaw p)
    (hg : PairElimination p) (k : ℕ) : r.test k :=
  hw.pair_test hp (by decide) (pair_subset k) (hg _ _ (by decide) (pair_subset k))
    (Finset.card_range _)

end Bicomb
