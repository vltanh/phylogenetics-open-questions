module

public import Bicomb.BranchKernel
public import Bicomb.Kernel

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical
open GroupElimination (Weights split clade)

variable {p q : Law} {W : Weights} {v : ℕ → ℕ → ℝ} {s c : Labels}

theorem recursive_kernel (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hv : HasChildren p p v) : ∃ W, Kernel p W := by
  let R : GroupElimination.Rule := {
    p := fun i j => v (i+1) (j+1)
    symm := fun i j => hv.symm hp _ _ (by omega) (by omega)
    nonneg := fun i j => hv.nonneg hp hp _ _ (by omega) (by omega)
    normalized := child_normalized hp hp hv
    sampling := by
      intro i j
      have e := hv.down hv hp hp hs hs (i+1) (j+1) (by omega) (by omega)
      rw [show i+1+(j+1) = i+j+1+1 by omega] at e
      dsimp
      linarith }
  obtain ⟨W,hw⟩ := GroupElimination.normalized_representation R
  refine ⟨W, ?_⟩
  intro a b t u ha hb hd
  have e := hw (a.card-1) (b.card-1)
  change split W _ _ = v (a.card-1+1) (b.card-1+1) at e
  rw [Nat.sub_add_cancel (positive_size ha),Nat.sub_add_cancel (positive_size hb)] at e
  rw [hv ha hb hd,e]

theorem markov_kernel_iff (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) : MarkovBranching p ↔ ∃ W, Kernel p W := by
  refine ⟨fun hm => recursive_kernel hp hs (hm.children hp he), ?_⟩
  rintro ⟨W,hk⟩
  exact HasChildren.markov hk hp

theorem Kernel.extension (hk : Kernel p W) (hp : ProbabilityLaw p)
    (hc : c.Nonempty) (hd : Disjoint s c) (hg : Eliminate p (s ∪ c) c)
    (t : Hierarchy) : extensionMass p s c t = clade W c.card s.card * p s t := by
  rw [extension_elim hd hg,kernel_clade hp hk hc Finset.subset_union_right,
    Finset.union_sdiff_right,Finset.sdiff_eq_self_of_disjoint hd]

theorem HasChildren.scalar (hv : HasChildren p q v) (hp : ProbabilityLaw p)
    (hq : ProbabilityLaw q) (hk : Kernel q W) (hc : c.Nonempty)
    (hd : Disjoint s c) (hg : Eliminate p (s ∪ c) c)
    (hf : ∀ a : Labels, a.Nonempty → a ⊆ s → a.card < s.card → Eliminate q (a ∪ c) c)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hn : s.card = i+j) :
    v (i+c.card) j * clade W c.card i + v i (j+c.card) * clade W c.card j +
      v c.card (i+j) * split W i j = mass p (s ∪ c) (fun h => c ∈ h) * v i j := by
  obtain ⟨a,b,_,_,ht,hu,hab,he,ha,hb⟩ :=
    has_split s (i := i-1) (j := j-1) (by omega)
  have ia := Shape.tips ht
  have ib := Shape.tips hu
  obtain ⟨t,h₁,h₂⟩ := positive_tree hq ia
  obtain ⟨u,h₃,h₄⟩ := positive_tree hq ib
  have ha' : a.card = i := by omega
  have hb' : b.card = j := by omega
  subst s
  obtain ⟨hda,hdb⟩ := Finset.disjoint_union_left.mp hd
  have e := hv.joint hp hq h₁ h₃ hab hc hd
  rw [extension_elim hd hg,hv h₁ h₃ hab,hk h₁ h₃ hab,
    hk.extension hq hc hda (hf a ia Finset.subset_union_left (by omega)),
    hk.extension hq hc hdb (hf b ib Finset.subset_union_right (by omega)),ha',hb'] at e
  apply mul_right_cancel₀ h₂.ne'
  apply mul_right_cancel₀ h₄.ne'
  linear_combination -e

theorem fresh_sets (s c : ℕ) :
    ∃ a b : Labels, Disjoint a b ∧ a.card = s ∧ b.card = c := by
  refine ⟨Finset.range s, Finset.Ico s (s+c), Finset.disjoint_left.mpr ?_, Finset.card_range _, ?_⟩
  · exact fun i hi hj => (Finset.mem_range.mp hi).not_ge (Finset.mem_Ico.mp hj).1
  · rw [Nat.card_Ico]; omega

theorem HasChildren.rule (hv : HasChildren p q v) (hp : ProbabilityLaw p)
    (hq : ProbabilityLaw q) (hk : Kernel q W) (hs : SamplingConsistent p)
    {N : ℕ} (hg : PairsThrough p N) (hf : PairsThrough q (N-1)) : ChildRule W v N := by
  refine ⟨hv.base hp hq,hv.nonneg hp hq,hv.symm hq,
    fun i j hi hj _ => hv.down hk hp hq hs (hk.sampling hq) i j hi hj,?_⟩
  intro n hn hN
  obtain ⟨s,c,hd,ha,hb⟩ := fresh_sets n 2
  have hcx := clade_proper (s := s) (Finset.card_pos.mp (by omega)) hd
  refine ⟨mass p (s ∪ c) (fun h => c ∈ h), ?_⟩
  intro i j hi hj hij
  have e := hv.scalar hp hq hk (Finset.card_pos.mp (by omega)) hd
    (hg _ _ (by rw [Finset.card_union_of_disjoint hd]; omega) hb hcx)
    (fun a h₁ h₂ h₃ => hf _ _ (by have := Finset.card_union_le a c; omega) hb
      (clade_proper h₁ (Finset.disjoint_of_subset_left h₂ hd)))
    hi hj (by omega)
  rwa [hb] at e

end Bicomb
