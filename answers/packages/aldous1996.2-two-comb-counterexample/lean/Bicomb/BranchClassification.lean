module

public import Bicomb.BranchTests
public import Bicomb.Realize
import all GroupElimination.Rigidity

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical
open GroupElimination (Weights split)

variable {p q : Law} {W V : Weights}

theorem yule_probability : ProbabilityLaw yuleLaw :=
  kernel_probability yule_grounded yule_kernel

theorem yule_exchangeable : Exchangeable yuleLaw :=
  yule_kernel.exchangeable yule_probability

theorem yule_sampling : SamplingConsistent yuleLaw :=
  yule_kernel.sampling yule_probability

theorem yule_elimination : AllElimination yuleLaw :=
  yule_kernel.all yule_probability GroupElimination.yule_elimination

theorem Kernel.agree (hk : Kernel p W) (hl : Kernel q V)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) {n : ℕ}
    (he : ∀ i j : ℕ, i+j ≤ n → W.q i j = V.q i j) :
    SameThrough p q (n+2) := by
  refine hk.same_prefix hl hp hq fun i j hi hj hij => ?_
  exact GroupElimination.split_agree (m := n+1) (U := W) (V := V)
    (fun a b h => he a b (by omega)) hi hj hij

theorem markov_prefix (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hm : MarkovBranching p)
    (N : ℕ) (hn : 8 ≤ N) (ht : PairsThrough p N) :
    SameThrough p combLaw N ∨ SameThrough p pdaLaw N ∨ SameThrough p yuleLaw N := by
  obtain ⟨W,hk⟩ := (markov_kernel_iff hp he hs).mp hm
  obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2,by omega⟩
  have h := (hk.test_iff hp (m := n) (by decide : 0 < 2)).mp ht
  rcases (GroupElimination.pair_prefix_classification W n (by omega)).mp h with h|h|h
  · rw [← GroupElimination.comb_table] at h
    exact .inl (hk.agree comb_kernel hp comb_probability h)
  · exact .inr (.inl (hk.agree pda_kernel hp pda_probability h))
  · exact .inr (.inr (hk.agree yule_kernel hp yule_probability h))

theorem markov_prefix_iff (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hm : MarkovBranching p)
    (N : ℕ) (hn : 8 ≤ N) : PairsThrough p N ↔ GroupsThrough p N := by
  obtain ⟨W,hk⟩ := (markov_kernel_iff hp he hs).mp hm
  obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2,by omega⟩
  exact ((hk.test_iff hp (m := n) (by decide : 0 < 2)).trans
    (GroupElimination.pair_prefix_elimination_iff W n (by omega))).trans
    (hk.groups_iff hp (n+2)).symm

theorem Kernel.classical (hk : Kernel p W) (hp : ProbabilityLaw p)
    (hg : PairElimination p) :
    W = GroupElimination.comb ∨ W = GroupElimination.pda ∨ W = GroupElimination.yule := by
  have h := (GroupElimination.classification W).mp ((hk.pairs_iff hp).mp hg)
  rcases h with h|h|h
  · exact .inl (GroupElimination.eq_of_table (h.trans GroupElimination.comb_table.symm))
  · exact .inr (.inl (GroupElimination.eq_of_table h))
  · exact .inr (.inr (GroupElimination.eq_of_table h))

theorem markov_classification (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hm : MarkovBranching p) :
    PairElimination p ↔ SameFamily p combLaw ∨ SameFamily p pdaLaw ∨ SameFamily p yuleLaw := by
  constructor
  · intro hg
    obtain ⟨W,hk⟩ := (markov_kernel_iff hp he hs).mp hm
    rcases hk.classical hp hg with rfl|rfl|rfl
    · exact .inl (hk.unique comb_kernel hp comb_probability)
    · exact .inr (.inl (hk.unique pda_kernel hp pda_probability))
    · exact .inr (.inr (hk.unique yule_kernel hp yule_probability))
  · rintro (h|h|h)
    · exact all_implies_pair (same_all h comb_elimination)
    · exact all_implies_pair (same_all h pda_elimination)
    · exact all_implies_pair (same_all h yule_elimination)

theorem markov_group_iff (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hm : MarkovBranching p) :
    AllElimination p ↔ SameFamily p combLaw ∨ SameFamily p pdaLaw ∨ SameFamily p yuleLaw := by
  constructor
  · intro hg
    exact (markov_classification hp he (all_sampling hp hg) hm).mp (all_implies_pair hg)
  · rintro (h|h|h)
    · exact same_all h comb_elimination
    · exact same_all h pda_elimination
    · exact same_all h yule_elimination

theorem Kernel.full_support (hk : Kernel p W) (hp : ProbabilityLaw p)
    (hpos : ∀ i j, 0 < W.q i j) : FullSupport p := by
  intro x h hb
  induction hb with
  | leaf i => rw [leaf_mass hp]; exact zero_lt_one
  | @node a b t u ht hu hd iha ihb =>
    rw [hk ht hu hd]
    exact mul_pos (mul_pos (div_pos (hpos _ _) (GroupElimination.scale_pos W _)) iha) ihb

theorem Kernel.balanced_mass (hk : Kernel p W) (hp : ProbabilityLaw p) :
    p quartetLabels balanced = split W 2 2 := by
  have pair (i j : ℕ) (h : i ≠ j) :
      p ({i} ∪ {j}) (fork {i} {j} {{i}} {{j}}) = 1 := by
    rw [hk (Binary.leaf i) (Binary.leaf j) (by simp [h]),Finset.card_singleton,
      Finset.card_singleton,HasChildren.base hk hp hp,leaf_mass hp,leaf_mass hp,mul_one,mul_one]
  have hl := Binary.node (Binary.leaf 0) (Binary.leaf 1) (by decide)
  have hr := Binary.node (Binary.leaf 2) (Binary.leaf 3) (by decide)
  have e := hk hl hr (by decide)
  rw [pair 0 1 (by decide),pair 2 3 (by decide),mul_one,mul_one] at e
  convert e using 2 <;> decide

theorem markov_sharp_threshold :
    ∃ p : Law, ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧ MarkovBranching p ∧
      FullSupport p ∧ GroupsThrough p 7 ∧
      1/12 < p quartetLabels balanced ∧ p quartetLabels balanced < 1/9 ∧ ¬ PairsThrough p 8 := by
  obtain ⟨W,hpos,h₇,lo,hi,h₈⟩ := GroupElimination.pair_seven_leaf_obstruction
  obtain ⟨p,hg,hk⟩ := kernel_exists W
  have hp := kernel_probability hg hk
  refine ⟨p,hp,hk.exchangeable hp,hk.sampling hp,HasChildren.markov hk hp,
    hk.full_support hp hpos,(hk.groups_iff hp 7).mpr h₇,?_,?_,fun he =>
      h₈ ((hk.test_iff hp (m := 6) (by decide : 0 < 2)).mp he)⟩
  · rwa [hk.balanced_mass hp]
  · rwa [hk.balanced_mass hp]

end Bicomb
