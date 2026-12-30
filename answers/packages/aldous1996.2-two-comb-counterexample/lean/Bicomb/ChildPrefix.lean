module

public import Bicomb.ChildExceptional
public import Bicomb.BranchClassification
public import Bicomb.YuleSmall
import all GroupElimination.PairFinite
import all GroupElimination.PairClassification

@[expose] public noncomputable section
namespace Bicomb
open scoped Classical
open GroupElimination (Weights split)

variable {W V : Weights} {p q r s : Law} {v w : ℕ → ℕ → ℝ} {N : ℕ}

open GroupElimination in
theorem ChildRule.kernels (h : ChildRule W v N) (hn : 8 ≤ N)
    (ht : ∀ t, leaves t ≤ N-3 → joint W 2 t = clade W 2 (leaves t) * GroupElimination.mass W t) :
    (∀ i j, i+j ≤ N-3 → W.q i j = GroupElimination.comb.q i j) ∨
    (∀ i j, i+j ≤ N-3 → W.q i j = pda.q i j) ∨
    (∀ i j, i+j ≤ N-3 → W.q i j = yule.q i j) := by
  have test {i j : ℕ} := @pair_contrast_of_patterns W (N-3) i j ht
  have agree {U : Weights} (he : Elimination U) (hu : W.q 1 1 = U.q 1 1) :=
    pair_rigid_prefix W U (N-3) hu
      (fun _ _ _ => test (by decide) (by omega) (by omega))
      (fun _ _ _ => pair_example_contrast he (by decide) (by omega))
  rcases pair_candidates _ _ (moment_bounds W).1 (moment_bounds W).2
    (pair_six W (test (by decide) (by decide) (by omega)))
    (pair_seven W (test (by decide) (by decide) (by omega))) with hc|hy|hu|⟨hc,hv⟩
  · exact .inl (agree GroupElimination.comb_elimination (hc.trans example_moments.1.symm))
  · exact .inr (.inr (agree GroupElimination.yule_elimination (hy.trans example_moments.2.2.symm)))
  · exact .inr (.inl (agree GroupElimination.pda_elimination (hu.trans example_moments.2.1.symm)))
  · exact (h.exclude (u := W.q 1 1) ⟨hc,rfl,hv⟩ hn).elim

theorem SameThrough.groups (he : SameThrough p q N) (h : AllElimination q) : GroupsThrough p N := by
  intro x c hn hc hcx
  exact same_eliminate (h x c hc hcx) (he _ (hc.mono hcx.1) hn)
    (he _ (Finset.sdiff_nonempty.mpr hcx.2) ((Finset.card_le_card Finset.sdiff_subset).trans hn))

theorem GroupsThrough.pairs (ht : GroupsThrough p N) : PairsThrough p N :=
  fun x c hx hc => ht x c hx (Finset.card_pos.mp (by omega))

private theorem identify (hp : ProbabilityLaw p) (hq : ProbabilityLaw q)
    (hv : HasChildren p q v) (hk : Kernel q W) (hh : ChildRule W v N) (hn : 8 ≤ N)
    (ha : ∀ i j, i+j ≤ N-3 → W.q i j = V.q i j)
    (hr : ProbabilityLaw r) (hs : ProbabilityLaw s) (he : Exchangeable r)
    (hg : AllElimination r) (hf : AllElimination s) (hw : HasChildren r s w) (hl : Kernel s V)
    (h₂ : v 2 2 = w 2 2) : SameThrough p r N := by
  have hsr := all_sampling hr hg
  have hv' := hh.replace_kernel (by omega) ha
  have hw' := hw.rule hr hs hl hsr (N := N)
    (fun x c _ => all_implies_pair hg x c) (fun x c _ => all_implies_pair hf x c)
  have eq := hv'.rigid hw' (by omega) h₂ (fun _ hj => hw.edge_pos hr hs he hsr hj)
  have child := hk.agree hl hq hs ha
  intro x hx hN t
  by_cases hb : Binary x t
  · cases hb with
    | leaf i => rw [leaf_mass hp,leaf_mass hr]
    | @node a b t u ht hu hd =>
      rw [Finset.card_union_of_disjoint hd] at hN
      have ia := positive_size ht
      have ib := positive_size hu
      rw [hv ht hu hd,hw ht hu hd,eq _ (by omega) hN _ _ ia ib rfl,
        child _ (Shape.tips ht) (by omega),child _ (Shape.tips hu) (by omega)]
  · rw [(hp _ hx).2.1 _ hb,(hr _ hx).2.1 _ hb]

/-- The common child family may differ from the parent. Its sampling
consistency and the parent pair tests determine the parent through N. -/
theorem child_prefix (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : CommonChildren p) (N : ℕ) (hn : 8 ≤ N) :
    PairsThrough p N ↔ SameThrough p combLaw N ∨ SameThrough p markedLaw N ∨
      SameThrough p pdaLaw N ∨ SameThrough p productLaw N ∨ SameThrough p yuleLaw N := by
  constructor
  · intro ht
    obtain ⟨q,hq,hsq,v,hv⟩ := hc
    obtain ⟨w,hw⟩ := hv.recursive hp hq he hs hsq
    obtain ⟨W,hk⟩ := recursive_kernel hq hsq hw
    have hf := hv.transfer_pair_through hw hp hq he (hk.exchangeable hq) hs hsq ht
    have hh := hv.rule hp hq hk hs ht hf
    have test := (hk.test_iff hq (m := N-3) (by decide : 0 < 2)).mp
      (fun x c hx => hf x c (by omega))
    rcases hh.kernels hn test with h|h|h
    · rcases (hh.replace_kernel (by omega) h).comb_quartet (by omega) with e|e
      · refine .inl (identify hp hq hv hk hh hn h comb_probability comb_probability
          comb_exchangeable comb_elimination comb_elimination comb_kernel comb_kernel ?_)
        rw [e,GroupElimination.comb_split_zero (by decide) (by decide)]
      · refine .inr (.inl (identify hp hq hv hk hh hn h marked_probability comb_probability
          marked_exchangeable marked_elimination comb_elimination marked_hasChildren comb_kernel ?_))
        rw [e,markedSplit,GroupElimination.comb_split_zero (by decide) (by decide)]
        norm_num [Nat.factorial]
    · rcases (hh.replace_kernel (by omega) h).pda_quartet (by omega) with e|e
      · refine .inr (.inr (.inr (.inl (identify (w := fun i j =>
          productWeight (i-1) (j-1) * oddProd (i-1) * oddProd (j-1)) hp hq hv hk hh hn h product_probability
          pda_probability product_exchangeable product_elimination pda_elimination
          product_weights.children pda_kernel ?_))))
        norm_num [e,productWeight,oddProd,Finset.prod_range_succ,Nat.factorial]
      · refine .inr (.inr (.inl (identify hp hq hv hk hh hn h pda_probability pda_probability
          pda_exchangeable pda_elimination pda_elimination pda_kernel pda_kernel ?_)))
        norm_num [e,GroupElimination.pda_split,GroupElimination.odd]
    · have e := YuleRule.quartet (hh.replace_kernel (by omega) h) (by omega)
      refine .inr (.inr (.inr (.inr (identify hp hq hv hk hh hn h yule_probability yule_probability
        yule_exchangeable yule_elimination yule_elimination yule_kernel yule_kernel ?_))))
      norm_num [e,GroupElimination.yule_split,GroupElimination.fac,Nat.factorial]
  · intro h
    apply GroupsThrough.pairs
    rcases h with h|h|h|h|h
    · exact h.groups comb_elimination
    · exact h.groups marked_elimination
    · exact h.groups pda_elimination
    · exact h.groups product_elimination
    · exact h.groups yule_elimination

end Bicomb
