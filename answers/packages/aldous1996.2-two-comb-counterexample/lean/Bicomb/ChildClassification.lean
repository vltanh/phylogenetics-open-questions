module

public import Bicomb.BranchClassification
public import Bicomb.YuleRigid

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p q : Law} {v : ℕ → ℕ → ℝ}

theorem HasChildren.replace (hv : HasChildren p q v) {r : Law} (hr : SameFamily q r) :
    HasChildren p r v := by
  intro a b t u ha hb hd
  rw [hv ha hb hd,hr _ (Shape.tips ha),hr _ (Shape.tips hb)]

theorem HasChildren.replace_parent (hv : HasChildren p q v) {r : Law} (hr : SameFamily r p) :
    HasChildren r q v := by
  intro a b t u ha hb hd
  rw [hr _ (Shape.tips (Binary.node ha hb hd)),hv ha hb hd]

theorem HasChildren.combs (hv : HasChildren p combLaw v) (hp : ProbabilityLaw p) :
    BicombSupport p := by
  intro x hx h hn
  have hb : Binary x h := by_contra fun he => hn ((hp _ hx).2.1 h he)
  clear hx
  cases hb with
  | leaf i =>
    apply (history_iff_represents _ _).mpr
    exact ⟨[i],[],by simp [Represents,arms,comb,fork]⟩
  | @node a b t u ha hb hd =>
    rw [hv ha hb hd] at hn
    have ht := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
    have hu := (mul_ne_zero_iff.mp hn).2
    obtain ⟨l,hl,rfl⟩ := uniformMass_mem
      (show uniformMass (orders a) (fun l => comb l = t) ≠ 0 from ht)
    obtain ⟨r,hr,rfl⟩ := uniformMass_mem
      (show uniformMass (orders b) (fun r => comb r = u) ≠ 0 from hu)
    obtain ⟨hl',hla⟩ := mem_orders.mp hl
    obtain ⟨hr',hrb⟩ := mem_orders.mp hr
    subst a b
    exact (history_iff_represents _ _).mpr ⟨l,r,hl',hr',hd,rfl,rfl⟩

theorem HasChildren.uniform (hv : HasChildren p pdaLaw v) : RootOnly p := by
  refine ⟨fun i j => v (i+1) (j+1) * (1 / oddProd i) * (1 / oddProd j), ?_⟩
  intro a b t u ht hu hd
  dsimp only
  rw [hv ht hu hd,pda_value ht,pda_value hu,
    Nat.sub_add_cancel (positive_size ht),Nat.sub_add_cancel (positive_size hu)]

theorem HasChildren.yule (hv : HasChildren p yuleLaw v) (hp : ProbabilityLaw p)
    (hs : SamplingConsistent p) (hg : PairElimination p) : SameFamily p yuleLaw := by
  have h := hv.rule hp yule_probability yule_kernel hs hg (all_implies_pair yule_elimination)
  intro x hx t
  by_cases hb : Binary x t
  · cases hb with
    | leaf i => rw [leaf_mass hp,leaf_mass yule_probability]
    | node ha hb hd =>
      rw [hv ha hb hd,yule_kernel ha hb hd,yule_rigid h _ _ (positive_size ha) (positive_size hb)]
  · rw [(hp _ hx).2.1 _ hb,(yule_probability _ hx).2.1 _ hb]

theorem Canonical.elimination (h : Canonical p) : AllElimination p := by
  rcases h with h|h|h|h|h
  · exact same_all h comb_elimination
  · exact same_all h marked_elimination
  · exact same_all h pda_elimination
  · exact same_all h product_elimination
  · exact same_all h yule_elimination

theorem Canonical.children (h : Canonical p) : CommonChildren p := by
  rcases h with h|h|h|h|h
  · exact ⟨combLaw,comb_probability,comb_sampling,_,
      HasChildren.replace_parent comb_kernel h⟩
  · exact ⟨combLaw,comb_probability,comb_sampling,_,
      marked_hasChildren.replace_parent h⟩
  · exact ⟨pdaLaw,pda_probability,pda_sampling,_,
      HasChildren.replace_parent pda_kernel h⟩
  · obtain ⟨v,hv⟩ := product_children
    exact ⟨pdaLaw,pda_probability,pda_sampling,v,hv.replace_parent h⟩
  · exact ⟨yuleLaw,yule_probability,yule_sampling,_,
      HasChildren.replace_parent yule_kernel h⟩

/-- Pair elimination suffices when both root children follow one common
sampling-consistent family, even when this family differs from the parent law. -/
theorem child_classification (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : CommonChildren p) :
    PairElimination p ↔ Canonical p := by
  refine ⟨?_, fun h => all_implies_pair h.elimination⟩
  intro hg
  obtain ⟨q,hq,hsq,v,hv⟩ := hc
  obtain ⟨w,hw⟩ := hv.recursive hp hq he hs hsq
  obtain ⟨_,hk⟩ := recursive_kernel hq hsq hw
  have heq := hk.exchangeable hq
  have hf := hv.transfer_pair hw hp hq he heq hs hsq hg
  rcases (markov_classification hq heq hsq (hw.markov hq)).mp hf with h|h|h
  · rcases (bicomb_pair_iff hp he hs (HasChildren.combs (hv.replace h) hp)).mp hg with a|a
    · exact .inl a
    · exact .inr (.inl a)
  · rcases (root_classification hp hs (HasChildren.uniform (hv.replace h))).mp hg with a|a
    · exact .inr (.inr (.inl a))
    · exact .inr (.inr (.inr (.inl a)))
  · exact .inr (.inr (.inr (.inr (HasChildren.yule (hv.replace h) hp hs hg))))

theorem child_group_iff (hp : ProbabilityLaw p) (he : Exchangeable p) :
    CommonChildren p ∧ AllElimination p ↔ Canonical p := by
  constructor
  · rintro ⟨hc,hg⟩
    exact (child_classification hp he (all_sampling hp hg) hc).mp (all_implies_pair hg)
  · exact fun h => ⟨h.children,h.elimination⟩

end Bicomb
