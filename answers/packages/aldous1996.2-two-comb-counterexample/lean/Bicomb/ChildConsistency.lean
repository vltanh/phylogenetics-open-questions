module

public import Bicomb.ChildJoint

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p q : Law} {v w : ℕ → ℕ → ℝ}
  {a b c s : Labels} {t u : Hierarchy}

theorem positive_tree (hp : ProbabilityLaw p) (hs : s.Nonempty) :
    ∃ t, Binary s t ∧ 0 < p s t := by
  obtain ⟨t,ht,_⟩ := (mass_pos_iff hp hs (fun _ => True)).mp (by rw [(hp _ hs).2.2]; norm_num)
  exact ⟨t, by_contra fun hn => ht.ne' ((hp _ hs).2.1 _ hn), ht⟩

theorem positive_fork (hp : ProbabilityLaw p) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    ∃ (a b : Labels) (t u : Hierarchy), Binary a t ∧ Binary b u ∧ Disjoint a b ∧
    a.card = i ∧ b.card = j ∧ 0 < p a t ∧ 0 < p b u := by
  obtain ⟨a,b,_,_,ht,hu,hd,_,ha,hb⟩ :=
    has_split _ (Finset.card_range ((i-1)+(j-1)+2))
  obtain ⟨t,ht',htp⟩ := positive_tree hp (Shape.tips ht)
  obtain ⟨u,hu',hup⟩ := positive_tree hp (Shape.tips hu)
  exact ⟨a,b,t,u,ht',hu',hd,by omega,by omega,htp,hup⟩

theorem HasChildren.nonneg (hv : HasChildren p q v) (hp : ProbabilityLaw p)
    (hq : ProbabilityLaw q) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : 0 ≤ v i j := by
  obtain ⟨a,b,t,u,ht,hu,hd,rfl,rfl,ha,hb⟩ := positive_fork hq hi hj
  have h := (hp _ (Shape.tips (Binary.node ht hu hd))).1 (fork a b t u)
  rw [hv ht hu hd] at h
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h hb) ha

theorem HasChildren.symm (hv : HasChildren p q v) (hq : ProbabilityLaw q)
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : v i j = v j i := by
  obtain ⟨a,b,t,u,ht,hu,hd,rfl,rfl,ha,hb⟩ := positive_fork hq hi hj
  have e := hv ht hu hd
  rw [Finset.union_comm,Shape.fork_comm,hv hu ht hd.symm,mul_right_comm] at e
  exact mul_right_cancel₀ ha.ne' (mul_right_cancel₀ hb.ne' e.symm)

theorem HasChildren.edge_mass (hv : HasChildren p q v) (hp : ProbabilityLaw p)
    (hq : ProbabilityLaw q) (hs : s.Nonempty) {i : ℕ} (hi : i ∉ s) :
    mass p ({i} ∪ s) (fun h => s ∈ h) = v 1 s.card := by
  have hd := Finset.disjoint_singleton_left.mpr hi
  rw [← extension_leaf hp,extension_sum hp (Binary.leaf i) hd]
  have a (g : Hierarchy) (hg : g ∈ trees s) :
      (∑ u ∈ ({{i}} : Hierarchy), p ({i} ∪ s) (graft {{i}} s u g)) =
        v 1 s.card * q s g := by
    rw [Finset.sum_singleton,graft_root (Binary.leaf i),hv (Binary.leaf i) (mem_trees.mp hg) hd,
      leaf_mass hq,Finset.card_singleton,mul_one]
  rw [Finset.sum_congr rfl a,← Finset.mul_sum,binary_total hq hs,mul_one]

theorem HasChildren.edge_pos (hv : HasChildren p q v) (hp : ProbabilityLaw p)
    (hq : ProbabilityLaw q) (he : Exchangeable p) (hs : SamplingConsistent p)
    {i : ℕ} (hi : 0 < i) : 0 < v 1 i := by
  let s := Finset.range i
  have hn : s.Nonempty := Finset.nonempty_range_iff.mpr hi.ne'
  have e := hv.edge_mass hp hq hn (i := i) (by simp [s])
  rw [show s.card = i from Finset.card_range _] at e
  rw [← e]
  exact clade_positive hp he hs hn Finset.subset_union_right

theorem HasChildren.base (hv : HasChildren p q v) (hp : ProbabilityLaw p)
    (hq : ProbabilityLaw q) : v 1 1 = 1 := by
  have e := hv.edge_mass hp hq (Finset.singleton_nonempty 0) (i := 1) (by decide)
  rw [Finset.card_singleton] at e
  rw [← e]
  refine (hp.mass_congr_binary (by decide) ?_).trans (hp _ (by decide)).2.2
  exact fun _ hb => iff_true_intro (binary_singleton hb (by decide))

theorem HasChildren.tip (hv : HasChildren p q v) (hp : ProbabilityLaw p)
    (hq : ProbabilityLaw q) (hs : SamplingConsistent p) (ht : SamplingConsistent q)
    (ha : Binary a t) (hb : Binary b u) (hd : Disjoint a b) :
    v 1 (a.card+b.card) * q (a ∪ b) (fork a b t u) =
      (v a.card b.card - v (a.card+1) b.card - v a.card (b.card+1)) * q a t * q b u := by
  obtain ⟨i,hi⟩ := (a ∪ b).exists_notMem
  have he := hv.joint hp hq ha hb hd (Finset.singleton_nonempty i)
    (Finset.disjoint_singleton_right.mpr hi)
  have hj := Binary.node ha hb hd
  rw [extension_tip hp hs (Shape.tips hj) hi,hv ha hb hd,
    extension_tip hq ht (Shape.tips ha) (fun h => hi (Finset.mem_union_left _ h)),
    extension_tip hq ht (Shape.tips hb) (fun h => hi (Finset.mem_union_right _ h)),
    Finset.card_singleton] at he
  linear_combination -he

/-- Consistency of parent and child forces the child to use its own family
recursively at every split. -/
theorem HasChildren.recursive (hv : HasChildren p q v) (hp : ProbabilityLaw p)
    (hq : ProbabilityLaw q) (he : Exchangeable p) (hs : SamplingConsistent p)
    (ht : SamplingConsistent q) : ∃ w, HasChildren q q w := by
  refine ⟨fun i j => (v i j - v (i+1) j - v i (j+1)) / v 1 (i+j), ?_⟩
  intro a b t u ha hb hd
  have ha' := positive_size ha
  have hz := hv.edge_pos hp hq he hs (show 0 < a.card+b.card by omega)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff hz.ne',mul_comm]
  exact hv.tip hp hq hs ht ha hb hd

theorem HasChildren.down (hv : HasChildren p q v) (hw : HasChildren q q w)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) (hs : SamplingConsistent p)
    (ht : SamplingConsistent q) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    v i j = v (i+1) j + v i (j+1) + v 1 (i+j) * w i j := by
  obtain ⟨a,b,t,u,ha,hb,hd,rfl,rfl,ha',hb'⟩ := positive_fork hq hi hj
  have h := hv.tip hp hq hs ht ha hb hd
  rw [hw ha hb hd,← mul_assoc,← mul_assoc] at h
  linarith only [mul_right_cancel₀ ha'.ne' (mul_right_cancel₀ hb'.ne' h)]

end Bicomb
