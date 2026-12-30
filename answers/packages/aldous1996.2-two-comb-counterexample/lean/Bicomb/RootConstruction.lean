module

public import Bicomb.RootRate
public import Bicomb.PdaCount

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {x s c : Labels} {t g : Hierarchy} {p : Law} {r : RootArray}

theorem mass_as_sum (hz : ∀ h, ¬ Binary x h → p x h = 0)
    (E : Hierarchy → Prop) [DecidablePred E] :
    mass p x E = ∑ h ∈ (trees x).filter E, p x h := by
  rw [← trees_sum _ _ hz E]
  apply Finset.sum_congr rfl
  intro h _
  by_cases he : E h <;> simp [he]

theorem RootWeights.tip (hw : RootWeights p r.w) (hl : ∀ i : ℕ, p {i} {{i}} = 1)
    (ht : Binary s t) {i : ℕ} (hi : i ∉ s) :
    ∑ u ∈ t, p (s ∪ {i}) (graft t {i} u {{i}}) = p s t := by
  have hd := Finset.disjoint_singleton_right.mpr hi
  cases ht with
  | leaf j =>
    rw [Finset.sum_singleton,graft_root (Binary.leaf j),hw (Binary.leaf j) (Binary.leaf i) hd,
      hl,Finset.card_singleton,Finset.card_singleton]
    exact r.base
  | node ha hb hd' =>
    rw [hw.insertion ha hb hd' (Binary.leaf i) hd,hw ha hb hd',Finset.card_singleton]
    exact (r.down _ _).symm

theorem RootWeights.total (hw : RootWeights p r.w) (hl : ∀ i : ℕ, p {i} {{i}} = 1)
    (hx : x.Nonempty) : ∑ h ∈ trees x, p x h = 1 := by
  induction x using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hx).elim
  | @insert i s hi ih =>
    by_cases hs : s.Nonempty
    · rw [trees_insert hs hi,← ih hs]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [show insert i s = s ∪ {i} by simp]
      exact hw.tip hl (mem_trees.mp ht) hi
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      change ∑ h ∈ trees {i}, p {i} h = 1
      rw [trees_singleton,Finset.sum_singleton,hl]

theorem RootWeights.probability (hw : RootWeights p r.w) (hl : ∀ i : ℕ, p {i} {{i}} = 1)
    (hz : ∀ x h, ¬ Binary x h → p x h = 0) : ProbabilityLaw p := by
  intro x hx
  refine ⟨?_, hz x, ?_⟩
  · intro h
    by_cases hb : Binary x h
    · cases hb with
      | leaf i => rw [hl]; norm_num
      | node ht hu hd => rw [hw ht hu hd]; apply r.nonneg
    · rw [hz x h hb]
  · rw [mass_as_sum (hz x)]
    simpa using hw.total hl hx

theorem product_probability : ProbabilityLaw productLaw :=
  RootWeights.probability (r := productArray) product_weights
    (fun i => by simp [productLaw,Binary.leaf]) (fun x h hb => by simp [productLaw,hb])

theorem product_exchangeable : Exchangeable productLaw :=
  product_weights.exchangeable product_probability

theorem table_probability (r : RootArray) : ProbabilityLaw (tableLaw r) :=
  RootWeights.probability (r := r) (table_weights r) (fun i => by simp [tableLaw,Binary.leaf])
    (fun x h hb => by simp [tableLaw,hb])

theorem table_exchangeable (r : RootArray) : Exchangeable (tableLaw r) :=
  RootWeights.exchangeable (table_weights r) (table_probability r)

/-- Factorization on every binary survivor implies the event identity and the
value of the marginal. -/
theorem elimination_of_joint (hp : ProbabilityLaw p) (hc : c.Nonempty) (hcx : c ⊂ x)
    {d : ℝ} (hd : 0 < d)
    (he : ∀ t, Binary (x \ c) t →
      mass p x (fun h => c ∈ h ∧ restrictTree h (x \ c) = t) = d * p (x \ c) t) :
    mass p x (fun h => c ∈ h) = d ∧ Eliminate p x c := by
  have hx := hc.mono hcx.1
  have hs := Finset.sdiff_nonempty.mpr hcx.2
  have e (t : Hierarchy) :
      mass p x (fun h => c ∈ h ∧ restrictTree h (x \ c) = t) = d * p (x \ c) t := by
    by_cases ht : Binary (x \ c) t
    · exact he t ht
    rw [(hp _ hs).2.1 _ ht,mul_zero]
    apply Finset.sum_eq_zero
    intro h _
    by_cases hb : Binary x h
    · have hn : restrictTree h (x \ c) ≠ t := fun e => ht (e ▸ binary_restrict hb Finset.sdiff_subset hs)
      simp [hn]
    · simp [(hp _ hx).2.1 h hb]
  have a := joint_average p x (x \ c) (fun _ => 1) (fun h => c ∈ h)
  have b : (∑ t ∈ (x \ c).powerset.powerset, p (x \ c) t) = 1 := by
    simpa only [mass,ite_true] using (hp _ hs).2.2
  simp only [e,mul_one,← Finset.mul_sum,b,expect,mul_ite,mul_zero] at a
  have hm : mass p x (fun h => c ∈ h) = d := by
    refine Eq.trans ?_ a
    apply Finset.sum_congr rfl
    intro h _
    by_cases hm : c ∈ h <;> simp [hm]
  exact ⟨hm,hm.symm ▸ hd,fun t => by rw [hm,e]⟩

theorem joint_by_grafting (hp : ProbabilityLaw p) (hc : c.Nonempty) (hcx : c ⊂ x)
    (ht : Binary (x \ c) t) {d : ℝ}
    (he : ∀ g, Binary c g → ∑ u ∈ t, p x (graft t c u g) = d) :
    mass p x (fun h => c ∈ h ∧ restrictTree h (x \ c) = t) = oddProd (c.card-1) * d := by
  rw [mass_as_sum (hp _ (hc.mono hcx.1)).2.1,graft_sum_sdiff hcx.1 ht,
    Finset.sum_congr rfl (fun g hg => he g (mem_trees.mp hg)), Finset.sum_const,
    nsmul_eq_mul,trees_card hc]

end Bicomb
