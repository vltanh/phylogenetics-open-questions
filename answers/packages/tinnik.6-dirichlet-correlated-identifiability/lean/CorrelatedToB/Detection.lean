module

public import CorrelatedToB.NetworkDefs

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Allman2023 Finset Filter Topology
open scoped Classical

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  {N : RootedNetwork V E X}


/-- `lem:scalar` A scalar correlation gives analytic factors with symmetry and strict corner comparison. -/
theorem coalescent_family (hN : N.IsPhylogenetic) (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Family N (fun θ => nmscCF N θ ρ) := by
  refine ⟨fun d s => analyticOnNhd_nmscCF_coordMetric N d ρ s,
    fun _ hθ s hcut => cut_alternatives hN hθ hρ s hcut, ?_⟩
  intro θ hℓ c s hs r hr
  obtain ⟨P,hP,e,he,hb,hn⟩ := exists_isKeptArc_of_displays hN hs
  obtain ⟨a,_⟩ : P.Nonempty := card_pos.mp (by rw [s.card_of_mem hP]; decide)
  have hM := isPhylogenetic_choiceNetwork hN c a
  have ht := isMetric_choiceNetworkMetric (θ := θ) hN c a (fun f _ => hℓ f)
  rw [← nmscCF_choiceNetwork hN c a hρ.1 θ r,← nmscCF_choiceNetwork hN c a hρ.1 θ s]
  have hl := one_sub_exp_le_sub_nmscCF_of_tree hM ht hρ
    (fun f g h => eq_of_target_choiceNetwork hN c a h) s hP (e := ⟨e,he⟩)
    (fun x hx => reaches_choiceNetwork hN c a _ _ (hb x hx))
    (fun x hx hxP h => hn x hx hxP (reachesOff_of_reaches_choiceNetwork hN c a h)) hr
  refine sub_pos.mp (lt_of_lt_of_le ?_ hl)
  change 0 < 1 - Real.exp (-θ.length e)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hℓ _)))

/-- `lem:scalar` The sufficient properties are closed under finite convex combinations. -/
theorem mixture_family {I : Type*} [Fintype I] (w : I → ℝ) (p : I → CF E X)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hp : ∀ i, Family N (p i)) : Family N (blend w p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d s
    unfold blend
    exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
      analyticOnNhd_const.mul ((hp i).analytic d s)
  · intro θ hθ s hs r hr t ht
    exact sum_congr rfl fun i _ => congrArg (w i * ·) ((hp i).symmetry θ hθ s hs r hr t ht)
  intro θ hℓ c s hs r hr
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    have hz : ∑ i, w i ≤ 0 := sum_nonpos fun j _ => h j
    linarith
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
    ((hp j).corner θ hℓ c s hs r hr).le (hw j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left ((hp i).corner θ hℓ c s hs r hr) hi⟩

/-- `lem:witness` Each required comparison has a deterministic witness at the prescribed positive lengths. -/
theorem comparison_witness (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (p : CF E X) (hp : Family N p) (s r : QuartetTree X) (ht : Tested N s r)
    (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) :
    ∃ θ, N.IsNormalized θ ∧ θ.length = ℓ ∧ p θ r ≠ p θ s := by
  let θ : MetricData E := ⟨ℓ,0⟩
  have witness {D : Set E} (hd : N.IsDeletion D) {e t} (h : N.SplitOffAt D e t)
      (hm : t = s ∨ t = r) : ∃ θ, N.IsNormalized θ ∧ θ.length = ℓ ∧ p θ r ≠ p θ s := by
    obtain ⟨c,hc⟩ := InPassing.exists_parentChoice hd
    have ht' := InPassing.displays_displayedSides_of_splitOffAt hN c hc h
    refine ⟨N.choiceMetric θ c,isNormalized_choiceMetric hN θ c,rfl,?_⟩
    obtain ⟨he,hn⟩ := QuartetTree.mem_alternatives.mp ht.1
    rcases hm with rfl | rfl
    · exact (hp.corner θ hℓ c _ ht' _ ht.1).ne
    exact (hp.corner θ hℓ c _ ht' _ (QuartetTree.mem_alternatives.mpr ⟨he.symm,hn.symm⟩)).ne'
  rcases ht with ⟨hr,hcut | hblob⟩
  · obtain ⟨e,he⟩ := (inducedCutSplit_iff_exists_splitOffAt hN s).mp hcut
    exact witness (isDeletion_empty hN) he (Or.inl rfl)
  obtain ⟨he,hn⟩ := QuartetTree.mem_alternatives.mp hr
  have hu := s.card_taxa
  obtain ⟨D,k₁,k₂,_,u,v,e₁,e₂,hD,hk,ht,h₁,h₂,_,_,_,_,hu₁,hv₂,huv,hs,hv⟩ :=
    exists_reduction hN hb hu hblob
  by_cases h : u = s ∨ u = r
  · exact witness (hD.insert hN hk.symm ht.symm h₁) hs h
  by_cases h' : v = s ∨ v = r
  · exact witness (hD.insert hN hk ht h₂) hv h'
  obtain ⟨h1,h2⟩ := not_or.mp h
  obtain ⟨h3,h4⟩ := not_or.mp h'
  exact False.elim (huv (eq_of_mem_treesOn_of_ne hu (mem_treesOn.mpr rfl)
    (mem_treesOn.mpr he) hn.symm hu₁ hv₂ h1 h2 h3 h4))

theorem generic_comparison (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (p : CF E X) (hp : Family N p) (s r : QuartetTree X) (ht : Tested N s r) :
    N.IsGenericNull {θ | N.IsMetric θ ∧ p θ r = p θ s} := by
  obtain ⟨θ,hθ,_,h⟩ := comparison_witness hN hb p hp s r ht (fun _ => 1) (fun _ => one_pos)
  refine (isGenericNull_of_analyticOnNhd (F := fun θ => p θ r - p θ s)
    (fun d => (hp.analytic d r).sub (hp.analytic d s)) hθ
    (sub_ne_zero.mpr h)).mono ?_
  exact fun _ hθ => ⟨hθ.1,sub_eq_zero.mpr hθ.2⟩

/-- `thm:detection` The failure of detectability is null jointly. -/
theorem generic_detection (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (p : CF E X) (hp : Family N p) :
    N.IsGenericNull {θ | N.IsMetric θ ∧ ¬ CFDetectable N (p θ)} := by
  let I := {i : QuartetTree X × QuartetTree X // Tested N i.1 i.2}
  refine (IsGenericNull.iUnion (ι := I) fun i =>
    generic_comparison hN hb p hp i.1.1 i.1.2 i.2).mono ?_
  rintro θ ⟨hθ,hh⟩
  by_contra h
  have ok (s r : QuartetTree X) (ht : Tested N s r) : p θ r ≠ p θ s :=
    fun he => h (Set.mem_iUnion.mpr ⟨⟨(s,r),ht⟩,hθ,he⟩)
  refine hh ⟨fun s hs => ⟨fun r hr => ok s r ⟨hr,Or.inl hs⟩,hp.symmetry θ hθ s hs⟩,?_⟩
  intro q _ hq r hr s hs hn
  have hu := mem_treesOn.mp hs
  exact ok s r ⟨QuartetTree.mem_alternatives.mpr ⟨(mem_treesOn.mp hr).trans hu.symm,hn⟩,
    Or.inr (by rwa [hu])⟩

omit [Fintype V] [Fintype E] in
/-- `thm:reconstruction` Detectable population factors recover the reduced unrooted tree of blobs. -/
theorem reconstruct_detectable (hN : N.IsPhylogenetic) (hX : 4 ≤ Fintype.card X)
    (p : QuartetTree X → ℝ) (hp : CFDetectable N p)
    (δ : ℝ) (hδ : δ < 2) (M : TreeBuilder X) (hM : IsExactBuilder M) :
    reconstruct p δ M = treeOfBlobs N := by
  exact Tinnik.tinnikOf_eq_of_relaxed hN hX hδ hM
    (fun q hq h => ⟨hq,hp.blob q hq h⟩)
    (fun _ h => ⟨h.1,isBQuartet_of_not_isTreelike hN ((hp.not_isTreelike_iff h.1).mpr h.2)⟩)
    (fun s h => (hp.inducedCutSplit_iff s).mpr h)
    (fun s h => Or.inl (hp.cut s h))

/-- `thm:reconstruction` Population reconstruction succeeds outside a generic null set. -/
theorem recover_family (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (p : CF E X) (hp : Family N p) :
    ∃ A, N.IsGenericNull A ∧ ∀ θ, N.IsMetric θ → θ ∉ A →
      ∀ δ, δ < 2 → ∀ M : TreeBuilder X, IsExactBuilder M →
        reconstruct (p θ) δ M = treeOfBlobs N := by
  refine ⟨_,generic_detection hN hb p hp,?_⟩
  intro θ hθ ha δ hd M hm
  exact reconstruct_detectable hN hX (p θ) (by_contra fun hn => ha ⟨hθ,hn⟩) δ hd M hm

end CorrelatedToB
