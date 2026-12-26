module

public import FixingExtremum.Partition
public import FixingExtremum.Restriction
public import FixingExtremum.Exceptional
public import FixingExtremum.Taxa
public import FixingExtremum.Sharp

@[expose] public section

namespace FixingExtremum

variable {α : Type*} [DecidableEq α]

private theorem cut_step {k : ℕ} (hk : 3 ≤ k)
    {U : Finset α} {D P : Finset (Finset α)} {v : α} (hv : v ∈ U)
    (un : Uniform k U D) (st : Stable U D) (nc : NoCut k U D)
    (part : IsPartition k (U.erase v) P)
    (allMissing : ∀ F, Transversal P F → F ∈ D)
    (ih : ∀ Y : Finset α, Y.card < U.card → ∀ E : Finset (Finset α),
      Uniform k Y E → Stable Y E → NoCut k Y E → E.Nonempty → 3*Y.card ≤ E.card + 3*k+1) :
    3*U.card ≤ D.card + 3*k+1 := by
  classical
  have pn : P.Nonempty := Finset.card_pos.mp (by rw [part.1]; omega)
  obtain ⟨A,ha,maxA⟩ := P.exists_max_image Finset.card pn
  let B := P.erase A
  let p := ∏ C ∈ B, C.card
  let e := ∑ C ∈ B, (C.card-1)
  have ncard : U.card = k + A.card + e := partition_excess hv part ha
  have pos (C) (hC : C ∈ B) : 0 < C.card :=
    Finset.card_pos.mpr (part.2.1 C (Finset.mem_of_mem_erase hC))
  have le (C) (hC : C ∈ B) : C.card ≤ A.card := maxA C (Finset.mem_of_mem_erase hC)
  have inside : A ⊆ U := (part.2.2.1 A ha).trans (Finset.erase_subset ..)
  have lower : ∀ x ∈ A, p + 1 ≤ (profile U A D x).card :=
    partition_profile_bound part ha hv st nc allMissing
  by_cases mixed : ∃ x ∈ A, ∃ y ∈ A, profile U A D x ≠ profile U A D y
  · have a2 : 2 ≤ A.card := by
      obtain ⟨x,hx,y,hy,ne⟩ := mixed
      exact Finset.one_lt_card.mpr ⟨x,hx,y,hy,fun eq => ne (eq ▸ rfl)⟩
    have count := mixed_profiles_bound st inside lower mixed
    rcases mixed_arithmetic B Finset.card a2 pos le with h | ⟨ha2,he,hp⟩
    · change 3 * (A.card + e) ≤ A.card * (p+1) + (A.card-1) + 1 at h
      omega
    · change e = 1 at he
      change p = 2 at hp
      have pw : PairwiseBlocks B := fun C hC C' hC' ne => part.2.2.2.1 C
        (Finset.mem_of_mem_erase hC) C' (Finset.mem_of_mem_erase hC') ne
      have sc : (sections B).card = 2 := (card_sections B pw).trans hp
      obtain ⟨t,ht,s,hs,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (sections B).card)
      have avoids (t) (ht : t ∈ sections B) : v ∉ t :=
        fun h => Finset.notMem_erase v U (Finset.mem_sdiff.mp (section_outside part ha ht h)).1
      have va : v ∈ U \ A := Finset.mem_sdiff.mpr ⟨hv,fun h =>
        Finset.notMem_erase v U (part.2.2.1 A ha h)⟩
      have bnd := exceptional_mixed_bound st un inside ha2 va (avoids t ht) (avoids s hs) hne
        (fun z hz => ⟨sections_in_profile part ha allMissing hz ht,
          sections_in_profile part ha allMissing hz hs⟩) (by simpa [hp] using lower) mixed
      omega
  · push Not at mixed
    have p2 : 2 ≤ p := equal_profiles_product_two part ha hv st nc allMissing mixed
    have a2 : 2 ≤ A.card := by
      by_contra! small
      have ones : ∀ C ∈ B, C.card = 1 := fun C hC => by have := le C hC; have := pos C hC; omega
      have hp : p = 1 := Finset.prod_eq_one ones
      omega
    obtain ⟨x,hx⟩ := part.2.1 A ha
    exact compress_bound un st nc inside a2 hx (fun y hy => mixed y hy x hx)
      (fun y hy => by have := lower y hy; omega) ih

/-- **Theorem 2.3** (`thm:lower`). A nonempty stable k-uniform missing family containing no complete
partition cut has at least 3(n-k)-1 members. Addition avoids truncated subtraction. -/
theorem stable_deficit_bound {k : ℕ} (hk : 3 ≤ k) (U : Finset α) (D : Finset (Finset α))
    (un : Uniform k U D) (st : Stable U D) (nc : NoCut k U D) (ne : D.Nonempty) :
    3 * U.card ≤ D.card + 3*k+1 := by
  classical
  induction hsize : U.card using Nat.strong_induction_on generalizing U D with
  | ind n ih =>
    have smaller (Y : Finset α) (lt : Y.card < U.card) (E : Finset (Finset α))
        (u : Uniform k Y E) (s : Stable Y E) (c : NoCut k Y E) (e : E.Nonempty) :
        3*Y.card ≤ E.card + 3*k+1 := by
      exact ih Y.card (hsize ▸ lt) Y E u s c e rfl
    obtain ⟨F,hF⟩ := ne
    by_cases little : U.card ≤ k
    · omega
    have fsub := (un F hF).1
    have fc := (un F hF).2
    have bad : ¬U ⊆ F := fun s => little (fc ▸ Finset.card_le_card s)
    obtain ⟨v,hv,vf⟩ := Finset.not_subset.mp bad
    let Y := U.erase v
    let E := D.filter (· ⊆ Y)
    have non : E.Nonempty := ⟨F,Finset.mem_filter.mpr ⟨hF,fun x hx =>
      Finset.mem_erase.mpr ⟨fun eq => vf (eq ▸ hx),fsub hx⟩⟩⟩
    by_cases nc' : NoCut k Y E
    · have yc : Y.card < U.card := Finset.card_erase_lt_of_mem hv
      have sy := smaller Y yc E (restrict_uniform un)
        (restrict_stable (Finset.erase_subset ..) st) nc' non
      have deg := degree_at_least_three (by omega : 2 ≤ k) un st nc ⟨F,hF⟩ hv
      have eq := restriction_complement_count un v
      change E.card + _ = D.card at eq
      have size : Y.card = U.card - 1 := Finset.card_erase_of_mem hv
      omega
    · unfold NoCut at nc'
      push Not at nc'
      obtain ⟨P,part,all⟩ := nc'
      have missing F (tr : Transversal P F) : F ∈ D := (Finset.mem_filter.mp (all F tr)).1
      simpa [hsize] using cut_step hk hv un st nc part missing smaller

/-- Fischer--Pott Conjecture 1 in its quartet coverage formulation. The
subtraction is grouped to accord with truncated natural-number arithmetic. -/
theorem fischer_pott_upper {U : Finset α} {Q : Finset (Finset α)}
    (covered : Q ⊆ U.powersetCard 4) (decisive : NoCut 4 U (cover4 U Q))
    (failed : ¬Relation.ReflTransGen (FixingStep U) (cover4 U Q) ∅) :
    Q.card ≤ U.card.choose 4 - (3*U.card-13) :=
  coverage_bound_of_stable_bound covered decisive failed (fun D un ne st nc => by
    have h := stable_deficit_bound (by decide : 3 ≤ 4) U D un st nc ne
    omega)

/-- The same upper bound for collections of arbitrary taxon sets. -/
theorem fischer_pott_loci {U : Finset α} {loci : Finset (Finset α)}
    (decisive : DecisiveCoverage U loci)
    (failed : ¬FixingTaxonTraceable U loci) :
    (coveredQuartets U loci).card ≤ U.card.choose 4 - (3*U.card-13) :=
  fischer_pott_upper (coveredQuartets_subset ..) (decisiveCoverage_iff_noCut.mp decisive) failed

/-- **Theorem 1.1**(c) (`thm:main`). Strictly above the sharp threshold, the fixing test
recognizes precisely the locus collections satisfying the four-way partition property. -/
theorem dense_fixing_iff {U : Finset α} {loci : Finset (Finset α)}
    (dense : U.card.choose 4 - (3*U.card-13) < (coveredQuartets U loci).card) :
    FixingTaxonTraceable U loci ↔ DecisiveCoverage U loci := by
  refine ⟨fun done => decisiveCoverage_iff_noCut.mpr (traceable_implies_noCut done), ?_⟩
  intro dec
  by_contra failed
  exact (Nat.not_lt_of_ge (fischer_pott_loci dec failed)) dense

/-- Attainable coverage counts for decisive locus collections on which
the fixing procedure stops with missing quadruples. -/
def untraceableCounts (U : Finset α) : Set ℕ :=
  {m | ∃ loci : Finset (Finset α), DecisiveCoverage U loci ∧
    ¬FixingTaxonTraceable U loci ∧ (coveredQuartets U loci).card = m}

/-- **Theorem 1.1**(a) and (b) (`thm:main`). The exact maximum, attained on each given finite
set of at least six taxon labels. -/
theorem fischer_pott_maximum (U : Finset α) (hn : 6 ≤ U.card) :
    IsGreatest (untraceableCounts U) (U.card.choose 4 - (3*U.card-13)) := by
  obtain ⟨D,un,st,nc,ne,card⟩ := all_taxon_sets_attain U (by decide : 3 ≤ 4) hn
  obtain ⟨Q,sub,dec,failed,sz⟩ := stable_attains_coverage un ne st nc
  have eq := coveredQuartets_eq_self sub
  have dsize : D.card = 3*U.card-13 := by omega
  constructor
  · refine ⟨Q, ?_, ?_, ?_⟩
    · exact decisiveCoverage_iff_noCut.mpr (by simpa only [eq] using dec)
    · change ¬Relation.ReflTransGen _ (cover4 U (coveredQuartets U Q)) ∅
      rw [eq]
      exact failed
    · simpa [eq,dsize] using sz
  · rintro m ⟨loci,hl,hf,rfl⟩
    exact fischer_pott_loci hl hf

/-- **Remark 4.3** (`rem:extremal`). At the maximum no fixing step applies: the uncovered quadruples
of a decisive collection that is not fixing taxon traceable and covers `C(n,4) - (3n - 13)` of them
already form a stable family. -/
theorem extremal_no_step {U : Finset α} {loci : Finset (Finset α)}
    (decisive : DecisiveCoverage U loci) (failed : ¬FixingTaxonTraceable U loci)
    (extremal : (coveredQuartets U loci).card = U.card.choose 4 - (3*U.card-13)) :
    ∀ D', ¬FixingStep U (cover4 U (coveredQuartets U loci)) D' := by
  let Q := coveredQuartets U loci
  obtain ⟨D, steps, done⟩ := fixing_ends U (cover4 U Q)
  obtain ⟨st, small, -⟩ := fixing_ends_with_largest_stable U steps done
  have uni : Uniform 4 U D := uniform_iff_subset.mpr (small.trans Finset.sdiff_subset)
  have hn : D.Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty.mp empty] at steps
    exact failed steps
  have lb := stable_deficit_bound (by decide : 3 ≤ 4) U D uni st
    (noCut_of_subset (decisiveCoverage_iff_noCut.mp decisive) small) hn
  have cnt := cover4_count (uniform_iff_subset.mpr (coveredQuartets_subset U loci))
  have le := Finset.card_le_card small
  have eq : D = cover4 U Q := Finset.eq_of_subset_of_card_le small (by
    change (cover4 U Q).card + Q.card = _ at cnt
    change Q.card = _ at extremal
    omega)
  intro D' step
  exact done D' (eq ▸ step)

/-- **Corollary 3.3** (`cor:sharp`), which is **Theorem 1.2** (`thm:uniform`). The sharp deficit for
the uniform generalization, on arbitrary vertex labels. -/
theorem minimum_stable_deficit {k : ℕ} (U : Finset α) (hk : 3 ≤ k) (hn : k+2 ≤ U.card) :
    IsLeast {m : ℕ | ∃ D : Finset (Finset α), Uniform k U D ∧ Stable U D ∧ NoCut k U D ∧
      D.Nonempty ∧ D.card = m} (3*(U.card-k)-1) := by
  constructor
  · exact all_taxon_sets_attain U hk hn
  · rintro m ⟨D,un,st,nc,ne,rfl⟩
    have h := stable_deficit_bound hk U D un st nc ne
    omega

end FixingExtremum
