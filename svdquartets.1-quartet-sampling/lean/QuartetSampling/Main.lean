import QuartetSampling.QuartetBridge
import QuartetSampling.Hierarchy
import QuartetSampling.Risk
import QuartetSampling.Sampling

namespace QuartetSampling
open Finset

/-- A query is an actual four-element subset of the `3*k` labelled taxa. -/
abbrev Query (k : ℕ) := {q : Finset (Taxon k) // q ∈ quartets k}

def queryWitness {k : ℕ} (i : Fin k) : Finset (Query k) :=
  Finset.univ.filter (fun q => triple i ⊆ q.val)

@[simp] theorem mem_queryWitness {k : ℕ} (i : Fin k) (q : Query k) :
    q ∈ queryWitness i ↔ triple i ⊆ q.val := by simp [queryWitness]

@[simp] theorem card_queries (k : ℕ) : Fintype.card (Query k) = (3*k).choose 4 := by
  rw [Fintype.card_coe,card_quartets]

@[simp] theorem card_queryWitness {k : ℕ} (i : Fin k) :
    (queryWitness i).card = 3*k-3 := by
  have heq : (queryWitness i).card = (witnesses i).card := by
    apply Finset.card_bij (fun q _ => q.val)
    · intro q hq
      exact Finset.mem_filter.mpr ⟨q.property, (mem_queryWitness i q).mp hq⟩
    · intro q₁ _ q₂ _ h
      exact Subtype.ext h
    · intro q hq
      have h := Finset.mem_filter.mp hq
      refine ⟨⟨q,h.1⟩,?_,rfl⟩
      exact (mem_queryWitness i _).mpr h.2
  rw [heq,card_witnesses]

theorem queryWitness_disjoint {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    Disjoint (queryWitness i) (queryWitness j) := by
  apply Finset.disjoint_left.mpr
  intro q hi hj
  have hi' : q.val ∈ witnesses i :=
    Finset.mem_filter.mpr ⟨q.property,(mem_queryWitness i q).mp hi⟩
  have hj' : q.val ∈ witnesses j :=
    Finset.mem_filter.mpr ⟨q.property,(mem_queryWitness j q).mp hj⟩
  exact Finset.disjoint_left.mp (witnesses_disjoint hij) hi' hj'

theorem queries_nonempty {k : ℕ} (hk : 2 ≤ k) : Nonempty (Query k) := by
  have hpos : 0 < (quartets k).card := by
    rw [card_quartets]
    exact Nat.choose_pos (by omega)
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨q,hq⟩⟩

theorem witness_at_most_half {k : ℕ} (hk : 2 ≤ k) :
    2 * ((3*k-3 : ℕ) : ℝ) ≤ (Fintype.card (Query k) : ℝ) := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have hh := Finset.card_le_card (Finset.subset_univ (queryWitness i ∪ queryWitness j))
  rw [Finset.card_union_of_disjoint (queryWitness_disjoint hij),
    card_queryWitness,card_queryWitness,Finset.card_univ] at hh
  exact_mod_cast (show 2*(3*k-3) ≤ Fintype.card (Query k) by omega)

abbrev SampleData (k m : ℕ) :=
  Fin m → Taxon k → Taxon k → Taxon k → Taxon k → Prop

def sampleObservation {k m : ℕ} (s : Fin m → Query k) (cfg : Configuration k) :
    SampleData k m := fun t => Observation cfg (s t).val

/-- Distinct configurations are distinct unrooted trees: some quartet separates them. -/
theorem all_quartets_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (fun cfg : Configuration k =>
      fun q : Query k => Observation cfg q.val) := by
  classical
  intro cfg cfg' heq
  funext i
  let c : Taxon k := (i,cfg i)
  let j : Fin k := if hi : i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hji : j ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hi : i.val=0
    · have hh : (1:ℕ)=i.val := by simpa [j,hi] using hv
      omega
    · have hh : (0:ℕ)=i.val := by simpa [j,hi] using hv
      exact hi hh.symm
  let d : Taxon k := (j,0)
  have hd : d ∉ triple i := by simpa [d] using hji
  obtain ⟨a,b,hab,hcherry⟩ := Finset.card_eq_two.mp (card_cherry cfg i)
  have haC : a ∈ cherry cfg i := by simp [hcherry]
  have hbC : b ∈ cherry cfg i := by simp [hcherry]
  have ha : a ∈ triple i := cherry_subset cfg i haC
  have hb : b ∈ triple i := cherry_subset cfg i hbC
  have hc : c ∈ triple i := by simp [c]
  have hac : a ≠ c := (Finset.mem_erase.mp haC).1
  have hbc : b ≠ c := (Finset.mem_erase.mp hbC).1
  have had : a ≠ d := by intro h; exact hd (h ▸ ha)
  have hbd : b ≠ d := by intro h; exact hd (h ▸ hb)
  have hcd : c ≠ d := by intro h; exact hd (h ▸ hc)
  let q : Query k := ⟨insert d (triple i),by
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.subset_univ _,by simp [hd]⟩⟩
  have ho : Observation cfg q.val a b c d := by
    refine ⟨?_,?_,?_,?_,hab,hac,had,hbc,hbd,hcd,?_⟩
    · exact Finset.mem_insert_of_mem ha
    · exact Finset.mem_insert_of_mem hb
    · exact Finset.mem_insert_of_mem hc
    · exact Finset.mem_insert_self _ _
    · exact (witnessing_split_iff cfg i ha hb hc hd hac hbc).mpr rfl
  have hprop : Observation cfg q.val a b c d = Observation cfg' q.val a b c d :=
    congrFun (congrFun (congrFun (congrFun (congrFun heq q) a) b) c) d
  have ho' : Observation cfg' q.val a b c d := hprop ▸ ho
  have hdisp : Displays cfg' a b c d := ho'.2.2.2.2.2.2.2.2.2.2
  exact ((witnessing_split_iff cfg' i ha hb hc hd hac hbc).mp hdisp).symm

/-- Risk averaged over the uniform ternary tree family and iid uniform query samples. -/
noncomputable def averageError {k m : ℕ}
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ) : ℝ :=
  expect (sampleWeight (Q := Query k) m)
    (fun s => conditionalError (sampleObservation s) (dec s))

/-- Expected error for one fixed target configuration, averaging only sample and decoder
randomness. The tree is fixed before the queries are sampled. -/
noncomputable def fixedError {k m : ℕ}
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (cfg : Configuration k) : ℝ :=
  expect (sampleWeight (Q := Query k) m)
    (fun s => 1 - dec s (sampleObservation s cfg) cfg)

theorem averageError_eq_mean_fixedError {k m : ℕ}
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ) :
    averageError dec = (∑ cfg, fixedError dec cfg) / (Fintype.card (Configuration k) : ℝ) := by
  classical
  have hC : (Fintype.card (Configuration k) : ℝ) ≠ 0 := by positivity
  have hs : ∀ s : Fin m → Query k,
      conditionalError (sampleObservation s) (dec s) =
      ∑ cfg, (1 - dec s (sampleObservation s cfg) cfg) /
        (Fintype.card (Configuration k) : ℝ) := by
    intro s
    simp only [conditionalError,←Finset.sum_div,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    field_simp <;> ring
  unfold averageError
  simp_rw [hs]
  rw [expect_sum]
  simp only [expect,fixedError]
  simp_rw [←mul_div_assoc,←Finset.sum_div]


theorem unseen_sample_error {k m : ℕ} (s : Fin m → Query k)
    (dec : SampleData k m → Configuration k → ℝ) (hd : Decoder dec)
    (hmiss : missingCount queryWitness s ≠ 0) :
    (2:ℝ)/3 ≤ conditionalError (sampleObservation s) dec := by
  obtain ⟨i,hi⟩ := (missingCount_ne_zero_iff queryWitness s).mp hmiss
  apply missing_coordinate_error i _ _ hd
  intro cfg cfg' hagree
  funext t
  apply observations_depend_on_witnesses
  intro j hj
  apply hagree
  intro hji
  subst j
  exact hi t ((mem_queryWitness i (s t)).mpr hj)

/-- Exact finite minimax obstruction for uniformly sampled quartets, even with a perfect
quartet oracle. The estimator can depend on the ordered sample and be randomized. -/
theorem quartet_sampling_lower_bound {k m : ℕ} (hk : 2 ≤ k)
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (hd : ∀ s, Decoder (dec s)) :
    let p : ℝ := ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ)
    let μ : ℝ := (k : ℝ) * (1-p)^m
    (2:ℝ)/3 * μ/(1+μ) ≤ averageError dec := by
  classical
  letI : Nonempty (Query k) := queries_nonempty hk
  let p : ℝ := ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ)
  let μ : ℝ := (k : ℝ) * (1-p)^m
  have hhalf := witness_at_most_half hk
  have hN : 0 < (Fintype.card (Query k) : ℝ) := by positivity
  have hp : p ≤ 1 := by
    dsimp [p]
    rw [←card_queries]
    apply (div_le_one hN).mpr
    nlinarith
  have hμ : 0 ≤ μ := by dsimp [μ]; exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hm := coupon_moments (I := Fin k) m queryWitness (3*k-3)
    card_queryWitness (fun i j hij => queryWitness_disjoint hij) hhalf
  have hmean : expect (sampleWeight (Q := Query k) m) (missingCount queryWitness) = μ := by
    simpa [μ,p,card_queries] using hm.1
  have hsecond : expect (sampleWeight (Q := Query k) m)
      (fun s => (missingCount queryWitness s)^2) ≤ μ^2+μ := by
    simpa [μ,p,card_queries] using hm.2
  apply error_of_second_moment _ _ _ (uniform_weights m).1 μ hμ hmean hsecond
  intro s
  by_cases hz : missingCount queryWitness s = 0
  · simpa [hz] using conditionalError_nonneg (sampleObservation s) (dec s) (hd s)
  · simpa [hz] using unseen_sample_error s (dec s) (hd s) hz

/-- The averaging argument gives a single fixed target; it is not chosen after seeing queries. -/
theorem fixed_target_lower_bound {k m : ℕ} (hk : 2 ≤ k)
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (hd : ∀ s, Decoder (dec s)) :
    let p : ℝ := ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ)
    let μ : ℝ := (k : ℝ) * (1-p)^m
    ∃ cfg : Configuration k, (2:ℝ)/3 * μ/(1+μ) ≤ fixedError dec cfg := by
  classical
  let p : ℝ := ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ)
  let μ : ℝ := (k : ℝ) * (1-p)^m
  have h := quartet_sampling_lower_bound hk dec hd
  rw [averageError_eq_mean_fixedError] at h
  have hC : 0 < (Fintype.card (Configuration k) : ℝ) := by positivity
  have hsum : (∑ _cfg : Configuration k, (2:ℝ)/3 * μ/(1+μ)) ≤
      ∑ cfg, fixedError dec cfg := by
    have hh := (le_div_iff₀ hC).mp h
    simpa [μ,p,mul_comm] using hh
  obtain ⟨cfg,_,hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨cfg,hc⟩

/-- An explicit necessary sample-budget inequality. -/
theorem necessary_quartet_budget {k m : ℕ} (hk : 2 ≤ k) (δ : ℝ)
    (hδ : δ < (2:ℝ)/3)
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (hd : ∀ s, Decoder (dec s)) (hsuccess : averageError dec ≤ δ) :
    (k : ℝ) * (1 - ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ))^m ≤
      3*δ/(2-3*δ) := by
  have hlower := quartet_sampling_lower_bound hk dec hd
  have hhalf := witness_at_most_half hk
  have hN : 0 < ((3*k).choose 4 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 4 ≤ 3*k by omega)
  have hp : ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ) ≤ 1 := by
    apply (div_le_one hN).mpr
    rw [card_queries] at hhalf
    nlinarith
  apply necessary_missing_budget
    (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hp) m)) hδ
  exact hlower.trans hsuccess

end QuartetSampling
