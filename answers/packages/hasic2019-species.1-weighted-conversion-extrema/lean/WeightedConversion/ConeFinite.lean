import WeightedConversion.ConeSharp

namespace WeightedConversion
namespace Cone

variable {α : Type*} [DecidableEq α]

@[simp] theorem observedSize_merge (P Q : Option (Tree α)) :
    observedSize (merge P Q) = observedSize P + observedSize Q := by
  cases P <;> cases Q <;> simp [merge,observedSize,Tree.size]

theorem Iso.size_eq {A B : Tree α} (h : Iso A B) : A.size = B.size := by
  induction h with
  | leaf a => rfl
  | fork hA hB ihA ihB => simp [Tree.size,ihA,ihB]
  | crossed hA hB ihA ihB => simp [Tree.size,ihA,ihB,Nat.add_comm]

theorem optionIso_size {P Q : Option (Tree α)} (h : OptionIso P Q) :
    observedSize P = observedSize Q := by
  cases P <;> cases Q <;> simp_all [OptionIso,observedSize]
  exact Iso.size_eq h

/-- With hidden duplications removed, each duplication branches into two
observed lineages and consumes an internal node of the observed gene tree. -/
theorem normal_dup_budget {S : Tree α} (R : History S) (h : Normal R) :
    R.D + liveBit R.project ≤ observedSize R.project := by
  induction R with
  | loss S => simp [History.D,History.dups,History.project,liveBit,observedSize]
  | tip a => simp [History.D,History.dups,History.project,liveBit,observedSize,Tree.size]
  | dup R Q ihR ihQ =>
    have hr := ihR h.1
    have hq := ihQ h.2.1
    have hpr := h.2.2.1
    have hpq := h.2.2.2.1
    cases ep : R.project <;> cases eq : Q.project <;>
      simp [History.D,History.dups,History.project,Multiset.card_add,
        liveBit,observedSize,merge,Tree.size,ep,eq] at * <;> omega
  | split R Q ihR ihQ =>
    have hr := ihR h.1
    have hq := ihQ h.2
    have hbit : liveBit (merge R.project Q.project) ≤ liveBit R.project + liveBit Q.project := by
      cases R.project <;> cases Q.project <;> simp [liveBit, merge]
    simp only [History.D, History.dups, History.project, Multiset.card_add, observedSize_merge]
      at hr hq ⊢
    omega

/-- A raw history with D duplications has at most |S|(D+1) terminal gene
and loss occurrences. This bound does not assume normal form. -/
theorem leaf_budget {S : Tree α} (R : History S) :
    R.L + observedSize R.project ≤ S.size * (R.D + 1) := by
  induction R with
  | loss S =>
    have h := size_pos S
    simp only [History.L,History.losses,Multiset.card_singleton,History.project,
      observedSize,History.D,History.dups,Multiset.card_zero]
    omega
  | tip a =>
    simp [History.L,History.losses,History.project,observedSize,History.D,History.dups,Tree.size]
  | @dup S R Q ihR ihQ =>
    simp only [History.L,History.losses,Multiset.card_add,History.project,
      observedSize_merge,History.D,History.dups,Multiset.card_singleton] at *
    nlinarith
  | @split A B R Q ihR ihQ =>
    have h1 : 0 ≤ A.size * Q.D := Nat.zero_le _
    have h2 : 0 ≤ B.size * R.D := Nat.zero_le _
    simp only [History.L,History.losses,Multiset.card_add,History.project,
      observedSize_merge,History.D,History.dups,Tree.size] at *
    nlinarith

/-- Normal-form costs are a finite set even when event weights are arbitrary
real numbers and some weights vanish. No well-ordering of real costs is used. -/
theorem normal_costs_finite (S G : Tree α) (d l c : ℝ) :
    (NormalCosts S G d l c).Finite := by
  classical
  let U := ((Finset.range (G.size+1)).product
    (Finset.range (S.size*(G.size+1)+1))).product (Finset.range (G.size+1))
  let price : (ℕ × ℕ) × ℕ → ℝ := fun x =>
    d * (x.1.1-x.2 : ℕ) + l * (x.1.2-x.2 : ℕ) + c*x.2
  apply (U.image price).finite_toSet.subset
  rintro v ⟨R,hn,hp,P,rfl⟩
  have hsize : observedSize R.project = G.size := by simpa [observedSize] using optionIso_size hp
  have hdb := normal_dup_budget R hn
  have hD : R.D ≤ G.size := by rw [hsize] at hdb; omega
  have hlb := leaf_budget R
  have hmon := Nat.mul_le_mul_left S.size (Nat.add_le_add_right hD 1)
  have hL : R.L ≤ S.size*(G.size+1) := by omega
  have hC : P.C ≤ G.size := le_trans (pairing_card_bounds P).1 hD
  change P.cost d l c ∈ U.image price
  apply Finset.mem_image.mpr
  refine ⟨((R.D,R.L),P.C),?_,rfl⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hD),
     Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hL)⟩,
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hC)⟩

theorem observed_tip_path (S : Tree α) (a : α) (h : a ∈ S.labels) :
    ∃ R : History S, R.project = some (.leaf a) := by
  induction S with
  | leaf b =>
    have he : a = b := by simpa [Tree.labels] using h
    subst b
    exact ⟨.tip a,rfl⟩
  | fork A B ihA ihB =>
    rcases Finset.mem_union.mp h with ha | hb
    · rcases ihA ha with ⟨R,hR⟩
      exact ⟨.split R (.loss B),by simp [History.project,hR]⟩
    · rcases ihB hb with ⟨R,hR⟩
      exact ⟨.split (.loss A) R,by simp [History.project,hR]⟩

theorem observed_history (S G : Tree α) (h : G.labels ⊆ S.labels) :
    ∃ R : History S, R.project = some G := by
  induction G with
  | leaf a => exact observed_tip_path S a (h (by simp [Tree.labels]))
  | fork A B ihA ihB =>
    have ha : A.labels ⊆ S.labels := Finset.Subset.trans Finset.subset_union_left h
    have hb : B.labels ⊆ S.labels := Finset.Subset.trans Finset.subset_union_right h
    rcases ihA ha with ⟨R,hR⟩
    rcases ihB hb with ⟨Q,hQ⟩
    exact ⟨.dup R Q,by simp [History.project,hR,hQ,merge]⟩

/-- A globally cheapest reconciliation is attained by an LCA-mapped
loss-extension for every valid gene/species input in the sharp cost cone. -/
theorem optimal_lca_exists (S G : Tree α) (hS : S.unique) (hG : G.labels ⊆ S.labels)
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hcd : d ≤ c) :
    ∃ Q : History S, ∃ J : Pairing Q,
      Normal Q ∧ LcaMapped Q ∧ OptionIso Q.project (some G) ∧
      IsLeast (GeneralCosts S G d l c) (J.cost d l c) := by
  rcases observed_history S G hG with ⟨R,hR⟩
  rcases normalize R (Pairing.none R) with ⟨T,I,hn,ht,_⟩
  have htg : OptionIso T.project (some G) := by
    simpa only [hR] using optionIso_symm ht
  have hnonempty : (NormalCosts S G d l c).Nonempty :=
    ⟨I.cost d l c,T,hn,htg,I,rfl⟩
  obtain ⟨v,hv,hmin⟩ := Set.exists_min_image (NormalCosts S G d l c) id
    (normal_costs_finite S G d l c) hnonempty
  rcases hv with ⟨Q,hQ,hproj,J,rfl⟩
  refine ⟨Q,J,hQ,normal_lca_mapped Q hS hQ,hproj,⟨?_,?_⟩⟩
  · exact ⟨Q,hproj,J,rfl⟩
  · rintro w ⟨U,hu,P,rfl⟩
    rcases weighted_normalization U P d l c hd hl hcd with ⟨V,K,hV,hUV,hcost⟩
    have hVG := optionIso_trans (optionIso_symm hUV) hu
    have hm := hmin (K.cost d l c) ⟨V,hV,hVG,K,rfl⟩
    exact le_trans hm hcost

/-- The exact universal weight cone, stated with actual global minimum
attainment and literal LCA mapping on every valid gene/species input. -/
theorem general_optimal_lca_iff (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    UniversalLcaOptimum d l c ↔ d ≤ c := by
  constructor
  · intro h
    apply (general_lca_weight_iff d l c hd hl hc).mp
    intro S hS R hLive P
    cases hp : R.project with
    | none => exact False.elim (hLive hp)
    | some G =>
      have hg : G.labels ⊆ S.labels := by
        simpa only [hp,optionLabels] using project_labels_subset R
      rcases h S hS G hg with ⟨Q,J,hQ,hproj,hmin⟩
      refine ⟨Q,J,hQ,?_,?_⟩
      · simpa only [hp] using optionIso_symm hproj
      · apply hmin.2
        exact ⟨R,by simpa only [hp] using optionIso_refl (some G),P,rfl⟩
  · intro hcd S hS G hG
    rcases optimal_lca_exists S G hS hG d l c hd hl hcd with
      ⟨Q,J,_,hQ,hp,hmin⟩
    exact ⟨Q,J,hQ,hp,hmin⟩

end Cone
end WeightedConversion
