import WeightedConversion.ConeModel
import WeightedConversion.Sharp

namespace WeightedConversion
namespace Cone

variable {α : Type*} [DecidableEq α]

theorem Iso.labels_eq {A B : Tree α} (h : Iso A B) : A.labels = B.labels := by
  induction h with
  | leaf a => rfl
  | fork hA hB ihA ihB => simp [Tree.labels,ihA,ihB]
  | crossed hA hB ihA ihB => simp [Tree.labels,ihA,ihB,Finset.union_comm]

theorem cherry_iso {A B C D : Tree α} (h : Iso A C) (k : Iso B D) :
    Tree.cherry A B = Tree.cherry C D := by
  cases h <;> cases k <;> rfl

theorem cherry_comm (A B : Tree α) : Tree.cherry A B = Tree.cherry B A := by
  cases A <;> cases B <;> simp [Tree.cherry,eq_comm]

theorem Iso.cherries_eq {A B : Tree α} (h : Iso A B) : A.cherries = B.cherries := by
  induction h with
  | leaf a => rfl
  | fork hA hB ihA ihB => simp only [Tree.cherries,ihA,ihB,cherry_iso hA hB]
  | crossed hA hB ihA ihB =>
    simp only [Tree.cherries,ihA,ihB,cherry_iso hA hB,cherry_comm]
    omega

theorem optionIso_labels {P Q : Option (Tree α)} (h : OptionIso P Q) :
    optionLabels P = optionLabels Q := by
  cases P <;> cases Q <;> simp_all [OptionIso,optionLabels]
  exact Iso.labels_eq h

theorem optionIso_cherries {P Q : Option (Tree α)} (h : OptionIso P Q) :
    optionCherries P = optionCherries Q := by
  cases P <;> cases Q <;> simp_all [OptionIso,optionCherries]
  exact Iso.cherries_eq h

theorem losses_below {S T : Tree α} (R : History S) (h : T ∈ R.losses) : Below T S := by
  induction R with
  | loss S =>
    have he : T = S := by simpa [History.losses] using h
    subst T
    exact .here S
  | tip a => simp [History.losses] at h
  | dup R Q ihR ihQ =>
    rcases Multiset.mem_add.mp h with h | h
    · exact ihR h
    · exact ihQ h
  | split R Q ihR ihQ =>
    rcases Multiset.mem_add.mp h with h | h
    · exact .left (ihR h)
    · exact .right (ihQ h)

theorem not_spans_left {A B : Tree α} (R : History (.fork A B))
    (hd : Disjoint A.labels B.labels) (hp : optionLabels R.project ⊆ A.labels) :
    ¬ spans R := by
  intro h
  rcases right_cover_witness R rfl h.2 with ⟨a,ha,hB⟩
  exact Finset.disjoint_left.mp hd (hp ha) hB

theorem not_spans_right {A B : Tree α} (R : History (.fork A B))
    (hd : Disjoint A.labels B.labels) (hp : optionLabels R.project ⊆ B.labels) :
    ¬ spans R := by
  intro h
  rcases left_cover_witness R rfl h.1 with ⟨a,ha,hA⟩
  exact Finset.disjoint_left.mp hd hA (hp ha)

theorem doubled_not_in_left (A B : Tree α) (hd : Disjoint A.labels B.labels) :
    ¬ (Tree.fork A B).doubled.labels ⊆ A.labels := by
  intro h
  rcases labels_nonempty B with ⟨b,hb⟩
  have hmem : b ∈ (Tree.fork A B).doubled.labels := by
    simpa only [labels_doubled,Tree.labels] using Finset.mem_union.mpr (Or.inr hb)
  exact Finset.disjoint_left.mp hd (h hmem) hb

theorem doubled_not_in_right (A B : Tree α) (hd : Disjoint A.labels B.labels) :
    ¬ (Tree.fork A B).doubled.labels ⊆ B.labels := by
  intro h
  rcases labels_nonempty A with ⟨a,ha⟩
  have hmem : a ∈ (Tree.fork A B).doubled.labels := by
    simpa only [labels_doubled,Tree.labels] using Finset.mem_union.mpr (Or.inl ha)
  exact Finset.disjoint_left.mp hd ha (h hmem)

/-- The two species daughters of a doubled-tree projection cannot be
interchanged or hidden, because their nonempty taxon sets are disjoint. -/
theorem split_doubled_iso {A B : Tree α} (X : History A) (Y : History B)
    (hd : Disjoint A.labels B.labels)
    (h : OptionIso (History.split X Y).project (some (Tree.fork A B).doubled)) :
    OptionIso X.project (some A.doubled) ∧ OptionIso Y.project (some B.doubled) := by
  have hlabels := optionIso_labels h
  have hxsub := project_labels_subset X
  have hysub := project_labels_subset Y
  cases hx : X.project with
  | none =>
    have he : optionLabels Y.project = (Tree.fork A B).doubled.labels := by
      simpa [History.project,hx,optionLabels] using hlabels
    exact False.elim (doubled_not_in_right A B hd (by simpa only [he] using hysub))
  | some C =>
    cases hy : Y.project with
    | none =>
      have he : optionLabels X.project = (Tree.fork A B).doubled.labels := by
        simpa [History.project,hy,optionLabels] using hlabels
      exact False.elim (doubled_not_in_left A B hd (by simpa only [he] using hxsub))
    | some D =>
      have hi : Iso (.fork C D) (.fork A.doubled B.doubled) := by
        simpa [History.project,hx,hy,merge,Tree.doubled,OptionIso] using h
      cases hi with
      | fork hC hD => exact ⟨hC,hD⟩
      | crossed hC hD =>
        have he : C.labels = B.labels := by simpa only [labels_doubled] using hC.labels_eq
        rcases labels_nonempty B with ⟨b,hb⟩
        have hbC : b ∈ optionLabels X.project := by simpa [hx,optionLabels,he] using hb
        exact False.elim (Finset.disjoint_left.mp hd (hxsub hbC) hb)

theorem normal_dup_not_doubled {A B : Tree α} (X Y : History (.fork A B))
    (hd : Disjoint A.labels B.labels) (hn : Normal (.dup X Y))
    (h : OptionIso (History.dup X Y).project (some (Tree.fork A B).doubled)) : False := by
  cases hx : X.project with
  | none => exact hn.2.2.1 hx
  | some C =>
    cases hy : Y.project with
    | none => exact hn.2.2.2.1 hy
    | some D =>
      have hi : Iso (.fork C D) (.fork A.doubled B.doubled) := by
        simpa [History.project,hx,hy,merge,Tree.doubled,OptionIso] using h
      cases hi with
      | fork hC hD =>
        have hc : optionLabels X.project ⊆ A.labels := by
          have he := hC.labels_eq
          simpa [hx,optionLabels,labels_doubled] using he.le
        have hd' : optionLabels Y.project ⊆ B.labels := by
          have he := hD.labels_eq
          simpa [hy,optionLabels,labels_doubled] using he.le
        exact hn.2.2.2.2.elim (not_spans_left X hd hc) (not_spans_right Y hd hd')
      | crossed hC hD =>
        have hc : optionLabels X.project ⊆ B.labels := by
          have he := hC.labels_eq
          simpa [hx,optionLabels,labels_doubled] using he.le
        have hd' : optionLabels Y.project ⊆ A.labels := by
          have he := hD.labels_eq
          simpa [hy,optionLabels,labels_doubled] using he.le
        exact hn.2.2.2.2.elim (not_spans_right X hd hc) (not_spans_left Y hd hd')

/-- Full family rigidity for unordered observed trees: a normal doubled-tree
history has no loss occurrence, hence no conversion at any weight. -/
theorem normal_doubled_no_losses (S : Tree α) (hS : S.unique) (R : History S)
    (hn : Normal R) (hp : OptionIso R.project (some S.doubled)) : R.L = 0 := by
  induction S with
  | leaf a =>
    have hlive : R.project ≠ none := by intro h; simpa [h,OptionIso] using hp
    have hroot := normal_live_no_root_loss R hn hlive
    have hzero : R.losses = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro T hT
      have hb := losses_below R hT
      cases hb
      exact hroot hT
    simp [History.L,hzero]
  | fork A B ihA ihB =>
    cases R with
    | loss S => simp [History.project,OptionIso] at hp
    | dup X Y => exact False.elim (normal_dup_not_doubled X Y hS.2.2 hn hp)
    | split X Y =>
      have hproj := split_doubled_iso X Y hS.2.2 hp
      have hx := ihA hS.1 X hn.1 hproj.1
      have hy := ihB hS.2.1 Y hn.2 hproj.2
      change X.losses.card = 0 at hx
      change Y.losses.card = 0 at hy
      simp only [History.L,History.losses,Multiset.card_add]
      omega

theorem normal_doubled_cost_lower (S : Tree α) (hS : S.unique) (R : History S)
    (hn : Normal R) (hp : OptionIso R.project (some S.doubled))
    (P : Pairing R) (d l c : ℝ) (hd : 0 ≤ d) : (S.size : ℝ)*d ≤ P.cost d l c := by
  have hL := normal_doubled_no_losses S hS R hn hp
  have hC : P.C = 0 := by have := (pairing_card_bounds P).2; omega
  have hD := forced_cherries R hS
  have hch : optionCherries R.project = S.size :=
    (optionIso_cherries hp).trans (by simp only [optionCherries, cherries_doubled])
  rw [hch] at hD
  have hDr : (S.size : ℝ) ≤ R.D := by exact_mod_cast hD
  simpa [Pairing.cost,hL,hC,mul_comm] using mul_le_mul_of_nonneg_right hDr hd

/-- Sharp general cost cone. Necessity uses the already established family;
sufficiency is the concrete all-history normalization, including zero costs. -/
theorem general_lca_weight_iff (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    UniformLca d l c ↔ d ≤ c := by
  constructor
  · intro h
    by_contra hdc
    obtain ⟨k,_,hbad⟩ := every_discount_fails d l c hc (lt_of_not_ge hdc) hl
    have hreserve : d + (k+1 : ℕ)*c < (k+1 : ℕ)*d := by
      rcases min_lt_iff.mp hbad with hbad | hbad
      · exact False.elim ((lt_irrefl _) hbad)
      · exact hbad
    let S := comb k
    have hS : S.unique := comb_unique k
    have hlive : (History.reserve S).project ≠ none := by simp [reserve_project]
    rcases h S hS (History.reserve S) hlive (reservePairing S) with ⟨Q,J,hn,hp,hcost⟩
    have hproj : OptionIso Q.project (some S.doubled) := by
      simpa only [reserve_project] using optionIso_symm hp
    have hlow := normal_doubled_cost_lower S hS Q (lca_mapped_normal Q hn) hproj J d l c hd
    have hprice : (reservePairing S).cost d l c = d + (k+1 : ℕ)*c := by
      simpa only [S,comb_size] using reserve_cost (comb k) d l c
    have hsize : S.size = k+1 := comb_size k
    rw [hprice] at hcost
    rw [hsize] at hlow
    linarith
  · intro hcd S hS R hLive P
    rcases lca_weighted_normalization hS R P d l c hd hl hcd with
      ⟨Q,J,_,hQ,hp,hcost⟩
    exact ⟨Q,J,hQ,hp,hcost⟩

end Cone
end WeightedConversion
