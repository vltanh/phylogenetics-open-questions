import WeightedConversion.FrontierDPDefs
import WeightedConversion.Frontier
import WeightedConversion.FrontierCost

namespace WeightedConversion
namespace Frontier

variable {α : Type*} [DecidableEq α]

theorem leafNative_size (F : List (Tree α)) :
    leafNative F+F.length = (F.map Tree.size).sum := by
  induction F with
  | nil => simp [leafNative]
  | cons G F ih =>
    have hp := size_pos G
    simp only [leafNative,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem iso_list_size {F J : List (Tree α)} (h : List.Forall₂ Cone.Iso F J) :
    (F.map Tree.size).sum = (J.map Tree.size).sum := by
  induction h with
  | nil => rfl
  | cons hG hF ih => simp [Cone.Iso.size_eq hG,ih]

theorem liveRoots_labels {S : Tree α} (Rs : Forest S) :
    ∀ G ∈ liveRoots Rs, G.labels ⊆ S.labels := by
  induction Rs with
  | nil => simp [liveRoots]
  | cons R Rs ih =>
    cases hp : R.project with
    | none => simpa [liveRoots,hp] using ih
    | some T =>
      intro G hG
      have hm : G = T ∨ G ∈ liveRoots Rs := by simpa [liveRoots,hp] using hG
      rcases hm with rfl | hm
      · simpa [hp,optionLabels] using project_labels_subset R
      · exact ih G hm

theorem iso_list_labels {F J : List (Tree α)} (h : List.Forall₂ Cone.Iso F J)
    (S : Tree α) :
    (∀ G ∈ F, G.labels ⊆ S.labels) → ∀ G ∈ J, G.labels ⊆ S.labels := by
  induction h with
  | nil => simp
  | @cons A B As Bs hAB htail ih =>
    intro hl G hG
    rcases List.mem_cons.mp hG with rfl | hm
    · rw [← Cone.Iso.labels_eq hAB]
      exact hl A (by simp)
    · exact ih (fun T hT => hl T (by simp [hT])) G hm

theorem realizes_labels {S : Tree α} {Rs : Forest S} {F : List (Tree α)} {k : ℕ}
    (h : Realizes Rs F k) : ∀ G ∈ F, G.labels ⊆ S.labels := by
  exact iso_list_labels h.1 S (liveRoots_labels Rs)

/-- A terminal-species history is literally a duplication/loss tree. -/
theorem leaf_history_events {a : α} (R : History (.leaf a)) :
    R.dups = Multiset.replicate R.D (.leaf a) ∧
    R.losses = Multiset.replicate R.L (.leaf a) ∧
    R.D+1 = R.L+Cone.observedSize R.project := by
  cases R with
  | loss S => simp [History.dups,History.losses,History.D,History.L,History.project,
      Cone.observedSize,Multiset.replicate_succ]
  | tip a => simp [History.dups,History.losses,History.D,History.L,History.project,
      Cone.observedSize,Tree.size]
  | dup R Q =>
    have hr := leaf_history_events R
    have hq := leaf_history_events Q
    have hD : (History.dup R Q).D = R.D+Q.D+1 := by
      simp only [History.D,History.dups,Multiset.card_add,Multiset.card_singleton]
      omega
    have hL : (History.dup R Q).L = R.L+Q.L := by
      simp [History.L,History.losses]
    refine ⟨?_,?_,?_⟩
    · rw [hD]
      simp [History.dups,hr.1,hq.1,Multiset.replicate_add,Multiset.replicate_succ,
        ← Multiset.singleton_add,add_assoc,add_comm,add_left_comm]
    · rw [hL]
      simp [History.losses,hr.2.1,hq.2.1,Multiset.replicate_add]
    · rw [hD,hL]
      simp only [History.project,Cone.observedSize_merge]
      have hr' := hr.2.2
      have hq' := hq.2.2
      omega
termination_by General.historyNodes R
decreasing_by all_goals simp_wf <;> (try subst_vars) <;> simp only [General.historyNodes] <;> omega

theorem leaf_forest_events {a : α} (Rs : Forest (.leaf a)) :
    dups Rs = Multiset.replicate (dups Rs).card (.leaf a) ∧
    losses Rs = Multiset.replicate (losses Rs).card (.leaf a) ∧
    (dups Rs).card+Rs.length = (losses Rs).card+(liveRoots Rs |>.map Tree.size).sum := by
  induction Rs with
  | nil => simp [dups,losses,liveRoots]
  | cons R Rs ih =>
    have hr := leaf_history_events R
    have hD : (dups (R::Rs)).card = R.D+(dups Rs).card := by
      simp [dups,History.D]
    have hL : (losses (R::Rs)).card = R.L+(losses Rs).card := by
      simp [losses,History.L]
    refine ⟨?_,?_,?_⟩
    · rw [hD]
      simp only [dups, Multiset.replicate_add]
      exact congrArg₂ (· + ·) hr.1 ih.1
    · rw [hL]
      simp only [losses, Multiset.replicate_add]
      exact congrArg₂ (· + ·) hr.2.1 ih.2.1
    · rw [hD,hL]
      have hb := hr.2.2
      have hprev := ih.2.2
      cases hp : R.project <;>
        simp [liveRoots,hp,Cone.observedSize] at hb ⊢ <;> omega

theorem deadRoots_le_losses {S : Tree α} (Rs : Forest S) :
    deadRoots Rs ≤ (losses Rs).card := by
  induction Rs with
  | nil => simp [deadRoots,losses]
  | cons R Rs ih =>
    have hp := General.terminal_count_pos R
    cases he : R.project with
    | none =>
      simp only [he, Cone.observedSize, Nat.add_zero, History.L] at hp
      simp [deadRoots,he,losses,Multiset.card_add]
      omega
    | some G =>
      simp [deadRoots,he,losses,Multiset.card_add]
      omega

/-- The leaf recurrence is a lower bound for every actual forest realization. -/
theorem terminal_lower_bound {a : α} (Rs : Forest (.leaf a)) (F : List (Tree α)) (k : ℕ)
    (hr : Realizes Rs F k) (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    General.cellCost d l c (leafNative F) k ≤ price Rs d l c := by
  have he := leaf_forest_events Rs
  have hbalance := he.2.2
  have hs := iso_list_size hr.1
  have hn := leafNative_size F
  have hroot := root_count Rs
  have hlen := hr.1.length_eq
  have hloss := deadRoots_le_losses Rs
  have hk := hr.2
  have hL : (losses Rs).card = k+((losses Rs).card-k) := by omega
  have hD : (dups Rs).card = leafNative F+((losses Rs).card-k) := by
    have hdroot := hr.2
    omega
  have hprice : price Rs d l c = General.cellCost d l c (leafNative F) k+
      ((losses Rs).card-k : ℕ)*min (d+l) c := by
    calc
      price Rs d l c = General.cellCost d l c (dups Rs).card (losses Rs).card :=
        price_leaf Rs _ _ he.1 he.2.1 d l c
      _ = General.cellCost d l c (leafNative F+((losses Rs).card-k))
          (k+((losses Rs).card-k)) := congrArg₂ (General.cellCost d l c) hD hL
      _ = _ := General.cellCost_add_both d l c (leafNative F) k ((losses Rs).card-k)
  have hnneg := mul_nonneg (Nat.cast_nonneg ((losses Rs).card-k) :
    (0 : ℝ) ≤ ((losses Rs).card-k : ℕ)) (le_min (add_nonneg hd hl) hc)
  linarith

/-- Realize an arbitrary same-species observed clade with exactly size-1
literal native duplications and no losses. -/
theorem terminal_tree (a : α) (G : Tree α) (hG : G.labels ⊆ (Tree.leaf a).labels) :
    ∃ R : History (.leaf a), R.project = some G ∧
      R.dups = Multiset.replicate (G.size-1) (.leaf a) ∧ R.losses = 0 := by
  induction G with
  | leaf b =>
    have hb : b = a := Finset.mem_singleton.mp (hG (by simp [Tree.labels]))
    subst b
    exact ⟨.tip a,rfl,by simp [History.dups,Tree.size],rfl⟩
  | fork G H ihG ihH =>
    have hg : G.labels ⊆ (Tree.leaf a).labels := fun b hb => hG (by simp [Tree.labels,hb])
    have hh : H.labels ⊆ (Tree.leaf a).labels := fun b hb => hG (by simp [Tree.labels,hb])
    obtain ⟨R,hR,hD,hL⟩ := ihG hg
    obtain ⟨Q,hQ,hD',hL'⟩ := ihH hh
    have hcnt : (G.size+H.size)-1 = (G.size-1)+(H.size-1)+1 := by
      have := size_pos G; have := size_pos H; omega
    refine ⟨.dup R Q,by simp [History.project,hR,hQ,merge],?_,?_⟩
    · simp [History.dups,hD,hD',Tree.size,hcnt,Multiset.replicate_add,
        Multiset.replicate_succ,← Multiset.singleton_add,add_assoc,add_comm,add_left_comm]
    · simp [History.losses,hL,hL']

theorem terminal_live_forest (a : α) (F : List (Tree α))
    (hF : ∀ G ∈ F, G.labels ⊆ (Tree.leaf a).labels) :
    ∃ Rs : Forest (.leaf a), Matches Rs F ∧
      dups Rs = Multiset.replicate (leafNative F) (.leaf a) ∧ losses Rs = 0 := by
  induction F with
  | nil => exact ⟨[],.nil,rfl,rfl⟩
  | cons G F ih =>
    obtain ⟨R,hR,hD,hL⟩ := terminal_tree a G (hF G (by simp))
    obtain ⟨Rs,hRs,hD',hL'⟩ := ih (fun T hT => hF T (by simp [hT]))
    refine ⟨R::Rs,List.Forall₂.cons ?_ hRs,?_,?_⟩
    · simpa only [hR] using Cone.optionIso_refl (some G)
    · simp [dups,hD,hD',leafNative,Multiset.replicate_add]
    · simp [losses,hL,hL']

/-- The leaf transition has an actual forest witness attaining its value. -/
theorem terminal_realization (a : α) (F : List (Tree α)) (k : ℕ)
    (hF : ∀ G ∈ F, G.labels ⊆ (Tree.leaf a).labels) (d l c : ℝ) :
    ∃ Rs : Forest (.leaf a), Realizes Rs F k ∧
      price Rs d l c = General.cellCost d l c (leafNative F) k := by
  obtain ⟨Ls,hLs,hD,hL⟩ := terminal_live_forest a F hF
  let Es := List.replicate k (History.loss (.leaf a))
  have he := loss_forest (Tree.leaf a) k
  have hh := matches_live hLs
  refine ⟨Ls++Es,?_,?_⟩
  · refine ⟨?_,?_⟩
    · simpa [Es,liveRoots_append,dead_liveRoots _ he.1] using hh.1
    · simp [Es,deadRoots_append,hh.2,dead_count _ he.1]
  · apply price_leaf
    · simp [Es,dups_append,hD,he.2.1]
    · simp [Es,losses_append,hL,he.2.2]

end Frontier
end WeightedConversion
