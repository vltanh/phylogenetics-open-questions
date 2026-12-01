module
public import QuartetApprox.Models
public section
namespace QuartetApprox

@[simp] theorem labels_substitute {α β} (g : α → Tree β) (t : Tree α) :
    labels (substitute g t) = (labels t).flatMap (fun x => labels (g x)) := by
  induction t with
  | tip x => simp [substitute, labels]
  | fork a b ha hb => simp [substitute, labels, ha, hb]

@[simp] theorem labels_ne_nil {α} (t : Tree α) : labels t ≠ [] := by
  induction t with
  | tip x => simp [labels]
  | fork a b ha hb => simp [labels, ha, hb]

/-- Pruning preserves exactly the selected labeled leaves, including their order. -/
theorem labels_prune {α} (keep : α → Bool) (t : Tree α) :
    (prune keep t).map labels =
      if (labels t).filter keep = [] then none else some ((labels t).filter keep) := by
  induction t with
  | tip x => cases h : keep x <;> simp [prune, labels, h]
  | fork a b ha hb =>
    simp only [prune, labels, List.filter_append]
    cases hpa : prune keep a with
    | none =>
      simp only [hpa, Option.map_none] at ha
      have hfa : (labels a).filter keep = [] := by
        split at ha
        · assumption
        · contradiction
      simpa [hfa] using hb
    | some u =>
      simp only [hpa, Option.map_some] at ha
      have hfa : (labels a).filter keep = labels u := by
        split at ha
        · contradiction
        · exact (Option.some.inj ha).symm
      cases hpb : prune keep b with
      | none =>
        simp only [hpb, Option.map_none] at hb
        have hfb : (labels b).filter keep = [] := by
          split at hb
          · assumption
          · contradiction
        simp [hfb, hfa]
      | some v =>
        simp only [hpb, Option.map_some] at hb
        have hfb : (labels b).filter keep = labels v := by
          split at hb
          · contradiction
          · exact (Option.some.inj hb).symm
        simp [hfa, hfb, labels]

/-- A successfully pruned restriction has the original selected labels. -/
theorem labels_of_prune {α} (keep : α → Bool) (t u : Tree α)
    (h : prune keep t = some u) : labels u = (labels t).filter keep := by
  have hp := labels_prune keep t
  rw [h] at hp
  split at hp
  · simp at hp
  · exact Option.some.inj hp

/-- A nonempty selection always has a binary pruned restriction. -/
theorem prune_exists {α} (keep : α → Bool) (t : Tree α)
    (h : (labels t).filter keep ≠ []) : ∃ u, prune keep t = some u := by
  cases hp : prune keep t with
  | some u => exact ⟨u, rfl⟩
  | none =>
    have hs := labels_prune keep t
    rw [hp] at hs
    simp only [Option.map_none] at hs
    split at hs
    · exact False.elim (h (by assumption))
    · contradiction

@[simp] theorem clade_tip (x : Nat) : clade (.tip x) = {x} := by simp [clade, labels]

@[simp] theorem clade_fork (a b : Tree Nat) :
    clade (.fork a b) = clade a ∪ clade b := by simp [clade, labels]

@[simp] theorem mem_clade (x : Nat) (t : Tree Nat) : x ∈ clade t ↔ x ∈ labels t := by
  simp [clade]

@[simp] theorem clade_mem_edgeNames (t : Tree Nat) : clade t ∈ edgeNames t := by
  cases t <;> simp [edgeNames]

theorem clade_of_prune (A : Finset Nat) (t u : Tree Nat)
    (h : prune (fun x => decide (x∈A)) t = some u) : clade u = A ∩ clade t := by
  ext x
  simp only [mem_clade, Finset.mem_inter]
  rw [labels_of_prune _ _ _ h]
  simp [and_comm]

theorem clade_of_prune_none (A : Finset Nat) (t : Tree Nat)
    (h : prune (fun x => decide (x∈A)) t = none) : A ∩ clade t = ∅ := by
  have hp := labels_prune (fun x => decide (x∈A)) t
  rw [h] at hp
  simp only [Option.map_none] at hp
  have hf : (labels t).filter (fun x => decide (x∈A)) = [] := by
    split at hp
    · assumption
    · contradiction
  ext x
  simp only [Finset.mem_inter, mem_clade, Finset.notMem_empty, iff_false, not_and]
  intro hx hl
  have : x ∈ (labels t).filter (fun y => decide (y∈A)) := by simp [hx, hl]
  simp [hf] at this

/-- The true attachment clade is an edge of the actual pruned backbone. -/
theorem truePlace_mem_edges (A : Finset Nat) (x : Nat) (t u : Tree Nat)
    (h : prune (fun y => decide (y∈A)) t = some u) :
    truePlace A x t ∈ edgeNames u := by
  induction t generalizing u with
  | tip y =>
    simp only [prune] at h
    split at h
    · rename_i hy
      have hmem : y∈A := of_decide_eq_true hy
      have heq : (.tip y : Tree Nat) = u := Option.some.inj h
      subst u
      simp [truePlace, edgeNames, hmem]
    · contradiction
  | fork a b ha hb =>
    cases hpa : prune (fun y => decide (y∈A)) a with
    | none =>
      have hca := clade_of_prune_none A a hpa
      cases hpb : prune (fun y => decide (y∈A)) b with
      | none => simp [prune, hpa, hpb] at h
      | some v =>
        simp only [prune, hpa, hpb] at h
        have heq : v = u := Option.some.inj h
        subst u
        have hcv := clade_of_prune A b v hpb
        simp only [truePlace]
        split
        · rename_i hbad
          simp [hca] at hbad
        · split
          · exact hb v hpb
          · rw [clade_fork, Finset.inter_union_distrib_left, hca,
                Finset.empty_union, ← hcv]
            exact clade_mem_edgeNames v
    | some v =>
      have hcv := clade_of_prune A a v hpa
      cases hpb : prune (fun y => decide (y∈A)) b with
      | none =>
        have hcb := clade_of_prune_none A b hpb
        simp only [prune, hpa, hpb] at h
        have heq : v = u := Option.some.inj h
        subst u
        simp only [truePlace]
        split
        · exact ha v hpa
        · split
          · rename_i hbad
            simp [hcb] at hbad
          · rw [clade_fork, Finset.inter_union_distrib_left, hcb,
                Finset.union_empty, ← hcv]
            exact clade_mem_edgeNames v
      | some w =>
        have hcw := clade_of_prune A b w hpb
        simp only [prune, hpa, hpb] at h
        have heq : Tree.fork v w = u := Option.some.inj h
        subst u
        simp only [truePlace]
        split
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ha v hpa))
        · split
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hb w hpb))
          · rw [clade_fork, Finset.inter_union_distrib_left, ← hcv, ← hcw,
                ← clade_fork]
            exact clade_mem_edgeNames _

/-- Every binary tree has a nonempty leaf clade. -/
theorem clade_nonempty (t : Tree Nat) : (clade t).Nonempty := by
  induction t with
  | tip x => simp
  | fork a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    exact ⟨x, by simpa using Finset.mem_union_left (clade b) hx⟩

/-- Edge names are nonempty clades within the full leaf clade. -/
theorem edgeName_subset (t : Tree Nat) (e : Finset Nat) (h : e∈edgeNames t) :
    e ⊆ clade t := by
  induction t with
  | tip x =>
    have he : e = {x} := by simpa [edgeNames] using h
    subst e
    simp
  | fork a b ha hb =>
    rcases List.mem_cons.mp h with he | he
    · subst e
      exact Finset.Subset.rfl
    · rcases List.mem_append.mp he with he | he
      · simpa using (ha he).trans (Finset.subset_union_left : clade a ⊆ clade a ∪ clade b)
      · simpa using (hb he).trans (Finset.subset_union_right : clade b ⊆ clade a ∪ clade b)

theorem edgeName_nonempty (t : Tree Nat) (e : Finset Nat) (h : e∈edgeNames t) :
    e.Nonempty := by
  induction t with
  | tip x =>
    have he : e = {x} := by simpa [edgeNames] using h
    subst e
    simp
  | fork a b ha hb =>
    rcases List.mem_cons.mp h with he | he
    · subst e
      exact clade_nonempty _
    · rcases List.mem_append.mp he with he | he
      · exact ha he
      · exact hb he

/-- Counting the stem gives exactly two locations per backbone leaf, minus one. -/
theorem edgeNames_length (t : Tree Nat) : (edgeNames t).length = 2*(labels t).length-1 := by
  induction t with
  | tip x => simp [edgeNames, labels]
  | fork a b ha hb =>
    have hpa := List.length_pos_iff.mpr (labels_ne_nil a)
    have hpb := List.length_pos_iff.mpr (labels_ne_nil b)
    simp only [edgeNames, List.length_cons, List.length_append, labels, ha, hb]
    omega

/-- The concrete comparator model has exactly the canonical labels. -/
theorem clade_onLabels (m : Nat) (t : Tree Nat) (h : onLabels m t) :
    clade t = Finset.range m := by
  ext x
  simpa [onLabels] using h.mem_iff (a := x)

theorem nodup_onLabels (m : Nat) (t : Tree Nat) (h : onLabels m t) :
    (labels t).Nodup := by
  exact h.nodup_iff.mpr List.nodup_range

/-- A nonempty anchor subset induces a genuine restriction with those labels. -/
theorem backbone_restriction (m : Nat) (t : Tree Nat) (valid : onLabels m t)
    (A : Finset Nat) (sub : A ⊆ Finset.range m) (nonempty : A.Nonempty) :
    ∃ B, prune (fun x => decide (x∈A)) t = some B ∧
      clade B = A ∧ (labels B).Nodup := by
  obtain ⟨x, hx⟩ := nonempty
  have hxt : x∈labels t := by
    have : x∈clade t := by rw [clade_onLabels m t valid]; exact sub hx
    simpa using this
  have hn : (labels t).filter (fun x => decide (x∈A)) ≠ [] := by
    intro hn
    have hm : x∈(labels t).filter (fun x => decide (x∈A)) := by simp [hx, hxt]
    simp [hn] at hm
  obtain ⟨B, hB⟩ := prune_exists _ t hn
  refine ⟨B, hB, ?_, ?_⟩
  · rw [clade_of_prune A t B hB, clade_onLabels m t valid]
    exact Finset.inter_eq_left.mpr sub
  · rw [labels_of_prune _ _ _ hB]
    exact (nodup_onLabels m t valid).filter _

/-- Every attachment name contains only anchors of the containing subtree. -/
theorem truePlace_subset (A : Finset Nat) (x : Nat) (t : Tree Nat) :
    truePlace A x t ⊆ A ∩ clade t := by
  induction t with
  | tip y => exact Finset.Subset.rfl
  | fork a b ha hb =>
    simp only [truePlace]
    split
    · intro y hy
      have hh := Finset.mem_inter.mp (ha hy)
      exact Finset.mem_inter.mpr ⟨hh.1, by simp only [clade_fork]; exact Finset.mem_union_left _ hh.2⟩
    · split
      · intro y hy
        have hh := Finset.mem_inter.mp (hb hy)
        exact Finset.mem_inter.mpr ⟨hh.1, by simp only [clade_fork]; exact Finset.mem_union_right _ hh.2⟩
      · exact Finset.Subset.rfl

theorem truePlace_nonempty (A : Finset Nat) (x : Nat) (t : Tree Nat)
    (h : (A ∩ clade t).Nonempty) : (truePlace A x t).Nonempty := by
  induction t with
  | tip y => exact h
  | fork a b ha hb =>
    simp only [truePlace]
    split
    · rename_i hleft
      exact ha hleft.2
    · split
      · rename_i hright
        exact hb hright.2
      · exact h

/-- Distinct leaves make the two child clades disjoint. -/
theorem clades_disjoint (a b : Tree Nat) (unique : (labels (.fork a b)).Nodup) :
    Disjoint (clade a) (clade b) := by
  have hl := (List.nodup_append'.mp unique).2.2
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (List.disjoint_iff_ne.mp hl x (by simpa using hx) x (by simpa using hy)) rfl

/-- A genuine labeled backbone names every edge only once. -/
theorem edgeNames_nodup (t : Tree Nat) (unique : (labels t).Nodup) :
    (edgeNames t).Nodup := by
  induction t with
  | tip x => simp [edgeNames]
  | fork a b ha hb =>
    have hdis := clades_disjoint a b unique
    have hda : (labels a).Nodup := unique.of_append_left
    have hdb : (labels b).Nodup := unique.of_append_right
    have hroota : clade (.fork a b) ∉ edgeNames a := by
      intro hroot
      obtain ⟨y, hy⟩ := clade_nonempty b
      have hya : y∈clade a := edgeName_subset a _ hroot (by simp [hy])
      exact Finset.disjoint_left.mp hdis hya hy
    have hrootb : clade (.fork a b) ∉ edgeNames b := by
      intro hroot
      obtain ⟨y, hy⟩ := clade_nonempty a
      have hyb : y∈clade b := edgeName_subset b _ hroot (by simp [hy])
      exact Finset.disjoint_left.mp hdis hy hyb
    apply List.nodup_cons.mpr
    refine ⟨?_, List.nodup_append'.mpr ⟨ha hda, hb hdb, ?_⟩⟩
    · simpa only [List.mem_append, not_or] using ⟨hroota, hrootb⟩
    · apply List.disjoint_iff_ne.mpr
      intro e he q hq heq
      subst q
      obtain ⟨x, hx⟩ := edgeName_nonempty a e he
      exact Finset.disjoint_left.mp hdis
        (edgeName_subset a e he hx) (edgeName_subset b e hq hx)

/-- A canonical binary tree on any nonempty explicit list of labels. -/
def combLeaf {α} (x : α) : List α → Tree α
  | [] => .tip x
  | y::ys => .fork (.tip x) (combLeaf y ys)

@[simp] theorem labels_combLeaf {α} (x : α) (xs : List α) :
    labels (combLeaf x xs) = x::xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [combLeaf, labels, ih]

theorem substitute_assoc {α β γ} (g : α → Tree β) (h : β → Tree γ) (t : Tree α) :
    substitute h (substitute g t) = substitute (fun x => substitute h (g x)) t := by
  induction t with
  | tip x => rfl
  | fork a b ha hb => simp [substitute, ha, hb]

@[simp] theorem substitute_tip {α} (t : Tree α) : substitute Tree.tip t=t := by
  induction t with
  | tip x => rfl
  | fork a b ha hb => simp [substitute, ha, hb]

/-- The installation uses only the local trees at actual backbone edges. -/
theorem install_congr (B : Tree Nat) (U V : Finset Nat → Tree (Option Nat))
    (h : ∀ e∈edgeNames B, U e=V e) : install U B=install V B := by
  induction B with
  | tip x => simp [install, h {x} (by simp [edgeNames])]
  | fork a b ha hb =>
    have hca := ha (fun e he => h e (List.mem_cons_of_mem _ (List.mem_append_left _ he)))
    have hcb := hb (fun e he => h e (List.mem_cons_of_mem _ (List.mem_append_right _ he)))
    have hroot := h (clade (.fork a b)) (clade_mem_edgeNames (.fork a b))
    simp only [install, hca, hcb, hroot]

theorem install_update_outside (B : Tree Nat) (U : Finset Nat → Tree (Option Nat))
    (e : Finset Nat) (W : Tree (Option Nat)) (h : e∉edgeNames B) :
    install (Function.update U e W) B=install U B := by
  apply install_congr
  intro q hq
  have hqe : q≠e := by intro he; subst q; exact h hq
  simp [Function.update, hqe]

end QuartetApprox
