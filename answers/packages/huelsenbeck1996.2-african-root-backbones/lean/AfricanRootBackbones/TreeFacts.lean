module

public import AfricanRootBackbones.Defs

@[expose] public section

namespace AfricanRootBackbones

abbrev Tree.labels {α : Type} [DecidableEq α] (t : Tree α) : Finset α := t.leaves.toFinset

@[simp] theorem labels_leaf {α : Type} [DecidableEq α] (a : α) :
    (Tree.leaf a).labels = {a} := by simp [Tree.labels,Tree.leaves]

@[simp] theorem labels_fork {α : Type} [DecidableEq α] (l r : Tree α) :
    (Tree.fork l r).labels = l.labels ∪ r.labels := by simp [Tree.labels,Tree.leaves]

theorem labels_nonempty {α : Type} [DecidableEq α] (t : Tree α) : t.labels.Nonempty := by
  induction t with
  | leaf a => simp
  | fork l r ih _ => rw [labels_fork]; exact ih.mono Finset.subset_union_left

theorem labels_of_singleton {α : Type} [DecidableEq α] (t : Tree α) (a : α)
    (hn : t.leaves.Nodup) (h : t.labels = {a}) : t = .leaf a := by
  cases t with
  | leaf b => simpa using h
  | fork l r =>
    have hd := (List.nodup_append.mp hn).2.2
    obtain ⟨x,hx⟩ := labels_nonempty l
    obtain ⟨y,hy⟩ := labels_nonempty r
    have hx' : x = a := by
      have hh : x ∈ (Tree.fork l r).labels := by simp [hx]
      simpa [h] using hh
    have hy' : y = a := by
      have hh : y ∈ (Tree.fork l r).labels := by simp [hy]
      simpa [h] using hh
    subst x
    subst y
    exact False.elim (hd a (by simpa using hx) a (by simpa using hy) rfl)

theorem nodup_fork {α : Type} (l r : Tree α) :
    (Tree.fork l r).leaves.Nodup ↔ l.leaves.Nodup ∧ r.leaves.Nodup ∧ l.leaves.Disjoint r.leaves := by
  rw [Tree.leaves,List.nodup_append]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨h1,h2,fun a hla hra => h3 a hla a hra rfl⟩
  · rintro ⟨h1,h2,h3⟩
    refine ⟨h1,h2,fun a hla b hrb he => ?_⟩
    subst b
    exact h3 hla hrb

@[simp] theorem hits_fork {α : Type} [DecidableEq α] (B : Finset α) (l r : Tree α) :
    (Tree.fork l r).hits B = (l.hits B || r.hits B) := by
  simp [Tree.hits,Tree.leaves,List.any_append]

theorem hits_iff {α : Type} [DecidableEq α] (B : Finset α) (t : Tree α) :
    t.hits B = true ↔ ∃ a ∈ t.labels, a ∈ B := by
  simp [Tree.hits,List.any_eq_true]

theorem hits_false_iff {α : Type} [DecidableEq α] (B : Finset α) (t : Tree α) :
    t.hits B = false ↔ Disjoint t.labels B := by
  rw [← Bool.not_eq_true, hits_iff, Finset.disjoint_left]
  push Not
  rfl

theorem hits_of_subset {α : Type} [DecidableEq α] {B : Finset α} {t : Tree α}
    (hne : B.Nonempty) (hsub : B ⊆ t.labels) : t.hits B = true := by
  obtain ⟨a,ha⟩ := hne
  exact (hits_iff B t).mpr ⟨a,hsub ha,ha⟩

theorem depth_eq_zero_of_miss {α : Type} [DecidableEq α] (B : Finset α) (t : Tree α)
    (h : t.hits B = false) : targetDepth B t = 0 := by
  cases t with
  | leaf a => rfl
  | fork l r =>
    simp only [hits_fork,Bool.or_eq_false_iff] at h
    simp [targetDepth,h.1,h.2]

theorem restrictedLeaves {α : Type} [DecidableEq α] (K : Finset α) (t : Tree α) :
    ((restrictTree K t).map Tree.leaves).getD [] = t.leaves.filter (fun a => decide (a ∈ K)) := by
  induction t with
  | leaf a => by_cases h : a ∈ K <;> simp [restrictTree,Tree.leaves,h]
  | fork l r ihl ihr =>
    rw [Tree.leaves,List.filter_append,← ihl,← ihr]
    cases hl : restrictTree K l <;> cases hr : restrictTree K r <;>
      simp [restrictTree,hl,hr,Tree.leaves]

theorem restrict_none_disjoint {α : Type} [DecidableEq α] (K : Finset α) (t : Tree α) :
    restrictTree K t = none ↔ Disjoint t.labels K := by
  have hh := restrictedLeaves K t
  constructor
  · intro h
    rw [h] at hh
    apply Finset.disjoint_left.mpr
    intro a ha hk
    have he : a ∈ t.leaves.filter (fun a => decide (a ∈ K)) :=
      List.mem_filter.mpr ⟨by simpa using ha, by simpa using hk⟩
    rw [← hh] at he
    exact List.not_mem_nil he
  · intro hd
    cases hr : restrictTree K t with
    | none => rfl
    | some u =>
      rw [hr] at hh
      obtain ⟨a,ha⟩ := labels_nonempty u
      have he : a ∈ t.leaves.filter (fun a => decide (a ∈ K)) := by
        rw [← hh]
        simpa using ha
      simp only [List.mem_filter,decide_eq_true_eq] at he
      exact False.elim ((Finset.disjoint_left.mp hd) (by simpa using he.1) he.2)

theorem restrict_valid {α : Type} [DecidableEq α] {K : Finset α} {t u : Tree α}
    (hn : t.leaves.Nodup) (hu : restrictTree K t = some u) :
    u.validOn (t.labels ∩ K) := by
  have he := restrictedLeaves K t
  rw [hu] at he
  change u.leaves = t.leaves.filter (fun a => decide (a ∈ K)) at he
  refine ⟨he ▸ hn.filter _,?_⟩
  rw [he]
  ext a
  simp

theorem restrict_congr {α : Type} [DecidableEq α] (t : Tree α) {K L : Finset α}
    (h : ∀ a ∈ t.labels, a ∈ K ↔ a ∈ L) : restrictTree K t = restrictTree L t := by
  induction t with
  | leaf a =>
    have he := h a (by simp)
    simp [restrictTree,he]
  | fork l r ihl ihr =>
    have hl := ihl (fun a ha => h a (by simp [ha]))
    have hr := ihr (fun a ha => h a (by simp [ha]))
    simp [restrictTree,hl,hr]

theorem restrict_kept_hittable {α : Type} [DecidableEq α] {B K : Finset α}
    {t u : Tree α} (hk : B ⊆ K) (hu : restrictTree K t = some u) :
    u.hits B = t.hits B := by
  have he := restrictedLeaves K t
  rw [hu] at he
  change u.leaves = t.leaves.filter (fun a => decide (a ∈ K)) at he
  apply Bool.eq_iff_iff.mpr
  simp only [hits_iff,List.mem_toFinset,he,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨a,ha,hb⟩ => ⟨a,ha.1,hb⟩,fun ⟨a,ha,hb⟩ => ⟨a,⟨ha,hk hb⟩,hb⟩⟩

theorem restrict_preserves_depth_lower {α : Type} [DecidableEq α] (t : Tree α)
    {K B : Finset α} (hk : B ⊆ K) (u : Tree α) (hu : restrictTree K t = some u) :
    targetDepth B u ≤ targetDepth B t := by
  induction t generalizing u with
  | leaf a =>
    by_cases ha : a ∈ K
    · have he : u = .leaf a := by simpa [restrictTree,ha,eq_comm] using hu
      subst u
      rfl
    · simp [restrictTree,ha] at hu
  | fork l r ihl ihr =>
    cases hl : restrictTree K l with
    | none =>
      cases hr : restrictTree K r with
      | none => simp [restrictTree,hl,hr] at hu
      | some rr =>
        have he : u = rr := by simpa [restrictTree,hl,hr,eq_comm] using hu
        subst u
        have hm : l.hits B = false := (hits_false_iff B l).mpr
          ((restrict_none_disjoint K l).mp hl |>.mono_right hk)
        have hh := ihr rr hr
        cases h : r.hits B with
        | false => simpa [targetDepth,hm,h,depth_eq_zero_of_miss B r h] using hh
        | true => simp [targetDepth,hm,h]; omega
    | some ll =>
      cases hr : restrictTree K r with
      | none =>
        have he : u = ll := by simpa [restrictTree,hl,hr,eq_comm] using hu
        subst u
        have hm : r.hits B = false := (hits_false_iff B r).mpr
          ((restrict_none_disjoint K r).mp hr |>.mono_right hk)
        have hh := ihl ll hl
        cases h : l.hits B with
        | false => simpa [targetDepth,hm,h,depth_eq_zero_of_miss B l h] using hh
        | true => simp [targetDepth,hm,h]; omega
      | some rr =>
        have he : u = .fork ll rr := by simpa [restrictTree,hl,hr,eq_comm] using hu
        subst u
        have hll := restrict_kept_hittable hk hl
        have hrr := restrict_kept_hittable hk hr
        have hsl := ihl ll hl
        have hsr := ihr rr hr
        cases hitL : l.hits B <;> cases hitR : r.hits B <;>
          simp [targetDepth,hll,hrr,hitL,hitR] <;> omega

theorem clade_subset_labels {α : Type} [DecidableEq α] {C : Finset α} {t : Tree α}
    (hc : hasClade C t) : C ⊆ t.labels := by
  induction t with
  | leaf a => simpa [hasClade] using hc.subset
  | fork l r ihl ihr =>
    rcases hc with h | h | h
    · exact h.subset
    · rw [labels_fork]; exact (ihl h).trans Finset.subset_union_left
    · rw [labels_fork]; exact (ihr h).trans Finset.subset_union_right

theorem clade_labels {α : Type} [DecidableEq α] (t : Tree α) : hasClade t.labels t := by
  cases t with
  | leaf a => simp [hasClade]
  | fork l r => exact Or.inl rfl

end AfricanRootBackbones
