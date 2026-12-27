module

public import RootDependence.TraceSearch

public section

namespace RootDependence

private def unitCost (a b : Symbol) : ℕ := if a = b then 0 else 1

private theorem singleton_merge_cost (a b : Symbol) :
    (columnMerge {a} {b}).1 = unitCost a b := by
  by_cases h : a = b
  · subst b
    simp [columnMerge, unitCost]
  · simp [columnMerge, unitCost, h]

private theorem choose_symbols {u v : Finset Symbol} (hu : u.Nonempty) (hv : v.Nonempty) :
    ∃ a ∈ u, ∃ b ∈ v, unitCost a b = (columnMerge u v).1 := by
  by_cases h : (u ∩ v).Nonempty
  · obtain ⟨a, ha⟩ := h
    obtain ⟨hau, hav⟩ := Finset.mem_inter.mp ha
    have hnon : (u ∩ v).Nonempty := ⟨a, ha⟩
    exact ⟨a, hau, a, hav, by simp [columnMerge, unitCost, hnon]⟩
  · obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    have hab : a ≠ b := fun he => h ⟨a, Finset.mem_inter.mpr ⟨ha, he ▸ hb⟩⟩
    exact ⟨a, ha, b, hb, by simp [columnMerge, unitCost, hab, h]⟩

private theorem chosen_bound {u v : Finset Symbol} {a b : Symbol}
    (ha : a ∈ u) (hb : b ∈ v) : (columnMerge u v).1 ≤ unitCost a b := by
  by_cases h : (u ∩ v).Nonempty
  · simp [columnMerge, h]
  · have hab : a ≠ b := fun he => h ⟨a, Finset.mem_inter.mpr ⟨ha, he ▸ hb⟩⟩
    simp [columnMerge, unitCost, hab, h]

private def addLetter (a : Symbol) (p : List DNA) : List DNA :=
  match a with
  | none => p
  | some c => c :: p

private theorem represents_cons {u : Finset Symbol} {p : Profile} {a : Symbol} {x : List DNA}
    (ha : a ∈ u) (hp : Represents p x) : Represents (u :: p) (addLetter a x) := by
  cases a with
  | none => exact .skip u ha hp
  | some c => exact .take u c ha hp

private theorem concrete_step (a b : Symbol) (x y : List DNA) (cols : PairColumns)
    (h : Trace (singletonProfile x) (singletonProfile y) cols) :
    ∃ p, Trace (singletonProfile (addLetter a x)) (singletonProfile (addLetter b y)) p ∧
      traceCost p = unitCost a b + traceCost cols := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨cols, h, by simp [unitCost]⟩
    | some b =>
      refine ⟨(gapColumn, {some b}) :: cols, .right _ h, ?_⟩
      change (columnMerge gapColumn {some b}).1 + traceCost cols = unitCost none (some b) + traceCost cols
      rw [show gapColumn = {none} by rfl, singleton_merge_cost]
  | some a =>
    cases b with
    | none =>
      refine ⟨({some a}, gapColumn) :: cols, .left _ h, ?_⟩
      change (columnMerge {some a} gapColumn).1 + traceCost cols = unitCost (some a) none + traceCost cols
      rw [show gapColumn = {none} by rfl, singleton_merge_cost]
    | some b =>
      refine ⟨({some a}, {some b}) :: cols, .both _ _ h, ?_⟩
      change (columnMerge {some a} {some b}).1 + traceCost cols = unitCost (some a) (some b) + traceCost cols
      rw [singleton_merge_cost]

private theorem concrete_of_trace {u v : Profile} {cols : PairColumns} (ht : Trace u v cols)
    (hu : validProfile u) (hv : validProfile v) :
    ∃ x y p, Represents u x ∧ Represents v y ∧
      Trace (singletonProfile x) (singletonProfile y) p ∧ traceCost p = traceCost cols := by
  induction ht with
  | done => exact ⟨[], [], [], .done, .done, .done, rfl⟩
  | @left us vs cs u ht ih =>
    obtain ⟨x, y, p, hx, hy, hp, he⟩ := ih (fun c hc => hu c (by simp [hc])) hv
    obtain ⟨a, ha, b, hb, hab⟩ := choose_symbols (hu u (by simp)) (by simp [gapColumn] : gapColumn.Nonempty)
    have hbn : b = none := by simpa [gapColumn] using hb
    subst b
    obtain ⟨q, hq, hqc⟩ := concrete_step a none x y p hp
    exact ⟨addLetter a x, y, q, represents_cons ha hx, hy, hq, by
      rw [hqc, he, hab]
      rfl⟩
  | @right us vs cs v ht ih =>
    obtain ⟨x, y, p, hx, hy, hp, he⟩ := ih hu (fun c hc => hv c (by simp [hc]))
    obtain ⟨a, ha, b, hb, hab⟩ := choose_symbols (by simp [gapColumn] : gapColumn.Nonempty) (hv v (by simp))
    have han : a = none := by simpa [gapColumn] using ha
    subst a
    obtain ⟨q, hq, hqc⟩ := concrete_step none b x y p hp
    exact ⟨x, addLetter b y, q, hx, represents_cons hb hy, hq, by
      rw [hqc, he, hab]
      rfl⟩
  | @both us vs cs u v ht ih =>
    obtain ⟨x, y, p, hx, hy, hp, he⟩ := ih (fun c hc => hu c (by simp [hc])) (fun c hc => hv c (by simp [hc]))
    obtain ⟨a, ha, b, hb, hab⟩ := choose_symbols (hu u (by simp)) (hv v (by simp))
    obtain ⟨q, hq, hqc⟩ := concrete_step a b x y p hp
    exact ⟨addLetter a x, addLetter b y, q, represents_cons ha hx, represents_cons hb hy, hq, by
      rw [hqc, he, hab]
      rfl⟩

private theorem skip_left_cost {u : Finset Symbol} (hu : none ∈ u) :
    (columnMerge u gapColumn).1 = 0 :=
  Nat.eq_zero_of_le_zero (chosen_bound hu (by simp [gapColumn] : none ∈ gapColumn))

private theorem skip_right_cost {v : Finset Symbol} (hv : none ∈ v) :
    (columnMerge gapColumn v).1 = 0 :=
  Nat.eq_zero_of_le_zero (chosen_bound (by simp [gapColumn] : none ∈ gapColumn) hv)

private theorem expanded_trace {u v : Profile} {x y : List DNA} {p : PairColumns}
    (hu : Represents u x) (hv : Represents v y)
    (hp : Trace (singletonProfile x) (singletonProfile y) p) :
    ∃ q, Trace u v q ∧ traceCost q ≤ traceCost p := by
  induction hu generalizing v y p with
  | done =>
    induction hv generalizing p with
    | done =>
      cases hp
      exact ⟨[], .done, le_rfl⟩
    | @skip vs ys v hgap hv ih =>
      obtain ⟨q, hq, hle⟩ := ih hp
      exact ⟨_, .right v hq, by simpa [traceCost, skip_right_cost hgap] using hle⟩
    | @take vs ys v b hb hv ih =>
      change Trace [] ({some b} :: singletonProfile ys) p at hp
      cases hp with
      | right _ htail =>
        obtain ⟨q, hq, hle⟩ := ih htail
        refine ⟨_, .right v hq, ?_⟩
        change (columnMerge gapColumn v).1 + _ ≤ (columnMerge gapColumn {some b}).1 + _
        rw [show gapColumn = {none} by rfl, singleton_merge_cost]
        exact Nat.add_le_add (chosen_bound (by simp) hb) hle
  | @skip us xs u hgap hu iu =>
    obtain ⟨q, hq, hle⟩ := iu hv hp
    exact ⟨_, .left u hq, by simpa [traceCost, skip_left_cost hgap] using hle⟩
  | @take us xs u a ha hu iu =>
    induction hv generalizing p with
    | done =>
      change Trace ({some a} :: singletonProfile xs) [] p at hp
      cases hp with
      | left _ htail =>
        obtain ⟨q, hq, hle⟩ := iu .done htail
        refine ⟨_, .left u hq, ?_⟩
        change (columnMerge u gapColumn).1 + _ ≤ (columnMerge {some a} gapColumn).1 + _
        rw [show gapColumn = {none} by rfl, singleton_merge_cost]
        exact Nat.add_le_add (chosen_bound ha (by simp)) hle
    | @skip vs ys v hgap hv iv =>
      obtain ⟨q, hq, hle⟩ := iv hp
      exact ⟨_, .right v hq, by simpa [traceCost, skip_right_cost hgap] using hle⟩
    | @take vs ys v b hb hv iv =>
      change Trace ({some a} :: singletonProfile xs) ({some b} :: singletonProfile ys) p at hp
      cases hp with
      | left _ htail =>
        obtain ⟨q, hq, hle⟩ := iu (.take v b hb hv) htail
        refine ⟨_, .left u hq, ?_⟩
        change (columnMerge u gapColumn).1 + _ ≤ (columnMerge {some a} gapColumn).1 + _
        rw [show gapColumn = {none} by rfl, singleton_merge_cost]
        exact Nat.add_le_add (chosen_bound ha (by simp)) hle
      | right _ htail =>
        obtain ⟨q, hq, hle⟩ := iv htail
        refine ⟨_, .right v hq, ?_⟩
        change (columnMerge gapColumn v).1 + _ ≤ (columnMerge gapColumn {some b}).1 + _
        rw [show gapColumn = {none} by rfl, singleton_merge_cost]
        exact Nat.add_le_add (chosen_bound (by simp) hb) hle
      | both _ _ htail =>
        obtain ⟨q, hq, hle⟩ := iu hv htail
        refine ⟨_, .both u v hq, ?_⟩
        change (columnMerge u v).1 + _ ≤ (columnMerge {some a} {some b}).1 + _
        rw [singleton_merge_cost]
        exact Nat.add_le_add (chosen_bound ha hb) hle

theorem profile_distance (u v : Profile) (hu : validProfile u) (hv : validProfile v) :
    profileCost u v = sInf {k | ∃ x y, Represents u x ∧ Represents v y ∧ k = wordEdit x y} := by
  obtain ⟨cols, hc, ho⟩ := optimalTrace_exists u v
  obtain ⟨x, y, p, hx, hy, htrace, hsum⟩ := concrete_of_trace hc hu hv
  let S : Set ℕ := {k | ∃ x y, Represents u x ∧ Represents v y ∧ k = wordEdit x y}
  have hs : wordEdit x y ∈ S := ⟨x, y, hx, hy, rfl⟩
  change profileCost u v = sInf S
  apply le_antisymm
  · apply le_csInf ⟨_, hs⟩
    rintro k ⟨a, b, ha, hb, rfl⟩
    obtain ⟨q, hq, hqopt⟩ := optimalTrace_exists (singletonProfile a) (singletonProfile b)
    obtain ⟨w, hw, hle⟩ := expanded_trace ha hb hq
    calc
      profileCost u v ≤ traceCost w := profileCost_le_trace hw
      _ ≤ traceCost q := hle
      _ = wordEdit a b := hqopt
  · calc
      sInf S ≤ wordEdit x y := Nat.sInf_le hs
      _ ≤ traceCost p := profileCost_le_trace htrace
      _ = traceCost cols := hsum
      _ = profileCost u v := ho

end RootDependence
