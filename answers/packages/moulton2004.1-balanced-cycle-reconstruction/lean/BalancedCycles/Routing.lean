import BalancedCycles.Words

namespace BalancedCycles

variable {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]

@[simp] theorem wordCharge_nil (g : α → G) : wordCharge g [] = 0 := rfl
@[simp] theorem wordCharge_append (g : α → G) (l r : List α) :
    wordCharge g (l ++ r) = wordCharge g l + wordCharge g r := by
  simp [wordCharge]

@[simp] theorem close_flat (g : α → G) (C : Cover α) (O : List α) :
    (close g C O).1.flatten ++ (close g C O).2 = C.flatten ++ O := by
  by_cases h : wordCharge g O = 0 <;> simp [close, h]

@[simp] theorem close_charge (g : α → G) (C : Cover α) (O : List α) :
    wordCharge g (close g C O).2 = wordCharge g O := by
  by_cases h : wordCharge g O = 0 <;> simp [close, h]

@[simp] theorem close_empty_iff (g : α → G) (C : Cover α) (O : List α) :
    (close g C O).2 = [] ↔ wordCharge g O = 0 := by
  by_cases h : wordCharge g O = 0
  · simp [close, h]
  · have hO : O ≠ [] := by intro he; subst O; exact h rfl
    simp [close, h, hO]

theorem route_open_charge (g : α → G) (t : Tree α) :
    wordCharge g (route g t).2 = t.charge g := by
  induction t with
  | tip a w => simp [route, Tree.charge, Tree.leaves]
  | fork l r w ihl ihr =>
      simp [route, wordCharge_append, ihl, ihr, Tree.charge, Tree.leaves]

theorem route_open_empty_iff (g : α → G) (t : Tree α) :
    (route g t).2 = [] ↔ t.charge g = 0 := by
  cases t with
  | tip a w => simp [route, Tree.charge, Tree.leaves]
  | fork l r w =>
      simp [route, wordCharge_append, route_open_charge, Tree.charge, Tree.leaves]

theorem close_balanced (g : α → G) (C : Cover α) (O : List α)
    (h : Balanced g C) : Balanced g (close g C O).1 := by
  by_cases hz : wordCharge g O = 0
  · intro l hl
    simp only [close, hz, if_true, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact h l hl
    · exact hz
  · simpa [close, hz] using h

theorem route_balanced (g : α → G) (t : Tree α) : Balanced g (route g t).1 := by
  induction t with
  | tip a w => exact close_balanced g [] [a] (by simp [Balanced])
  | fork l r w ihl ihr =>
      apply close_balanced
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact ihl u hu
      · exact ihr u hu

theorem route_partition (g : α → G) (t : Tree α) :
    ((route g t).1.flatten ++ (route g t).2).Perm t.leaves := by
  induction t with
  | tip a w => simp [route, Tree.leaves]
  | fork l r w ihl ihr =>
      simp only [route, close_flat, List.flatten_append, Tree.leaves]
      refine List.Perm.trans ?_ (ihl.append ihr)
      simpa only [List.append_assoc] using
            (((List.perm_append_comm (l₁ := (route g r).1.flatten) (l₂ := (route g l).2)).append_right
              (route g r).2).append_left (route g l).1.flatten)

theorem route_open_mem (g : α → G) (t : Tree α) {a : α}
    (ha : a ∈ (route g t).2) : a ∈ t.leaves :=
  (route_partition g t).mem_iff.mp (List.mem_append_right _ ha)

theorem route_closed_mem (g : α → G) (t : Tree α) {l : List α} {a : α}
    (hl : l ∈ (route g t).1) (ha : a ∈ l) : a ∈ t.leaves := by
  apply (route_partition g t).mem_iff.mp
  apply List.mem_append_left
  exact List.mem_flatten.mpr ⟨l, hl, ha⟩

def closedCross (b : α → Bool) (C : Cover α) : ℕ :=
  (C.map fun l => cyclicCross (l.map b)).sum

def routeCross (g : α → G) (b : α → Bool) (t : Tree α) : ℕ :=
  closedCross b (route g t).1 + openCross ((route g t).2.map b)

@[simp] theorem closedCross_nil (b : α → Bool) : closedCross b [] = 0 := rfl
@[simp] theorem closedCross_append (b : α → Bool) (C D : Cover α) :
    closedCross b (C ++ D) = closedCross b C + closedCross b D := by
  simp [closedCross]

private theorem mapped_const (b : α → Bool) (l : List α) (v : Bool)
    (h : ∀ a ∈ l, b a = v) : ∀ x ∈ l.map b, x = v := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
  exact h a ha

theorem route_closed_const (g : α → G) (b : α → Bool) (t : Tree α) (v : Bool)
    (h : ∀ a ∈ t.leaves, b a = v) : closedCross b (route g t).1 = 0 := by
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.mp hx with ⟨l, hl, rfl⟩
  apply cyclicCross_const _ v
  exact mapped_const b l v fun a ha => h a (route_closed_mem g t hl ha)

theorem routeCross_all (g : α → G) (b : α → Bool) (t : Tree α)
    (h : ∀ a ∈ t.leaves, b a = true) :
    routeCross g b t = if t.charge g = 0 then 0 else 2 := by
  rw [routeCross, route_closed_const g b t true h, zero_add,
    openCross_true _ (mapped_const b _ true fun a ha => h a (route_open_mem g t ha))]
  simp only [List.map_eq_nil_iff, route_open_empty_iff]

private theorem closedCross_single (b : α → Bool) (x : List α) :
    closedCross b [x] = cyclicCross (x.map b) := by simp [closedCross]

theorem routeCross_fork_left (g : α → G) (b : α → Bool) (l r : Tree α) (w : ℝ)
    (hf : ∀ a ∈ r.leaves, b a = false) :
    routeCross g b (.fork l r w) = routeCross g b l := by
  have hr : closedCross b (route g r).1 = 0 := route_closed_const g b r false hf
  have ho : ∀ x ∈ (route g r).2.map b, x = false :=
    mapped_const b _ false fun a ha => hf a (route_open_mem g r ha)
  by_cases hz : wordCharge g ((route g l).2 ++ (route g r).2) = 0
  · by_cases he : (route g r).2 = []
    · have hl : (route g l).2 = [] := by
        apply (route_open_empty_iff g l).mpr
        simpa [he, route_open_charge] using hz
      simp only [routeCross, route, close, if_pos hz, closedCross_append, closedCross_single,
        hr, he, hl, List.nil_append, wordCharge_nil, if_true, List.map_nil, cyclicCross_nil, openCross_nil, add_zero, zero_add]
    · have hh : cyclicCross (((route g l).2 ++ (route g r).2).map b) =
          openCross ((route g l).2.map b) := by
        rw [List.map_append]
        exact cyclicCross_append_false _ _ (by simpa using he) ho
      simp only [routeCross, route, close, if_pos hz, closedCross_append, closedCross_single,
        hr, hh, List.map_nil, openCross_nil, add_zero, zero_add]
  · have hh := openCross_append_false ((route g l).2.map b) ((route g r).2.map b) ho
    simpa only [routeCross, route, close, if_neg hz, closedCross_append, hr, List.map_append, add_zero, zero_add] using
      congrArg (fun z => closedCross b (route g l).1 + z) hh

theorem routeCross_fork_right (g : α → G) (b : α → Bool) (l r : Tree α) (w : ℝ)
    (hf : ∀ a ∈ l.leaves, b a = false) :
    routeCross g b (.fork l r w) = routeCross g b r := by
  have hl : closedCross b (route g l).1 = 0 := route_closed_const g b l false hf
  have ho : ∀ x ∈ (route g l).2.map b, x = false :=
    mapped_const b _ false fun a ha => hf a (route_open_mem g l ha)
  by_cases hz : wordCharge g ((route g l).2 ++ (route g r).2) = 0
  · by_cases he : (route g l).2 = []
    · have hr : (route g r).2 = [] := by
        apply (route_open_empty_iff g r).mpr
        simpa [he, route_open_charge] using hz
      simp only [routeCross, route, close, if_pos hz, closedCross_append, closedCross_single,
        hl, he, hr, List.nil_append, wordCharge_nil, if_true, List.map_nil, cyclicCross_nil, openCross_nil, add_zero, zero_add]
    · have hh : cyclicCross (((route g l).2 ++ (route g r).2).map b) =
          openCross ((route g r).2.map b) := by
        rw [List.map_append]
        exact cyclicCross_false_append _ _ (by simpa using he) ho
      simp only [routeCross, route, close, if_pos hz, closedCross_append, closedCross_single,
        hl, hh, List.map_nil, openCross_nil, add_zero, zero_add]
  · have hh := openCross_false_append ((route g l).2.map b) ((route g r).2.map b) ho
    simpa only [routeCross, route, close, if_neg hz, closedCross_append, hl, List.map_append, add_zero, zero_add] using
      congrArg (fun z => closedCross b (route g r).1 + z) hh

theorem edge_leaves_subset (t : Tree α) {e : List α × ℝ} (he : e ∈ t.edges) :
    ∀ a ∈ e.1, a ∈ t.leaves := by
  induction t with
  | tip a w =>
      have he' : e = ([a], w) := by simpa [Tree.edges] using he
      subst e
      intro x hx
      exact hx
  | fork l r w ihl ihr =>
      simp only [Tree.edges, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · simp [Tree.leaves]
      · intro a ha; exact List.mem_append_left _ (ihl he a ha)
      · intro a ha; exact List.mem_append_right _ (ihr he a ha)

theorem edge_leaves_nodup (t : Tree α) (ht : t.Good) {e : List α × ℝ}
    (he : e ∈ t.edges) : e.1.Nodup := by
  induction t with
  | tip a w =>
      have he' : e = ([a], w) := by simpa [Tree.edges] using he
      subst e
      simp
  | fork l r w ihl ihr =>
      have hn := List.nodup_append.mp ht
      simp only [Tree.edges, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · exact ht
      · exact ihl hn.1 he
      · exact ihr hn.2.1 he

theorem routeCross_edge (g : α → G) (t : Tree α) (ht : t.Good)
    {e : List α × ℝ} (he : e ∈ t.edges) :
    routeCross g (fun a => decide (a ∈ e.1)) t =
      if wordCharge g e.1 = 0 then 0 else 2 := by
  induction t with
  | tip a w =>
      have he' : e = ([a], w) := by simpa [Tree.edges] using he
      subst e
      exact routeCross_all g _ (.tip a w) (by simp [Tree.leaves])
  | fork l r w ihl ihr =>
      have hn := List.nodup_append.mp ht
      simp only [Tree.edges, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · exact routeCross_all g _ (.fork l r w) (by simp [Tree.leaves])
      · rw [routeCross_fork_left g _ l r w]
        · exact ihl hn.1 he
        · intro a ha
          apply decide_eq_false
          intro hA
          exact hn.2.2 a (edge_leaves_subset l he a hA) a ha rfl
      · rw [routeCross_fork_right g _ l r w]
        · exact ihr hn.2.1 he
        · intro a ha
          apply decide_eq_false
          intro hA
          exact hn.2.2 a ha a (edge_leaves_subset r he a hA) rfl

theorem closedCross_eq_crossCount (A : List α) (C : Cover α) :
    closedCross (fun a => decide (a ∈ A)) C = crossCount A C := by
  induction C with
  | nil => rfl
  | cons l C ih =>
      simp only [closedCross, List.map_cons, List.sum_cons, crossCount, coverArcs,
        List.flatMap_cons, List.countP_append]
      rw [cyclicCross_eq_countP]
      simpa only [closedCross, crossCount, coverArcs, separates] using
        congrArg (fun z => (tourArcs l).countP (fun a => separates A a.1 a.2) + z) ih

/-- The recursive routing really constructs a balanced cover, including its cut counts. -/
theorem route_realizes (g : α → G) (t : Tree α) (ht : t.Good)
    (hg : t.charge g = 0) :
    Balanced g (route g t).1 ∧ Covers t.leaves (route g t).1 ∧
      ∀ e ∈ t.edges, crossCount e.1 (route g t).1 =
        if wordCharge g e.1 = 0 then 0 else 2 := by
  have ho := (route_open_empty_iff g t).mpr hg
  refine ⟨route_balanced g t, ?_, ?_⟩
  · simpa [Covers, ho] using route_partition g t
  · intro e he
    have h := routeCross_edge g t ht he
    simpa [routeCross, ho, closedCross_eq_crossCount] using h

end BalancedCycles
