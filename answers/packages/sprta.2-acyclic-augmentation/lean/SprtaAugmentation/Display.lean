module

public import SprtaAugmentation.DisplayDefs

@[expose] public section

namespace SprtaAugmentation

variable {A E : Type*} (on : E → Bool)

theorem send_off {h : List E} (v w : View A) (off : h.any on = false) :
    send on v h = send on w h := by
  apply List.map_congr_left
  intro e he
  have : on e = false := by
    simp only [List.any_eq_false] at off
    simpa using off e he
  simp [this]

/-- `lem:route` One selected incoming arc diverts the entire continuing subtree. -/
theorem merge_chain (v : View A) (h : List E) (few : (h.filter on).length ≤ 1) :
    merges on v h = (if h.any on then .empty else v, send on v h) := by
  induction h with
  | nil => rfl
  | cons e es ih =>
    cases b : on e
    · simp only [List.filter_cons, b, Bool.false_eq_true, ↓reduceIte] at few
      simp [merges, ih few, send, b]
    · simp [b] at few
      have off : es.any on = false := by simpa using few
      have fe : es.filter on = [] := List.filter_eq_nil_iff.mpr (by simpa using few)
      have few' : (es.filter on).length ≤ 1 := by simp [fe]
      simp [merges, ih few', send, b, off]

theorem split_off (v : View A) (loads : E → View A)
    (zero : ∀ e, on e = false → loads e = .empty)
    (s : List E) (off : s.any on = false) :
    splits loads s v = v := by
  induction s with
  | nil => rfl
  | cons e es ih =>
    simp at off
    change combine (splits loads es v) (loads e) = v
    rw [ih (by simpa using off.2), zero e off.1]
    cases v <;> rfl

theorem sends_zero (h : List E) (v : View A) (e : E) (off : on e = false) :
    ∀ p ∈ send on v h, p.1 = e → p.2 = .empty := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  simp only
  rintro rfl
  simp [off]

theorem fetch_off [DecidableEq E] (t : Tree A E) (e : E) (off : on e = false) :
    fetch (t.parcels on) e = .empty := by
  have mark : ∀ p ∈ t.parcels on, p.1 = e → p.2 = .empty := by
    induction t with
    | tip x h s => exact sends_zero on h _ e off
    | fork x h s l r il ir =>
      intro p hp
      simp only [Tree.parcels, List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · exact sends_zero on _ _ e off _ hp
      · exact il p hp
      · exact ir p hp
  generalize t.parcels on = a at *
  induction a with
  | nil => rfl
  | cons p ps ih =>
    unfold fetch
    split
    · rename_i h
      exact mark _ (by simp) h.symm
    · exact ih fun q hq => mark q (by simp [hq])

theorem combine_empty (a : View A) : combine a .empty = a := by
  cases a <;> rfl

/-- `lem:route` The lower and upper circuits implement disjoint captures. -/
theorem routing_rule (t : Tree A E) (inside : Bool)
    (ht : t.compatible on inside) : WellRouted on inside t := by
  induction t generalizing inside with
  | tip x h s =>
    obtain ⟨few, noCut, noTail⟩ := ht
    simp only [WellRouted, Tree.route, Tree.parcels, merge_chain on _ _ few, Tree.plain,
      Tree.regraft]
    refine ⟨trivial, fun hi => by simp [noCut hi], ?_⟩
    intro loads hz
    cases inside <;> cases a : h.any on
    · rfl
    · exact split_off on .empty loads hz s (noTail (by simp [a]))
    · exact split_off on .empty loads hz s (noTail (by simp))
    · simp [a] at noCut
  | fork x h s l r il ir =>
    obtain ⟨⟨few, noCut, noTail⟩, hl, hr⟩ := ht
    obtain ⟨fl, pl, ul⟩ := il _ hl
    obtain ⟨fr, pr, ur⟩ := ir _ hr
    simp only [WellRouted, Tree.route, Tree.parcels, Tree.plain, Tree.regraft,
      merge_chain on _ _ few, fl, fr]
    by_cases b : (inside || h.any on) = true
    · rw [pl b, ite_eq_left b, pr b]
      refine ⟨rfl, fun hi => by simp [noCut hi], ?_⟩
      intro loads hz
      have cl := ul loads hz
      have cr := ur loads hz
      rw [ite_eq_left b, ite_eq_left b] at cl cr
      have aa : (if inside then (View.empty : View A) else
          if h.any on then .empty else combine l.plain r.plain) = .empty := by
        cases inside <;> cases a : h.any on <;> simp_all only [Bool.false_or, Bool.false_eq_true,
          Bool.true_or, ↓reduceIte]
      rw [aa, ite_eq_left b, cl, cr, split_off on _ loads hz s (noTail b)]
      cases inside <;> cases a : h.any on <;> simp_all only [Bool.false_or, Bool.false_eq_true,
        Bool.true_or, ↓reduceIte, combine_empty]
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at b
      obtain ⟨rfl, a⟩ := b
      simp only [a, Bool.false_or, Bool.false_eq_true, ↓reduceIte, combine_empty] at ul ur ⊢
      rw [send_off on _ (combine l.plain r.plain) a]
      exact ⟨rfl, by simp, fun loads hz => by rw [ul loads hz, ur loads hz]⟩

variable [DecidableEq E]

/-- `thm:display` A compatible batch displays the pruned and regrafted topology. -/
theorem compatible_display (t : Tree A E) (ok : t.compatible on false) :
    t.display on = t.spr on := by
  obtain ⟨h, _, g⟩ := routing_rule on t false ok
  unfold Tree.display Tree.spr
  dsimp only
  rw [h]
  exact g _ (fetch_off on t)

/-- `thm:display` The support choice displays the backbone. -/
theorem backbone_display (t : Tree A E) :
    t.display (fun _ => false) = t.plain := by
  have ok : t.compatible (fun _ => false) false := by
    have none : ∀ s : List E, s.any (fun _ => false) = false := by simp
    induction t with
    | tip => simp [Tree.compatible, localOK]
    | fork x h s l r il ir =>
      rw [Tree.compatible, none h]
      exact ⟨by simp [localOK], il, ir⟩
  rw [compatible_display _ t ok]
  unfold Tree.spr
  generalize eq : fetch (t.parcels (fun _ => false)) = loads
  have zero : ∀ e, (fun (_ : E) => false) e = false → loads e = .empty := by
    rw [← eq]
    exact fetch_off _ _
  clear eq ok
  induction t with
  | tip x h s =>
    rw [Tree.regraft, split_off _ _ loads zero _ (by simp)]
    simp [Tree.plain]
  | fork x h s l r il ir =>
    rw [Tree.regraft, split_off _ _ loads zero _ (by simp), il, ir]
    simp [Tree.plain]

theorem single_few (e : E) (h : List E) (hn : h.Nodup) :
    (h.filter (singleMove e)).length ≤ 1 := by
  have nn := hn.filter (singleMove e)
  have one : ∀ i ∈ h.filter (singleMove e), i = e := by
    simp [singleMove]
  generalize h.filter (singleMove e) = a at nn one ⊢
  cases a with
  | nil => simp
  | cons i a =>
    cases a with
    | nil => simp
    | cons j b =>
      have q := (one i (by simp)).trans (one j (by simp)).symm
      simp [q] at nn

theorem single_compatible (e : E) (t : Tree A E) (inside : Bool)
    (hn : t.inputs.Nodup) (hl : t.legal e)
    (ho : inside = true → e ∉ t.inputs ∧ e ∉ t.outputs) :
    t.compatible (singleMove e) inside := by
  have sel : ∀ s : List E, s.any (singleMove e) = true ↔ e ∈ s := by
    simp [singleMove]
  have off : ∀ s : List E, s.any (singleMove e) = false ↔ e ∉ s := by
    intro s
    rw [← sel]
    simp
  induction t generalizing inside with
  | tip x h s =>
    refine ⟨single_few _ _ hn, fun b => (off h).mpr (ho b).1, ?_⟩
    rw [Bool.or_eq_true, sel, off]
    exact fun a => a.elim (fun b => (ho b).2) hl
  | fork x h s l r il ir =>
    simp only [Tree.inputs, List.append_assoc, List.nodup_append] at hn
    obtain ⟨hu, ⟨nl, nr, _⟩, sep⟩ := hn
    obtain ⟨a, bl, br⟩ := hl
    simp only [Tree.inputs, Tree.outputs, List.mem_append, not_or] at ho a
    have outside (b : (inside || h.any (singleMove e)) = true) :
        (e ∉ l.inputs ∧ e ∉ r.inputs) ∧ (e ∉ s ∧ e ∉ l.outputs) ∧ e ∉ r.outputs := by
      rw [Bool.or_eq_true, sel] at b
      rcases b with b|b
      · exact ⟨⟨(ho b).1.1.2, (ho b).1.2⟩, (ho b).2⟩
      · exact ⟨⟨fun c => sep e b e (List.mem_append.mpr (.inl c)) rfl,
          fun c => sep e b e (List.mem_append.mpr (.inr c)) rfl⟩, a b⟩
    exact ⟨⟨single_few _ _ hu, fun b => (off _).mpr (ho b).1.1.1,
      fun b => (off _).mpr (outside b).2.1.1⟩,
      il _ nl bl (fun b => ⟨(outside b).1.1, (outside b).2.1.2⟩),
      ir _ nr br (fun b => ⟨(outside b).1.2, (outside b).2.2⟩)⟩

/-- `thm:display` Every legal individual placement can be displayed. -/
theorem single_display (t : Tree A E) (hn : t.inputs.Nodup) (e : E) (hl : t.legal e) :
    t.display (singleMove e) = t.spr (singleMove e) := by
  exact compatible_display _ _ (single_compatible e t false hn hl (by simp))

end SprtaAugmentation
