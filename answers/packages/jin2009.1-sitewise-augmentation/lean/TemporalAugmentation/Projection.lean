module

public import TemporalAugmentation.Defs

@[expose] public section

namespace TemporalAugmentation

open Finset Relation

private theorem vertical_iff {n : ℕ} {a b : Vertex n} :
    (a, b) ∈ vertical ↔ parent b = some a := by
  simp [vertical]

private theorem parent_mem_transfer {n : ℕ} {H F : Finset (Arc n)}
    (hF : switching H F) {v t : Vertex n} (ht : t ≠ .root)
    (hparent : parent t = some v) (hmiss : (v, t) ∉ F) :
    ∃ w, (w, t) ∈ H := by
  obtain ⟨w, hw, _⟩ := hF.2.2 t ht
  refine ⟨w, (mem_union.mp (hF.1 hw)).resolve_left ?_⟩
  intro h
  have he := Option.some.inj ((vertical_iff.mp h).symm.trans hparent)
  exact hmiss (he ▸ hw)

private theorem forced_color {n : ℕ} {H F : Finset (Arc n)} {color : Vertex n → Bool}
    (hF : switching H F) (hsize : H.card ≤ transferLimit n) (hcost : changes F color ≤ 1)
    (v : Vertex n) (t : Fin (repetitionCount n) ↪ Vertex n)
    (ht : ∀ i, t i ≠ .root) (hp : ∀ i, parent (t i) = some v)
    (state : Bool) (hs : ∀ i, color (t i) = state) : color v = state := by
  classical
  let kept := univ.filter (fun i : Fin (repetitionCount n) => (v, t i) ∈ F)
  let missed := univ.filter (fun i : Fin (repetitionCount n) => (v, t i) ∉ F)
  have hmiss (i) (hi : i ∈ missed) : ∃ w, (w, t i) ∈ H :=
    parent_mem_transfer hF (ht i) (hp i) (mem_filter.mp hi).2
  have hinj : missed.card ≤ H.card := by
    apply card_le_card_of_injOn (s := missed) (t := H)
      (fun i => if hi : i ∈ missed then ((hmiss i hi).choose, t i) else (v, t i))
    · intro i hi
      have h : i ∈ missed := hi
      show (if h' : i ∈ missed then ((hmiss i h').choose, t i) else (v, t i)) ∈ H
      rw [dite_eq_left h]
      exact (hmiss i h).choose_spec
    · intro i hi j hj he
      exact t.injective (congrArg Prod.snd (by
        simpa only [dite_eq_left (show i ∈ missed from hi),
          dite_eq_left (show j ∈ missed from hj)] using he))
  have htotal : kept.card + missed.card = repetitionCount n := by
    simpa [kept, missed] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin (repetitionCount n))))
        (p := fun i => (v, t i) ∈ F))
  have htally : 1 < kept.card := by
    have hh := hinj.trans hsize
    change kept.card + missed.card = transferLimit n + 2 at htotal
    omega
  by_contra he
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp htally
  have hchange (k) (hk : k ∈ kept) : (v, t k) ∈ F.filter (fun e => color e.1 ≠ color e.2) :=
    mem_filter.mpr ⟨(mem_filter.mp hk).2, by simpa only [hs k] using he⟩
  exact hij (t.injective (congrArg Prod.snd
    (card_le_one.mp hcost _ (hchange i hi) _ (hchange j hj))))

theorem score_one_projection {n : ℕ} (H : Finset (Arc n)) (S : Finset (Port n))
    (hH : feasible H) (hsize : H.card ≤ transferLimit n)
    (hsite : explainAtMost H S 1) : connectedTopic H S := by
  classical
  obtain ⟨F, color, hF, hext, hcost⟩ := hsite
  obtain ⟨rank, hrank⟩ := hH.2.2
  have hroot : color Vertex.root = false :=
    forced_color hF hsize hcost .root ⟨Vertex.guard, by intro i j h; cases h; rfl⟩
      (by intro i h; cases h) (by intro i; rfl) false (by intro i; exact hext (.guard i) rfl)
  have hports (u : Port n) : color (Vertex.port u) = decide (u ∈ S) :=
    forced_color hF hsize hcost (.port u) ⟨Vertex.privateTaxon u, by intro i j h; cases h; rfl⟩
      (by intro i h; cases h) (by intro i; rfl) _ (by intro i; exact hext (.privateTaxon u i) rfl)
  have howner (v : Vertex n) (hv : color v = true) : ∃ u ∈ S, owner v = some u := by
    cases v with
    | root => simp [hroot] at hv
    | guard i => have hh := hext (.guard i) rfl; simp [topicColor, hv] at hh
    | port u => exact ⟨u, by simpa [hports u] using hv, rfl⟩
    | privateTaxon u i =>
      have hh := hext (.privateTaxon u i) rfl
      exact ⟨u, by simpa [topicColor] using hh.symm.trans hv, rfl⟩
  let R : Port n → Port n → Prop := fun a b => a ∈ S ∧ b ∈ S ∧ link H a b
  let hsymm : Std.Symm R := ⟨by
    rintro a b ⟨ha, hb, hab, e, he, he'⟩
    exact ⟨hb, ha, hab.symm, e, he, he'.symm⟩⟩
  let C := F.filter (fun e => color e.1 ≠ color e.2)
  have hreach (v : Vertex n) (a : Port n) (hv : color v = true) (ha : owner v = some a) :
      ∃ e ∈ C, ∃ s, owner e.2 = some s ∧ ReflTransGen R s a := by
    induction hvn : rank v using Nat.strong_induction_on generalizing v a with
    | ind k ih =>
      have hv0 : v ≠ Vertex.root := by rintro rfl; simp [hroot] at hv
      obtain ⟨w, hw, _⟩ := hF.2.2 v hv0
      by_cases hwcolor : color w = true
      · obtain ⟨b, hb, hbowner⟩ := howner w hwcolor
        have hlt := hrank (w, v) (hF.1 hw)
        obtain ⟨e, he, s, hs, hreach⟩ := ih (rank w) (by simpa [hvn] using hlt) w b hwcolor hbowner rfl
        refine ⟨e, he, s, hs, ?_⟩
        by_cases hab : b = a
        · exact hab ▸ hreach
        · apply hreach.tail
          have halign : a ∈ S := by
            obtain ⟨a', ha', ha''⟩ := howner v hv
            exact (Option.some.inj (ha''.symm.trans ha)) ▸ ha'
          refine ⟨hb, halign, hab, (w, v), ?_, Or.inl ⟨hbowner, ha⟩⟩
          apply (mem_union.mp (hF.1 hw)).resolve_left
          intro h
          have hvparent := vertical_iff.mp h
          cases v with
          | root => simp [hroot] at hv
          | guard i => simp [owner] at ha
          | port u => simp [parent] at hvparent; subst w; simp [hroot] at hwcolor
          | privateTaxon u i =>
            simp [parent] at hvparent
            subst w
            simp [owner] at hbowner ha
            exact hab (hbowner.symm.trans ha)
      · exact ⟨(w, v), mem_filter.mpr ⟨hw, by simpa only [hv] using hwcolor⟩,
          a, ha, ReflTransGen.refl⟩
  intro u hu v hv
  obtain ⟨e, he, a, ha, hpu⟩ := hreach (.port u) u (by simp [hports, hu]) rfl
  obtain ⟨f, hf, b, hb, hpv⟩ := hreach (.port v) v (by simp [hports, hv]) rfl
  have hef : e = f := card_le_one.mp hcost _ he _ hf
  have hab : a = b := Option.some.inj (ha.symm.trans (hef ▸ hb))
  have hreversed : ReflTransGen R u a := (@ReflTransGen.stdSymm _ R hsymm).symm _ _ hpu
  exact hreversed.trans (hab ▸ hpv)

end TemporalAugmentation
