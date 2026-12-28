module

public import SoftwiredCounting.PanelDefs

@[expose] public section

namespace SoftwiredCounting

theorem pair_select (f : Bool → Bool → Bool) (h : ∀ u : Bool, ∃ b c, f b c = u) :
    ∃ p : Bool → Bool, ∀ u : Bool, ∃ b, f b (p b) = u := by
  obtain ⟨b,c,hc⟩ := h false
  obtain ⟨d,e,he⟩ := h true
  by_cases hd : b = d
  · subst d
    by_cases hx : f (!b) false = true
    · refine ⟨fun i => if i = b then c else false, ?_⟩
      rintro (_ | _)
      · exact ⟨b, by simp [hc]⟩
      · exact ⟨!b, by simpa using hx⟩
    · refine ⟨fun i => if i = b then e else false, ?_⟩
      rintro (_ | _)
      · exact ⟨!b, by simpa using hx⟩
      · exact ⟨b, by simp [he]⟩
  · refine ⟨fun i => if i = b then c else e, ?_⟩
    rintro (_ | _)
    · exact ⟨b, by simp [hc]⟩
    · exact ⟨d, by simp [Ne.symm hd, he]⟩

theorem panel_realization {n d m t : ℕ} (G : Panel n d m) (a : Fin n → Bool)
    (h : ∀ e, Mixed G a e) (y : Lamps m t) : (view G a, y) ∈ readings G t := by
  classical
  choose p hp using fun e => pair_select (marked G a e) (h e)
  choose r hr using fun e i => hp e (y e i)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, p, r, Prod.ext rfl (funext fun e =>
    funext fun i => hr e i)⟩

theorem fixed_output {n d m t : ℕ} (G : Panel n d m) (a : Fin n → Bool)
    (h : ¬ ∀ e, Mixed G a e) :
    ∃ e, ∀ (p : Taps m) (r : Lamps m t) i,
      (panelRead G a p r).2 e i = marked G a e false false := by
  classical
  obtain ⟨e, he⟩ := not_forall.mp h
  refine ⟨e, fun p r i => ?_⟩
  by_contra hn
  apply he
  intro b
  by_cases h₀ : marked G a e false false = b
  · exact ⟨false,false,h₀⟩
  · refine ⟨r e i,p e (r e i),?_⟩
    change (panelRead G a p r).2 e i = b
    revert hn h₀
    generalize (panelRead G a p r).2 e i = x
    generalize marked G a e false false = z
    cases b <;> cases x <;> cases z <;> decide

/-- Replace a forced row by a free bit string. The assignment determines which row to restore. -/
theorem forced_row_bound {n d m t : ℕ} (G : Panel n d m) (B : Finset (Pattern d m t))
    (hB : ∀ w ∈ B, w ∈ readings G t ∧ w.1 ∉ projections G) :
    B.card * 2 ^ t ≤ 2 ^ n * (2 ^ t) ^ m := by
  classical
  have aux (a : Fin n → Bool) : ∃ s : Option (Fin m), ∀ (p : Taps m) (r : Lamps m t),
      panelRead G a p r ∈ B →
      ∃ e, s = some e ∧ ∀ i, (panelRead G a p r).2 e i = marked G a e false false := by
    by_cases h : ∀ e, Mixed G a e
    · refine ⟨none, fun p r hr => ?_⟩
      exact ((hB _ hr).2 (Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)).elim
    · obtain ⟨e, he⟩ := fixed_output (t := t) G a h
      exact ⟨some e, fun p r _ => ⟨e,rfl,he p r⟩⟩
  choose slot hslot using aux
  have pick (w : ↥B) : ∃ a : Fin n → Bool, w.val.1 = view G a ∧
      ∃ e, slot a = some e ∧ ∀ i, w.val.2 e i = marked G a e false false := by
    obtain ⟨a, p, r, hw⟩ := (Finset.mem_filter.mp (hB _ w.property).1).2
    have hm := w.property
    rw [← hw] at hm ⊢
    exact ⟨a,rfl,hslot a p r hm⟩
  choose assignment head place which fixed using pick
  let encode : ↥B × (Fin t → Bool) → (Fin n → Bool) × Lamps m t := fun z =>
    (assignment z.1, Function.update z.1.val.2 (place z.1) z.2)
  have hinj : Function.Injective encode := by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    have he : place u = place v := Option.some.inj (by rw [← which u, ← which v, ha])
    change Function.update u.val.2 (place u) x = Function.update v.val.2 (place v) y at hb
    rw [he] at hb
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · exact (head u).trans ((congrArg (view G) ha).trans (head v).symm)
      · change u.val.2 = v.val.2
        funext e
        by_cases he' : e = place v
        · rw [he']
          funext i
          exact (he ▸ fixed u i : u.val.2 (place v) i = marked G (assignment u) (place v) false false).trans
            (by rw [ha, fixed v i])
        · simpa only [Function.update_of_ne he'] using congrFun hb e
    · simpa using congrFun hb (place v)
  simpa [Lamps, Fintype.card_fun] using Fintype.card_le_of_injective encode hinj

theorem panel_decode {n d m : ℕ} (G : Panel n d m) (t : ℕ) (ht : n < t) :
    (readings G t).card / (2 ^ t) ^ m = (projections G).card := by
  classical
  let U := (projections G) ×ˢ (Finset.univ : Finset (Lamps m t))
  have hu : U ⊆ readings G t := by
    rintro ⟨v,y⟩ h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp h).1
    exact panel_realization G a (Finset.mem_filter.mp ha).2 y
  have hb := forced_row_bound G (readings G t \ U) (by
    intro w hw
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hw
    exact ⟨h₁,fun hv => h₂ (Finset.mem_product.mpr ⟨hv,Finset.mem_univ _⟩)⟩)
  have hl : (readings G t \ U).card < (2 ^ t) ^ m := by
    apply (Nat.mul_lt_mul_right (by positivity : 0 < 2 ^ t)).mp
    refine lt_of_le_of_lt hb ?_
    rw [mul_comm ((2 ^ t) ^ m)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) ht) (by positivity)
  have hc := Finset.card_sdiff_add_card_eq_card hu
  have hU : U.card = (projections G).card * (2 ^ t) ^ m := by
    simp [U, Lamps]
  rw [hU] at hc
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, one_mul]
    omega

end SoftwiredCounting
