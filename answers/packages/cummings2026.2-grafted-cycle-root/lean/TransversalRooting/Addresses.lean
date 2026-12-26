module

public import TransversalRooting.PieceDefs

@[expose] public section

namespace TransversalRooting


lemma direction_child (p e : Address) (b : Bool) :
    direction p e = some b ↔ p ++ [b] <+: e := by
  unfold direction
  split
  next hp =>
    obtain ⟨l, rfl⟩ := hp
    rw [List.drop_left, List.prefix_append_right_inj]
    cases l <;> simp [List.cons_prefix_cons, eq_comm]
  next hp =>
    exact iff_of_false (by simp) (fun hx => hp ((List.prefix_append _ _).trans hx))

lemma direction_self (p : Address) : direction p p = none := by simp [direction]

lemma direction_proper (p e : Address) (h : p <+: e) (hne : p ≠ e) :
    ∃ b, direction p e = some b := by
  obtain ⟨l, rfl⟩ := h
  cases l with
  | nil => simp at hne
  | cons b l =>
    exact ⟨b, (direction_child _ _ _).mpr (by simp [List.prefix_append_right_inj,
      List.cons_prefix_cons])⟩

lemma shared_spec (x y : Address) : sharedPath x y <+: x ∧ sharedPath x y <+: y ∧
    ∀ u : Address, u <+: x → u <+: y → u <+: sharedPath x y := by
  induction x generalizing y with
  | nil => simp [sharedPath]
  | cons b x ih =>
    cases y with
    | nil => simp [sharedPath]
    | cons c y =>
      by_cases he : b = c
      · subst c
        obtain ⟨h, h', hmax⟩ := ih y
        simp only [sharedPath, ite_true, List.prefix_cons_inj]
        refine ⟨h, h', ?_⟩
        rintro (_ | ⟨a, u⟩) hx hy
        · exact List.nil_prefix
        simp only [List.cons_prefix_cons] at hx hy ⊢
        exact ⟨hx.1, hmax u hx.2 hy.2⟩
      simp only [sharedPath, ite_eq_right he]
      refine ⟨List.nil_prefix, List.nil_prefix, ?_⟩
      rintro (_ | ⟨a, u⟩) hx hy
      · exact List.nil_prefix
      simp only [List.cons_prefix_cons] at hx hy
      exact False.elim (he (hx.1.symm.trans hy.1))

private lemma prefix_eq {u v : Address} (hu : u <+: v) (hv : v <+: u) : u = v :=
  hu.eq_of_length_le hv.length_le

private lemma shared_up (e p x : Address) (hu : direction p e = none) (hx : p <+: x) :
    sharedPath e x = sharedPath e p := by
  obtain ⟨h1, h2, h3⟩ := shared_spec e x
  obtain ⟨g1, g2, g3⟩ := shared_spec e p
  apply prefix_eq _ (h3 _ g1 (g2.trans hx))
  apply g3 _ h1
  rcases List.prefix_or_prefix_of_prefix h2 hx with ha | hb
  · exact ha
  by_cases hh : p = sharedPath e x
  · rw [hh]
  obtain ⟨b, hd⟩ := direction_proper p _ hb hh
  have := (direction_child p e b).mpr (((direction_child p _ b).mp hd).trans h1)
  simp [hu] at this

private lemma shared_down (e p x y : Address) (b : Bool) (hd : direction p e = some b)
    (hx : p ++ [b] <+: x) (hy : p ++ [!b] <+: y)
    (d : Address → ℝ) (hm : IncreasingTo e d) :
    d (sharedPath e y) < d (sharedPath e x) := by
  obtain ⟨h1, _, h3⟩ := shared_spec e x
  obtain ⟨_, g2, _⟩ := shared_spec e y
  have hb := h3 _ ((direction_child p e b).mp hd) hx
  have hf : ¬ (p ++ [b] <+: sharedPath e y) := by
    intro hh
    have hh' := (direction_child p y b).mpr (hh.trans g2)
    rw [(direction_child p y (!b)).mpr hy] at hh'
    cases b <;> simp at hh'
  have he := (direction_child p e b).mp hd
  have hl := (shared_spec e y).1
  have hg : sharedPath e y <+: p ++ [b] :=
    (List.prefix_or_prefix_of_prefix hl he).resolve_right hf
  exact hm _ _ (hg.trans hb) h1 (fun h => hf (h.symm ▸ hb))

/-- Strict depth on the anchor path turns the two attenuation probes into a direction. -/
theorem direction_from_probes (e p x y : Address)
    (hx : p ++ [false] <+: x) (hy : p ++ [true] <+: y)
    (d : Address → ℝ) (hm : IncreasingTo e d) :
    probe (attenuation (d (sharedPath e x))) (attenuation (d (sharedPath e y))) =
      direction p e := by
  have hlt (a b : ℝ) (h : a < b) : attenuation b < attenuation a := by
    unfold attenuation
    exact Real.exp_lt_exp.mpr (by linarith)
  cases hd : direction p e with
  | none =>
    rw [shared_up e p x hd ((List.prefix_append _ _).trans hx),
      shared_up e p y hd ((List.prefix_append _ _).trans hy)]
    simp [probe]
  | some b =>
    cases b with
    | false =>
      have h := hlt _ _ (shared_down e p x y false hd hx hy d hm)
      simp [probe, h]
    | true =>
      have h := hlt _ _ (shared_down e p y x true hd hy hx d hm)
      simp [probe, h, h.not_gt]

end TransversalRooting
