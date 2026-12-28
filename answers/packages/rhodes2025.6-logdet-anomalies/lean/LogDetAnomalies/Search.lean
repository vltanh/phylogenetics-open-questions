module

public import LogDetAnomalies.SearchDefs

@[expose] public section

namespace LogDetAnomalies

theorem traces_before {H : Type*} (r : H → ℕ) (up : H → Bool → H)
    (use : (H → Bool) → H → H × H → Prop) (ok : traces r up use) (t : H → Bool)
    (e : H × H) (x : H) (hx : use t x e) : r e.1 ≤ r x := by
  rcases ok x with ⟨_,none⟩|⟨lt,step⟩
  · exact (none _ _ hx).elim
  rcases (step t e).mp hx with rfl|tail
  · exact le_rfl
  exact (traces_before r up use ok t e _ tail).trans (lt _).le
termination_by r x
decreasing_by exact lt _

theorem traces_below {H : Type*} (r : H → ℕ) (up : H → Bool → H)
    (use : (H → Bool) → H → H × H → Prop) (ok : traces r up use)
    (t u : H → Bool) (v : H) (eq : ∀ x, x ≠ v → t x = u x)
    (e : H × H) (x : H) (hx : r x < r v) : use t x e ↔ use u x e := by
  rcases ok x with ⟨_,none⟩|⟨lt,step⟩
  · simp [none]
  have ne : x ≠ v := ne_of_apply_ne r hx.ne
  rw [step t,step u,eq x ne]
  exact or_congr_right (traces_below r up use ok t u v eq e _ ((lt _).trans hx))
termination_by r x
decreasing_by exact lt _

private theorem trace_step {H : Type*} [DecidableEq H] (r : H → ℕ) (up : H → Bool → H)
    (use : (H → Bool) → H → H × H → Prop) (ok : traces r up use)
    (v : H) (hv : 0 < r v) (x : H) (hx : x = v ∨ r x < r v) (t : H → Bool) :
    r (advance up v (t v) x) < r v ∧
    ∀ e, use t x e ↔ (x = v ∧ e = (v,up v (t v))) ∨ use t (advance up v (t v) x) e := by
  rcases hx with rfl|lt
  · rcases ok x with ⟨z,_⟩|⟨lt,step⟩
    · exact (hv.ne' z).elim
    simpa [advance] using And.intro (lt (t x)) (step t)
  · simp [advance,ne_of_apply_ne r lt.ne,lt]

theorem search_step {H : Type*} [DecidableEq H] (r : H → ℕ) (up : H → Bool → H)
    (use : (H → Bool) → H → H × H → Prop) (ok : traces r up use)
    (α : H → ℝ) (a b c v : H) (hv : 0 < r v)
    (ha : a = v ∨ r a < r v) (hb : b = v ∨ r b < r v) (hc : c = v ∨ r c < r v) :
    attainable α use a b c ↔ ∃ d f : Bool, (α v = 1 → d = f) ∧
      ((a = v ∧ c = v ∧ b ≠ v ∧ up v d = up v f) ∨
      attainable α use (advance up v d a) (advance up v f b) (advance up v f c)) := by
  have branch (x : Draw H) (t : Draw H) (same : ∀ w, w ≠ v → x w = t w) :
      (∃ e, use (firstSwitch x) a e ∧ use (secondSwitch x) c e ∧ ¬use (secondSwitch x) b e) ↔
      (a = v ∧ c = v ∧ b ≠ v ∧ up v (x v).1 = up v (x v).2) ∨
      ∃ e, use (firstSwitch t) (advance up v (x v).1 a) e ∧
        use (secondSwitch t) (advance up v (x v).2 c) e ∧
        ¬use (secondSwitch t) (advance up v (x v).2 b) e := by
    obtain ⟨la,pa⟩ := trace_step r up use ok v hv a ha (firstSwitch x)
    obtain ⟨lc,pc⟩ := trace_step r up use ok v hv c hc (secondSwitch x)
    obtain ⟨lb,pb⟩ := trace_step r up use ok v hv b hb (secondSwitch x)
    have qa := traces_below r up use ok (firstSwitch x) (firstSwitch t) v
      (fun w hw => congrArg Prod.fst (same w hw))
    have qb := traces_below r up use ok (secondSwitch x) (secondSwitch t) v
      (fun w hw => congrArg Prod.snd (same w hw))
    have below (T : H → Bool) (w : H) (lw : r w < r v) (e) (h : use T w e) :=
      (traces_before r up use ok T e w h).trans_lt lw
    constructor
    · rintro ⟨e,A,C,B⟩
      rw [pa,qa e _ la] at A
      rw [pc,qb e _ lc] at C
      rw [pb,qb e _ lb] at B
      rcases A with ⟨av,rfl⟩|A
      · rcases C with ⟨cv,eq⟩|C
        · exact Or.inl ⟨av,cv,fun bv => B (.inl ⟨bv,eq⟩),congrArg Prod.snd eq⟩
        exact (lt_irrefl _ (below _ _ lc _ C)).elim
      rcases C with ⟨_,rfl⟩|C
      · exact (lt_irrefl _ (below _ _ la _ A)).elim
      exact Or.inr ⟨e,A,C,fun h => B (.inr h)⟩
    · rintro (⟨av,cv,bv,eq⟩|⟨e,A,C,B⟩)
      · refine ⟨(v,up v (x v).1),(pa _).mpr (.inl ⟨av,rfl⟩),
          (pc _).mpr (.inl ⟨cv,Prod.ext rfl eq⟩),?_⟩
        rintro h
        rcases (pb _).mp h with ⟨bv',_⟩|tail
        · contradiction
        exact lt_irrefl _ (below _ _ lb _ tail)
      · refine ⟨e,(pa _).mpr (.inr ((qa e _ la).mpr A)),(pc _).mpr (.inr ((qb e _ lc).mpr C)),?_⟩
        intro h
        rcases (pb _).mp h with ⟨_,rfl⟩|tail
        · exact lt_irrefl _ (below _ _ la _ A)
        exact B ((qb e _ lb).mp tail)
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨(x v).1,(x v).2,hx v,?_⟩
    exact ((branch x x (fun _ _ => rfl)).mp h).imp_right (fun z => ⟨x,hx,z⟩)
  · rintro ⟨d,f,h,h'⟩
    have extend (t : Draw H) (ht : allowed α t) :
        allowed α (Function.update t v (d,f)) := by
      intro w hw
      by_cases eq : w = v
      · subst w; simpa using h hw
      · simpa [Function.update_of_ne eq] using ht w hw
    rcases h' with now|⟨t,ht,later⟩
    · let t : Draw H := fun _ => (false,false)
      refine ⟨_,extend t (fun _ _ => rfl),(branch _ t (fun _ n => Function.update_of_ne n _ _)).mpr ?_⟩
      exact Or.inl (by simpa using now)
    · refine ⟨_,extend t ht,(branch _ t (fun _ n => Function.update_of_ne n _ _)).mpr ?_⟩
      exact Or.inr (by simpa using later)

end LogDetAnomalies
