module

public import LevelTwoWern.SupportDefs

@[expose] public section

namespace LevelTwoWern

open Relation

private def Way {α : Type} (N : Network) (h : History) (s : ℕ → α) (a b : ℕ) : Prop :=
  (Switch N h a b ∨ Switch N h b a) ∧ s a = s b

private def Meets (S : Finset ℕ) (v a b : ℕ) : Prop :=
  a = v ∨ b = v ∨ (a ∈ S ↔ b ∈ S)

private theorem through {α : Type} {N : Network} {h : History} {s : ℕ → α} {S : Finset ℕ} {v x y : ℕ}
    (cut : ∀ a b, Switch N h a b → Meets S v a b)
    (path : ReflTransGen (Way N h s) x y)
    (hx : x ∈ S) (hy : y ∉ S) : s v = s x := by
  by_contra hv
  have keep : y ∈ S ∧ s y = s x := by
    clear hy
    induction path with
    | refl => exact ⟨hx, rfl⟩
    | @tail a b _ step ih =>
      have hab : Meets S v a b := by
        rcases step.1 with e|e
        · exact cut _ _ e
        · have := cut _ _ e
          unfold Meets at *
          tauto
      have ha : a ≠ v := by rintro rfl; exact hv ih.2
      have he := step.2.symm.trans ih.2
      have hb : b ≠ v := by rintro rfl; exact hv he
      exact ⟨((hab.resolve_left ha).resolve_left hb).mp ih.1, he⟩
  exact hy keep.1

private theorem switched_cut {N : Network} (h : History) (S : Finset ℕ) (v : ℕ)
    (g : ∀ e ∈ N.genetic, Meets S v e.1 e.2 ∨ ∃ c ∈ N.contacts, Receives c h e.2)
    (c : ∀ e ∈ N.contacts, h e = .zero ∨ Meets S v e.1 e.2) :
    ∀ a b, Switch N h a b → Meets S v a b := by
  rintro a b (⟨he, hn⟩ | ⟨e, he, hm⟩)
  · exact (g (a,b) he).resolve_right hn
  · rcases hm with ⟨hd,rfl⟩|⟨hd,rfl⟩
    · exact (c _ he).resolve_left (by simp [hd])
    · have hh := (c _ he).resolve_left (by simp [hd])
      simp only [Meets] at hh ⊢
      tauto

private theorem six_conflict {α : Type} (tip : ℕ → α) (h01 : tip 1 = tip 0)
    (h23 : tip 2 = tip 3) (h45 : tip 4 = tip 5) (d12 : tip 1 ≠ tip 2) (d14 : tip 1 ≠ tip 4)
    (h : History) (s : ℕ → α)
    (tips : ∀ i ∈ Finset.range 6, s i = tip i)
    (paths : ∀ x ∈ secondNet.vertices, ∀ y ∈ secondNet.vertices, s x = s y →
      ReflTransGen (Way secondNet h s) x y) : False := by
  have walk (x y : ℕ) (hx : x < 6) (hy : y < 6) (he : tip x = tip y) :
      ReflTransGen (Way secondNet h s) x y := by
    apply paths x (Finset.mem_range.mpr (by omega)) y (Finset.mem_range.mpr (by omega))
    rw [tips x (Finset.mem_range.mpr hx), tips y (Finset.mem_range.mpr hy), he]
  have h10 := walk 1 0 (by decide) (by decide) h01
  have h23 := walk 2 3 (by decide) (by decide) h23
  have h45 := walk 4 5 (by decide) (by decide) h45
  have diff (x : ℕ) (hx : x = 2 ∨ x = 4) : s 1 ≠ s x := by
    have h1 := tips 1 (by decide)
    have h2 := tips 2 (by decide)
    have h4 := tips 4 (by decide)
    rcases hx with rfl|rfl <;> simp only [h1, h2, h4] <;> assumption
  cases hs : h (14,15) with
  | zero =>
    have cut : ∀ a b, Switch secondNet h a b → Meets {1,4,13,14} 13 a b := by
      apply switched_cut
      all_goals simp [secondNet, firstNet, exchange, Meets, hs]
    exact diff 4 (.inr rfl) ((through cut h10 (by decide) (by decide)).symm.trans
      (through cut h45 (by decide) (by decide)))
  | forward =>
    have cut : ∀ a b, Switch secondNet h a b → Meets {1,2,14,15} 14 a b := by
      apply switched_cut
      all_goals simp [secondNet, firstNet, exchange, Meets, Receives, hs]
    exact diff 2 (.inl rfl) ((through cut h10 (by decide) (by decide)).symm.trans
      (through cut h23 (by decide) (by decide)))
  | backward =>
    have cut : ∀ a b, Switch secondNet h a b → Meets {1,2,14,15} 15 a b := by
      apply switched_cut
      all_goals simp [secondNet, firstNet, exchange, Meets, Receives, hs]
    exact diff 2 (.inl rfl) ((through cut h10 (by decide) (by decide)).symm.trans
      (through cut h23 (by decide) (by decide)))

/-- The cut obstruction only uses the paired observations at leaves zero through five. -/
theorem six_observations (tip : ℕ → Fin 3) (h01 : tip 1 = tip 0)
    (h23 : tip 2 = tip 3) (h45 : tip 4 = tip 5) (d12 : tip 1 ≠ tip 2) (d14 : tip 1 ≠ tip 4) :
    ¬ ThreeStatePattern secondNet tip := by
  rintro ⟨h, s, tips, _, paths⟩
  exact six_conflict tip h01 h23 h45 d12 d14 h s
    (fun i hi => tips i (Finset.range_mono (by decide : 6 ≤ 7) hi)) paths

private def lab (x : ℕ) : Fin 3 :=
  if x ∈ ({2,3,11,12} : Finset ℕ) then 1
  else if x ∈ ({4,5,6,13,14,15} : Finset ℕ) then 2 else 0

private def chosen : History := basicHistory (.zero, .forward)

private def hub (c : Fin 3) : ℕ := if c = 0 then 16 else if c = 1 then 12 else 13

private theorem connected (x : ℕ) (hx : x ∈ firstNet.vertices) :
    ReflTransGen (Way firstNet chosen lab) (hub (lab x)) x := by
  have edge : ∀ e ∈ ({(16,7),(16,9),(7,10),(10,1),(9,0),(9,8),(12,3),(12,11),(11,2),
        (13,4),(13,14),(14,5),(14,15),(15,6)} : Finset Arc),
      Way firstNet chosen lab e.1 e.2 := by
    simp [Way, Switch, firstNet, Receives, IsContactArc, chosen, basicHistory, lab]
  have step (a b : ℕ) (he : Way firstNet chosen lab a b)
      (p : ReflTransGen (Way firstNet chosen lab) (hub (lab a)) a) :
      ReflTransGen (Way firstNet chosen lab) (hub (lab b)) b := by
    rw [← he.2]
    exact p.tail he
  simp only [firstNet, Finset.mem_range] at hx
  interval_cases x
  · exact (step 9 0 (edge (9,0) (by decide)) (step 16 9 (edge (16,9) (by decide)) .refl))
  · exact (step 10 1 (edge (10,1) (by decide)) (step 7 10 (edge (7,10) (by decide)) (step 16 7 (edge (16,7) (by decide)) .refl)))
  · exact (step 11 2 (edge (11,2) (by decide)) (step 12 11 (edge (12,11) (by decide)) .refl))
  · exact (step 12 3 (edge (12,3) (by decide)) .refl)
  · exact (step 13 4 (edge (13,4) (by decide)) .refl)
  · exact (step 14 5 (edge (14,5) (by decide)) (step 13 14 (edge (13,14) (by decide)) .refl))
  · exact (step 15 6 (edge (15,6) (by decide)) (step 14 15 (edge (14,15) (by decide)) (step 13 14 (edge (13,14) (by decide)) .refl)))
  · exact (step 16 7 (edge (16,7) (by decide)) .refl)
  · exact (step 9 8 (edge (9,8) (by decide)) (step 16 9 (edge (16,9) (by decide)) .refl))
  · exact (step 16 9 (edge (16,9) (by decide)) .refl)
  · exact (step 7 10 (edge (7,10) (by decide)) (step 16 7 (edge (16,7) (by decide)) .refl))
  · exact (step 12 11 (edge (12,11) (by decide)) .refl)
  · exact .refl
  · exact .refl
  · exact (step 13 14 (edge (13,14) (by decide)) .refl)
  · exact (step 14 15 (edge (14,15) (by decide)) (step 13 14 (edge (13,14) (by decide)) .refl))
  · exact .refl

private theorem reverse_way {x y : ℕ} (p : ReflTransGen (Way firstNet chosen lab) x y) :
    ReflTransGen (Way firstNet chosen lab) y x := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.head ⟨e.1.symm, e.2.symm⟩

private theorem possible : ThreeStatePattern firstNet separatingPattern := by
  refine ⟨chosen, lab, ?_, ?_, ?_⟩
  · intro x hx
    simp only [firstNet, Finset.mem_range] at hx
    interval_cases x <;> decide
  · simp [firstNet, chosen, basicHistory, lab]
  · intro x hx y hy he
    have px := connected x hx
    have py := connected y hy
    rw [he] at px
    have back : ReflTransGen (Way firstNet chosen lab) x (hub (lab y)) := by
      exact reverse_way px
    exact back.trans py

/-- The three-state leaf pattern retains information discarded by the unions. -/
theorem three_states_separate :
    ThreeStatePattern firstNet separatingPattern ∧ ¬ ThreeStatePattern secondNet separatingPattern := by
  exact ⟨possible, six_observations _ rfl rfl rfl (by decide) (by decide)⟩

theorem paired_observations :
    ∃ tip : ℕ → ℕ, Supports firstNet (Finset.range 6) tip ∧
      ¬ Supports secondNet (Finset.range 6) tip := by
  refine ⟨fun i => (separatingPattern i).val,?_,?_⟩
  · obtain ⟨h,s,tips,share,paths⟩ := possible
    refine ⟨h,fun x => (s x).val,?_,?_,?_⟩
    · exact fun x hx => congrArg Fin.val (tips x (Finset.range_mono (by decide : 6 ≤ 7) hx))
    · exact fun c hc e => congrArg Fin.val (share c hc e)
    · intro x hx y hy e
      have path := paths x hx y hy (Fin.ext e)
      exact ReflTransGen.mono (r := Way firstNet h s)
        (fun _ _ r => ⟨r.1,congrArg Fin.val r.2⟩) x y path
  · rintro ⟨h,s,tips,_,paths⟩
    exact six_conflict (fun i => (separatingPattern i).val) rfl rfl rfl
      (by decide) (by decide) h s tips paths

end LevelTwoWern
