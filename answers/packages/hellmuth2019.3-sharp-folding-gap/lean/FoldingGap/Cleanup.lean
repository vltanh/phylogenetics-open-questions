module

public import FoldingGap.Budget

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Gene

variable {I S : Type} {T : Gene I S} {i j : I} {a b : S} [Fintype S]

variable [Fintype I]

private theorem test_one (p : Prop) [Decidable p] : (0 : ℕ) < (if p then 1 else 0) ↔ p := by
  split <;> simp_all

omit [Fintype S] in
theorem raw_tip (T : Gene I S) :
    Relation.ReflTransGen T.rawStep (.tip a) (.tip b) ↔ a = b := by
  constructor
  · intro p
    rcases p.cases_head with h|⟨w,h,_⟩
    · exact Raw.tip.inj h
    · cases w <;> simp [rawStep,rawArity] at h
  · rintro rfl
    exact .refl

omit [Fintype S] in
theorem raw_joint (T : Gene I S) :
    Relation.ReflTransGen T.rawStep (.joint a) (.tip b) ↔ a = b ∧ 2 ≤ T.copies a := by
  constructor
  · intro p
    rcases p.cases_head with h|⟨w,h,q⟩
    · cases h
    cases w with
    | tip t =>
      obtain rfl := (raw_tip T).mp q
      simpa [rawStep,rawArity,test_one] using h
    | _ => simp [rawStep,rawArity] at h
  · intro h
    exact .single (by simpa only [rawStep,rawArity,test_one] using h)

theorem Good.before (ok : T.Good) {i : I} :
    Relation.ReflTransGen T.rawStep (.node i) (.tip a) ↔ a ∈ T.colors i := by
  rw [ok.support]
  constructor
  · intro p
    rcases p.cases_head with h|⟨w,h,q⟩
    · cases h
    cases w with
    | node j =>
      have e : j ∈ T.branch i := by simpa [rawStep,rawArity,test_one] using h
      exact .inr ⟨j,e,ok.before.mp q⟩
    | joint b =>
      obtain ⟨rfl,hb⟩ := (raw_joint T).mp q
      left
      simpa [rawStep,rawArity,hb,List.count_pos_iff] using h
    | tip b =>
      obtain rfl := (raw_tip T).mp q
      left
      unfold rawStep rawArity at h
      split at h
      · omega
      exact List.count_pos_iff.mp h
    | plant => simp [rawStep,rawArity] at h
  · rintro (h|⟨j,e,h⟩)
    · by_cases p : 2 ≤ T.copies a
      · exact ((raw_joint T).mpr ⟨rfl,p⟩).head (by
          simp [rawStep,rawArity,p,List.count_pos_iff,h])
      · exact .single (by simp [rawStep,rawArity,p,List.count_pos_iff,h])
    · exact (ok.before.mpr h).head (by simp [rawStep,rawArity,e])
termination_by T.tickBound - T.tick i
decreasing_by all_goals exact child_drop ok e

theorem Good.region (ok : T.Good) (a : S) (v : Raw I S) :
    T.mono a v ↔
      match v with
      | .node i => T.colors i = {a}
      | .joint b => b = a ∧ 2 ≤ T.copies a
      | _ => False := by
  cases v with
  | plant =>
    simp only [iff_false]
    intro h
    have he : T.colors T.root = {a} := by
      ext b
      rw [mem_singleton,← h.2,← ok.before]
      constructor
      · exact fun p => p.head (by simp [rawStep,rawArity])
      · intro _
        exact ok.before.mpr (by rw [ok.top];exact mem_univ _)
    exact single_pure he ok.root
  | node i =>
    simp only [mono,ok.before]
    exact ⟨fun h => by ext b;rw [h.2,mem_singleton],fun h => by simp [h]⟩
  | joint b =>
    simp only [mono,raw_joint]
    constructor
    · intro h
      obtain ⟨rfl,hi⟩ := (h.2 a).mpr rfl
      exact ⟨rfl,hi⟩
    · rintro ⟨rfl,hi⟩
      exact ⟨by simp,by simp [hi,eq_comm]⟩
  | tip b =>
    simp only [iff_false]
    intro h
    exact h.1 (congrArg Raw.tip ((raw_tip T).mp ((h.2 a).mpr rfl)))

theorem Good.direct_or_boundary (ok : T.Good) (a : S) (v : Raw I S) :
    T.endParent a v ↔ ∃ i, v = .node i ∧ T.Mixed i ∧ T.port i a := by
  have none : (∀ v, ¬ T.mono a v) ↔ ¬ 2 ≤ T.copies a := by
    constructor
    · intro h ha
      exact h (.joint a) ((ok.region _ _).mpr ⟨rfl,ha⟩)
    · intro no v hv
      rw [ok.region] at hv
      cases v with
      | plant | tip => exact hv
      | node i => exact no (ok.pure_many hv)
      | joint _ => exact no hv.2
  have mixed (i) (ha : a ∈ T.colors i) (no : T.colors i ≠ {a}) : T.Mixed i := by
    by_contra n
    obtain ⟨b,hb⟩ := ok.single n
    rw [hb,mem_singleton] at ha
    exact no (ha ▸ hb)
  unfold endParent entrance
  rw [none]
  constructor
  · rintro (⟨outside,w,e,m⟩|⟨small,e⟩)
    · rw [ok.region] at m outside
      cases w with
      | plant | tip => exact False.elim m
      | node j =>
        cases v with
        | plant =>
          have same : j = T.root := by simpa [rawStep,rawArity,test_one] using e
          subst j
          exact False.elim (single_pure m ok.root)
        | node i =>
          have hit : j ∈ T.branch i := by simpa [rawStep,rawArity,test_one] using e
          have haveA := ok.subset hit (show a ∈ T.colors j by simp [m])
          exact ⟨i,rfl,mixed i haveA outside,.inr ⟨j,hit,m⟩⟩
        | _ => simp [rawStep,rawArity] at e
      | joint b =>
        change b = a ∧ _ at m
        obtain ⟨rfl,hi⟩ := m
        cases v with
        | node i =>
          have p : b ∈ T.buds i := by simpa [rawStep,rawArity,hi,List.count_pos_iff] using e
          exact ⟨i,rfl,mixed i ((ok.support i _).mpr (.inl p)) outside,.inl p⟩
        | _ => simp [rawStep,rawArity] at e
    · cases v with
      | node i =>
        have p : a ∈ T.buds i := by simpa [rawStep,rawArity,small,List.count_pos_iff] using e
        exact ⟨i,rfl,mixed i ((ok.support i _).mpr (.inl p)) (fun h => small (ok.pure_many h)),.inl p⟩
      | joint b =>
        have eq : b = a ∧ 2 ≤ T.copies b := by simpa [rawStep,rawArity,test_one] using e
        exact (small (eq.1 ▸ eq.2)).elim
      | _ => simp [rawStep,rawArity] at e
  · rintro ⟨i,rfl,live,port⟩
    have out : ¬ T.mono a (.node i) := fun h => single_pure ((ok.region _ _).mp h) live
    rcases port with p|⟨j,e,h⟩
    · by_cases hi : 2 ≤ T.copies a
      · exact .inl ⟨out,.joint a,by simp [rawStep,rawArity,hi,List.count_pos_iff,p],
          (ok.region _ _).mpr ⟨rfl,hi⟩⟩
      · exact .inr ⟨hi,by simp [rawStep,rawArity,hi,List.count_pos_iff,p]⟩
    · exact .inl ⟨out,.node j,by simp [rawStep,rawArity,e],(ok.region _ _).mpr h⟩

end Gene

end FoldingGap
