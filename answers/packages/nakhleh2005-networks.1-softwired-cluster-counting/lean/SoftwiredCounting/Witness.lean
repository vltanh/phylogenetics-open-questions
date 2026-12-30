module

public import SoftwiredCounting.WitnessDefs

@[expose] public section

namespace SoftwiredCounting

open Relation

variable {V X : Type} (N : WitnessNet V X)

theorem selected_path {f : V → V} (hf : Chooses N f) {u v : V}
    (h : ReflTransGen (kept N f) u v) : ReflTransGen N.link u v := by
  refine ReflTransGen.mono ?_ _ _ h
  intro x y hxy
  rw [← hxy.2]
  exact hf.2 y hxy.1

theorem sole_path {f : V → V} (hf : Chooses N f) {u v : V}
    (h : ReflTransGen (sole N.link) u v) : ReflTransGen (kept N f) u v := by
  refine ReflTransGen.mono ?_ _ _ h
  intro x y hxy
  have hy : y ≠ N.root := by
    rintro rfl
    exact N.noRoot x hxy.1
  exact ⟨hy,hxy.2 _ (hf.2 y hy)⟩

theorem path_order {u v : V} (h : ReflTransGen N.link u v) : N.time u ≤ N.time v := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact le_trans ih (N.later _ _ h).le

theorem sole_intersection (f : V → V) {u w z : V}
    (h : ReflTransGen (sole N.link) u z) (hf : Chooses N f)
    (hw : ReflTransGen (kept N f) w z) :
    ReflTransGen (kept N f) w u ∨ N.time u < N.time w ∧ ReflTransGen (kept N f) u w := by
  induction h with
  | refl => exact .inl hw
  | @tail y z h hy ih =>
    rcases hw.cases_tail with eq | ⟨v,hv,hvz⟩
    · subst z
      have h₀ := selected_path N hf (sole_path N hf h)
      exact .inr ⟨lt_of_le_of_lt (path_order N h₀) (N.later _ _ hy.1), sole_path N hf (h.tail hy)⟩
    · have hvy : v = y := hvz.2.symm.trans (hy.2 _ (hf.2 z hvz.1))
      exact ih (hvy ▸ hv)

theorem forced_mark {f : V → V} (hf : Chooses N f) (v u : V) :
    markedVertex N v (cladeOf N f v) u ↔ ReflTransGen (kept N f) v u := by
  constructor
  · rintro ⟨h,hw⟩
    exact (sole_intersection N f (N.forced u) hf hw).resolve_right fun h₀ =>
      (not_lt_of_ge (path_order N h)) h₀.1
  · intro h
    exact ⟨selected_path N hf h,h.trans (sole_path N hf (N.forced u))⟩

theorem climbs {f : V → V} {v u : V} (hu : u ≠ N.root) (hv : u ≠ v) :
    ReflTransGen (kept N f) v u ↔ ReflTransGen (kept N f) v (f u) := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := h.cases_tail.resolve_left hv
    rw [he.2]
    exact hp
  · exact fun h => h.tail ⟨hu,rfl⟩

theorem witness_criterion (v : V) (C : Set X) :
    Accepts N v C ↔ ∃ f, Chooses N f ∧ cladeOf N f v = C := by
  classical
  constructor
  · rintro ⟨ha,hl,hp⟩
    have pick (u : V) : ∃ p, (u = N.root → p = N.root) ∧ (u ≠ N.root →
        N.link p u ∧ (u ≠ v → (markedVertex N v C u ↔ markedVertex N v C p))) := by
      by_cases hu : u = N.root
      · exact ⟨N.root,fun _ => rfl,fun h => (h hu).elim⟩
      by_cases hv : u = v
      · obtain ⟨p,h⟩ := N.parent u hu
        exact ⟨p,fun h => (hu h).elim,fun _ => ⟨h,fun h₀ => (h₀ hv).elim⟩⟩
      obtain ⟨p,h,he⟩ := hp u hu hv
      exact ⟨p,fun h₀ => (hu h₀).elim,fun _ => ⟨h,fun _ => he⟩⟩
    choose f hf using pick
    refine ⟨f,⟨(hf _).1 rfl,fun u hu => ((hf u).2 hu).1⟩,?_⟩
    have test (u : V) : ReflTransGen (kept N f) v u ↔ markedVertex N v C u := by
      induction u using (measure N.time).wf.induction with
      | h u ih =>
        by_cases hv : u = v
        · subst u
          exact iff_of_true ReflTransGen.refl ha
        by_cases hu : u = N.root
        · subst u
          constructor
          · intro h
            obtain ⟨p,_,he⟩ := h.cases_tail.resolve_left hv
            exact (he.1 rfl).elim
          · intro h
            obtain ⟨p,_,he⟩ := h.1.cases_tail.resolve_left hv
            exact (N.noRoot p he).elim
        obtain ⟨he,hm⟩ := (hf u).2 hu
        rw [climbs N hu hv,ih (f u) (N.later _ _ he),hm hv]
    ext x
    exact (test (N.leaf x)).trans (hl x)
  · rintro ⟨f,hf,rfl⟩
    refine ⟨(forced_mark N hf _ _).mpr ReflTransGen.refl,fun i => forced_mark N hf _ _,
      fun u hu hv => ⟨f u,hf.2 u hu,?_⟩⟩
    rw [forced_mark N hf,forced_mark N hf,climbs N hu hv]

theorem separate_witnesses {p q : V} {f : V → V} (hf : Chooses N f)
    (hpq : ¬ ReflTransGen N.link p q) (hqp : ¬ ReflTransGen N.link q p) :
    N.witness q ∉ cladeOf N f p := by
  intro h
  rcases sole_intersection N f (N.forced q) hf h with h₁|h₂
  · exact hpq (selected_path N hf h₁)
  · exact hqp (selected_path N hf h₂.2)

theorem choice_unique (hN : Incomparable N) (f g : V → V) (hf : Chooses N f)
    (hg : Chooses N g) (he : familyOf N f = familyOf N g) : f = g := by
  funext v
  by_cases hv : v = N.root
  · rw [hv,hf.1,hg.1]
  by_contra hp
  have hfg := hN v _ _ (hf.2 _ hv) (hg.2 _ hv) hp
  have hgf := hN v _ _ (hg.2 _ hv) (hf.2 _ hv) (Ne.symm hp)
  have other : cladeOf N f (f v) ∈ familyOf N g := by
    rw [← he]
    exact ⟨f v,rfl⟩
  obtain ⟨w,hw⟩ := other
  have hvw : N.witness v ∈ cladeOf N g w := by
    rw [hw]
    have h : ReflTransGen (kept N f) (f v) v := .single ⟨hv,rfl⟩
    exact h.trans (sole_path N hf (N.forced v))
  have hfw : N.witness (f v) ∈ cladeOf N g w := by
    rw [hw]
    exact sole_path N hf (N.forced _)
  have hno : ¬ ReflTransGen (kept N g) (g v) w := by
    intro h
    exact separate_witnesses N hg hgf hfg (h.trans hfw)
  have hpv : ReflTransGen (kept N g) (g v) v := .single ⟨hv,rfl⟩
  rcases sole_intersection N g (N.forced v) hg hvw with reach|below
  · have hne : v ≠ w := fun eq => hno (eq ▸ hpv)
    have hit : N.witness (g v) ∈ cladeOf N g w :=
      ((climbs N hv hne).mp reach).trans (sole_path N hg (N.forced _))
    rw [hw] at hit
    exact separate_witnesses N hf hfg hgf hit
  · exact hno (hpv.trans below.2)

theorem temporal_incomparable (age : V → ℕ) (hybrid : V → Prop)
    (tree : ∀ u v, N.link u v → ¬ hybrid v → age u < age v)
    (net : ∀ u v, N.link u v → hybrid v → age u = age v ∧ ¬ hybrid u)
    (parents : ∀ v p q, N.link p v → N.link q v → p ≠ q → hybrid v) :
    Incomparable N := by
  have monotone (u w : V) (hw : ReflTransGen N.link u w) : age u ≤ age w := by
    induction hw with
    | refl => exact le_rfl
    | @tail x y _ h ih =>
      refine ih.trans ?_
      by_cases hy : hybrid y
      · exact (net x y h hy).1.le
      · exact (tree x y h hy).le
  intro v p q hp hq hpq h
  have hv := parents _ _ _ hp hq hpq
  obtain ⟨w,hw,he⟩ := h.cases_tail.resolve_left (Ne.symm hpq)
  have hlt := lt_of_le_of_lt (monotone _ _ hw) (tree _ _ he (net _ _ hq hv).2)
  exact hlt.ne ((net _ _ hp hv).1.trans (net _ _ hq hv).1.symm)

end SoftwiredCounting
