module

public import SwitchingPruning.BranchDefs
public import SwitchingPruning.Avoidance

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

theorem walk_order {V : Type*} {N : RankedNetwork V} {u v : V} (h : Walk N.arc u v) :
    N.rank u ≤ N.rank v ∧ (N.rank v ≤ N.rank u → u = v) := by
  induction h with
  | nil => exact ⟨le_rfl, fun _ => rfl⟩
  | cons he _ ih =>
    have hlt := lt_of_lt_of_le (N.increases _ _ he) ih.1
    exact ⟨hlt.le, fun hle => (not_lt_of_ge hle hlt).elim⟩

theorem arc_nonroot {V : Type*} {N : RankedNetwork V} {u v : V} (h : N.arc u v) :
    v ≠ N.root := by
  intro he
  have := N.increases _ _ h
  rw [he, N.root_rank] at this
  exact Nat.not_lt_zero _ this

theorem respecting_switching {V : Type*} (N : RankedNetwork V) (D : V → V → Prop)
    (hD : ∀ u v, D u v → N.arc u v) : ∃ p : Switching N, Respects p D := by
  classical
  have pred : ∀ v, v ≠ N.root → Walk D N.root v →
      ∃ u, D u v ∧ Walk D N.root u := by
    intro v hv hp
    obtain ⟨u, hw, he⟩ := hp.last hv.symm
    exact ⟨u, he, hw⟩
  let par : V → V := fun v =>
    if h : v = N.root then N.root
    else if hp : Walk D N.root v then (pred v h hp).choose
    else (N.parent_exists v h).choose
  have respects : ∀ v, v ≠ N.root → Walk D N.root v →
      D (par v) v ∧ Walk D N.root (par v) := by
    intro v hv hp
    simpa only [par, dite_eq_right hv, dite_eq_left hp] using (pred v hv hp).choose_spec
  have valid : ∀ v, v ≠ N.root → N.arc (par v) v := by
    intro v hv
    by_cases hp : Walk D N.root v
    · exact hD _ _ (respects v hv hp).1
    simpa only [par, dite_eq_right hv, dite_eq_right hp] using (N.parent_exists v hv).choose_spec
  exact ⟨⟨par, valid⟩, respects⟩

theorem respecting_active {V : Type*} {N : RankedNetwork V} (L : Set V)
    (D : V → V → Prop) (hL : Reaches N L D) (p : Switching N) (hp : Respects p D)
    (u v : V) (h : Active p L u v) : D u v := by
  have back : ∀ a b, Walk p.arc a b → Walk D N.root b → Walk D N.root a := by
    intro a b hab
    induction hab with
    | nil => exact id
    | cons he _ ih =>
      intro hw
      exact he.2 ▸ (hp _ he.1 (ih hw)).2
  obtain ⟨he, l, hl, hw⟩ := h
  exact he.2 ▸ (hp v he.1 (back v l hw (hL l hl))).1

theorem active_implies_reaches {V : Type*} {N : RankedNetwork V} (L : Set V)
    (D : V → V → Prop) (p : Switching N)
    (h : ∀ u v, Active p L u v → D u v) : Reaches N L D := by
  have suffix : ∀ a b, Walk p.arc a b → b ∈ L → Walk D a b := by
    intro a b hw
    induction hw with
    | nil => intro _; exact .nil _
    | cons he ht ih =>
      intro hl
      exact .cons (h _ _ ⟨he, _, hl, ht⟩) (ih hl)
  exact fun l hl => suffix _ _ (switching_root_walk p l) hl

theorem allowed_iff {V : Type*} (N : RankedNetwork V) (L : Set V)
    (D : V → V → Prop) (hD : ∀ u v, D u v → N.arc u v) :
    Reaches N L D ↔ ∃ p : Switching N, ∀ u v, Active p L u v → D u v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := respecting_switching N D hD
    exact ⟨p, respecting_active L D h p hp⟩
  · rintro ⟨p, hp⟩
    exact active_implies_reaches L D p hp

theorem active_extension {V : Type*} {N : RankedNetwork V} {L : Set V}
    {D : V → V → Prop} (hD : ∀ u v, D u v → N.arc u v)
    {u v : V} (hu : Walk D N.root u) (he : D u v)
    (p : Switching N) (hp : Respects p D) (hv : Live p.arc L v) :
    ∃ q : Switching N, Respects q D ∧ Active q L u v := by
  classical
  let par : V → V := fun z => if z = v then u else p.parent z
  have valid : ∀ z, z ≠ N.root → N.arc (par z) z := by
    intro z hz
    by_cases h : z = v
    · subst z
      simpa [par] using hD _ _ he
    simpa [par, h] using p.valid z hz
  let q : Switching N := ⟨par, valid⟩
  have hq : Respects q D := by
    intro z hz hw
    by_cases h : z = v
    · subst z
      simpa [q, par] using And.intro he hu
    simpa [q, par, h] using hp z hz hw
  have preserve : ∀ a b, Walk p.arc a b → N.rank v ≤ N.rank a → Walk q.arc a b := by
    intro a b hab
    induction hab with
    | nil => intro _; exact .nil _
    | @cons a b c e _ ih =>
      intro ha
      have hb := lt_of_le_of_lt ha (N.increases a b (switching_arc_subgraph p e))
      have hne : b ≠ v := fun h => hb.ne (congrArg N.rank h.symm)
      exact .cons ⟨e.1, by simpa [q, par, hne] using e.2⟩ (ih hb.le)
  obtain ⟨l, hl, hw⟩ := hv
  exact ⟨q, hq, ⟨arc_nonroot (hD u v he), by simp [q, par]⟩, l, hl, preserve _ _ hw le_rfl⟩

theorem active_possible {V : Type*} {N : RankedNetwork V} {L : Set V}
    {D : V → V → Prop} (hD : ∀ u v, D u v → N.arc u v)
    {u v : V} (hu : Walk D N.root u) (he : D u v)
    (hv : Live D L v) : ∃ p : Switching N, Respects p D ∧ Active p L u v := by
  have live : ∀ a b, Walk D a b → Walk D N.root a → b ∈ L →
      ∃ p : Switching N, Respects p D ∧ Live p.arc L a := by
    intro a b hw
    induction hw with
    | nil a =>
      intro _ hl
      obtain ⟨p, hp⟩ := respecting_switching N D hD
      exact ⟨p, hp, a, hl, .nil _⟩
    | cons e _ ih =>
      intro ha hl
      obtain ⟨p, hp, hv⟩ := ih (ha.trans (.cons e (.nil _))) hl
      obtain ⟨q, hq, hqv, l, hl', hw'⟩ := active_extension hD ha e p hp hv
      exact ⟨q, hq, l, hl', .cons hqv hw'⟩
  obtain ⟨l, hl, hw⟩ := hv
  obtain ⟨p, hp, hv'⟩ := live v l hw (hu.trans (.cons he (.nil _))) hl
  exact active_extension hD hu he p hp hv'

end

end SwitchingPruning
