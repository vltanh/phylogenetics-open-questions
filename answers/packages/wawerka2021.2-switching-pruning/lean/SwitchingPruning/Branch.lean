module

public import SwitchingPruning.Allowed

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

theorem keep_iff {V : Type*} (N : RankedNetwork V) (L : Set V) (u v : V) :
    Reaches N L (Keep N u v) ↔ ∃ p : Switching N, ¬Other p L u v := by
  rw [allowed_iff N L _ (fun _ _ h => h.1)]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    rintro ⟨w, hw, he⟩
    exact hw ((hp _ _ he).2 rfl)
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    intro a b he
    refine ⟨switching_arc_subgraph p he.1, ?_⟩
    rintro rfl
    exact Classical.byContradiction fun hne => hp ⟨b, hne, he⟩

theorem keep_prefix {V : Type*} (N : RankedNetwork V) (u v : V) :
    Walk (Keep N u v) N.root u := by
  obtain ⟨p, _⟩ := respecting_switching N N.arc (fun _ _ he => he)
  have keep : ∀ a b, Walk N.arc a b → b = u → Walk (Keep N u v) a b := by
    intro a b h
    induction h with
    | nil => intro _; exact .nil _
    | @cons a b c he ht ih =>
      intro hc
      subst c
      have hlt := lt_of_lt_of_le (N.increases _ _ he) (walk_order ht).1
      exact .cons ⟨he, fun h => (hlt.ne (congrArg N.rank h)).elim⟩ (ih rfl)
  exact keep _ _ ((switching_root_walk p u).mono fun _ _ h => switching_arc_subgraph p h) rfl

theorem keep_suffix {V : Type*} {N : RankedNetwork V} {L : Set V} {u v : V}
    (he : N.arc u v) (hv : Live N.arc L v) : Live (Keep N u v) L v := by
  have suffix : ∀ a b, Walk N.arc a b → N.rank u < N.rank a → Walk (Keep N u v) a b := by
    intro a b h
    induction h with
    | nil => intro _; exact .nil _
    | cons h _ ih =>
      intro hlt
      exact .cons ⟨h, fun heq => (hlt.ne (congrArg N.rank heq.symm)).elim⟩
        (ih (lt_trans hlt (N.increases _ _ h)))
  obtain ⟨l, hl, hw⟩ := hv
  exact ⟨l, hl, suffix _ _ hw (N.increases _ _ he)⟩

theorem unary_iff {V : Type*} {N : RankedNetwork V} {L : Set V} {u v : V}
    (he : N.arc u v) (hv : Live N.arc L v) :
    Reaches N L (Keep N u v) ↔
      ∃ p : Switching N, Active p L u v ∧ ¬Other p L u v := by
  constructor
  · intro h
    obtain ⟨p, hp, ha⟩ := active_possible (N := N) (D := Keep N u v) (fun _ _ e => e.1)
      (keep_prefix N u v) (show Keep N u v u v from ⟨he, fun _ => rfl⟩) (keep_suffix he hv)
    refine ⟨p, ha, ?_⟩
    rintro ⟨w, hw, hw'⟩
    exact hw ((respecting_active L _ h p hp u w hw').2 rfl)
  · rintro ⟨p, _, h⟩
    exact (keep_iff N L u v).mpr ⟨p, h⟩

theorem flag_le_charge {V : Type*} {N : RankedNetwork V} (L : Set V)
    (p : Switching N) (u v : V) : flag N L u v ≤ charge p L u v := by
  unfold flag charge bit
  split
  next h =>
    have ho : Other p L u v := Classical.byContradiction fun h' => h ((keep_iff N L u v).mpr ⟨p, h'⟩)
    simp [ho]
  next => exact Nat.zero_le _

theorem flag_sharp {V : Type*} {N : RankedNetwork V} {L : Set V} {u v : V}
    (he : N.arc u v) (hv : Live N.arc L v) :
    IsLeast {k | ∃ p : Switching N, Active p L u v ∧ charge p L u v = k}
      (flag N L u v) := by
  constructor
  · by_cases h : Reaches N L (Keep N u v)
    · obtain ⟨p, ha, ho⟩ := (unary_iff he hv).mp h
      exact ⟨p, ha, by simp [charge, flag, bit, h, ho]⟩
    obtain ⟨p, _⟩ := respecting_switching N N.arc (fun _ _ e => e)
    obtain ⟨q, _, hq⟩ := active_possible (N := N) (D := N.arc) (fun _ _ e => e)
      ((switching_root_walk p u).mono fun _ _ e => switching_arc_subgraph p e) he hv
    have ho : Other q L u v := Classical.byContradiction fun h' => h ((keep_iff N L u v).mpr ⟨q, h'⟩)
    exact ⟨q, hq, by simp [charge, flag, bit, h, ho]⟩
  · rintro k ⟨p, _, rfl⟩
    exact flag_le_charge L p u v

theorem retained_on_arc {V : Type*} {N : RankedNetwork V} {L : Set V} {u v : V}
    (hs : Sinks N L) (p : Switching N) (h : Active p L u v) :
    Retained p L u ↔ Other p L u v := by
  constructor
  · rintro (hl | ⟨w, hw, ho⟩)
    · exact (hs u hl v (switching_arc_subgraph p h.1)).elim
    by_cases hv : w = v
    · exact hv ▸ ho
    exact ⟨w, hv, hw⟩
  exact fun ho => Or.inr ⟨v, h, ho⟩

theorem sibling_flag {V : Type*} {N : RankedNetwork V} {L : Set V} {u v w : V}
    (hw : N.arc u w) (hne : w ≠ v)
    (hb : ∀ x, N.arc u x → x = v ∨ x = w) :
    flag N L u v = 1 ↔
      (∀ a, N.arc a w → a = u) ∧ ∀ p : Switching N, Live p.arc L w := by
  have forced : flag N L u v = 1 ↔ ∀ p : Switching N, Active p L u w := by
    simp only [flag, bit, keep_iff, not_exists, not_not, ite_eq_left_iff, zero_ne_one,
      imp_false]
    constructor
    · intro hall p
      obtain ⟨x, hx, he⟩ := hall p
      obtain rfl | rfl := hb x (switching_arc_subgraph p he.1)
      · exact (hx rfl).elim
      exact he
    exact fun hall p => ⟨w, hne, hall p⟩
  rw [forced]
  constructor
  · intro h
    refine ⟨?_, fun p => (h p).2⟩
    intro a e
    classical
    obtain ⟨p, _⟩ := respecting_switching N N.arc (fun _ _ h => h)
    let q : Switching N := ⟨fun x => if x = w then a else p.parent x, by
      intro x hx
      by_cases he : x = w
      · subst x
        simpa using e
      simpa [he] using p.valid x hx⟩
    simpa [q] using (h q).1.2
  rintro ⟨hp, hl⟩ p
  exact ⟨⟨arc_nonroot hw, hp _ (p.valid w (arc_nonroot hw))⟩, hl p⟩

theorem tree_child_live {V : Type*} {N : RankedNetwork V} {L : Set V}
    (n : ℕ) (hn : ∀ u, N.rank u ≤ n)
    (hc : ∀ u, u ∉ L → ∃ v, N.arc u v ∧ ∀ a, N.arc a v → a = u)
    (p : Switching N) (u : V) : Live p.arc L u := by
  have h : ∀ k, ∀ u, n - N.rank u = k → Live p.arc L u := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hu
      by_cases hl : u ∈ L
      · exact ⟨u, hl, .nil _⟩
      obtain ⟨v, he, hp⟩ := hc u hl
      have hv : n - N.rank v < k := by
        have := N.increases u v he
        have := hn v
        omega
      obtain ⟨l, hL, hw⟩ := ih (n - N.rank v) hv v rfl
      exact ⟨l, hL, .cons ⟨arc_nonroot he, hp _ (p.valid v (arc_nonroot he))⟩ hw⟩
  exact h _ _ rfl

theorem reaches_taxon {V : Type*} {N : RankedNetwork V} {L : Set V}
    (n : ℕ) (hn : ∀ u, N.rank u ≤ n) (hL : ∀ u, u ∉ L → ∃ v, N.arc u v)
    (u : V) : Live N.arc L u := by
  have h : ∀ k, ∀ u, n - N.rank u = k → Live N.arc L u := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hu
      by_cases h : u ∈ L
      · exact ⟨u, h, .nil _⟩
      obtain ⟨v, he⟩ := hL u h
      have hv : n - N.rank v < k := by
        have := N.increases u v he
        have := hn v
        omega
      obtain ⟨l, hl, hw⟩ := ih (n - N.rank v) hv v rfl
      exact ⟨l, hl, .cons he hw⟩
  exact h _ _ rfl

theorem removal_iff {V : Type*} {N : RankedNetwork V} {L : Set V}
    (n : ℕ) (hn : ∀ u, N.rank u ≤ n) (hL : ∀ u, u ∉ L → ∃ v, N.arc u v)
    (hs : Sinks N L) (u : V) (hu : u ∉ L) :
    (∃ p : Switching N, ¬Retained p L u) ↔
      ∃ v, N.arc u v ∧ flag N L u v = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have e : ∃ v, N.arc u v ∧ ¬Other p L u v := by
      by_cases ha : ∃ v, Active p L u v
      · obtain ⟨v, hv⟩ := ha
        exact ⟨v, switching_arc_subgraph p hv.1, fun ho => hp (Or.inr ⟨v, hv, ho⟩)⟩
      obtain ⟨v, hv⟩ := hL u hu
      exact ⟨v, hv, fun ⟨w, _, hw⟩ => ha ⟨w, hw⟩⟩
    obtain ⟨v, hv, ho⟩ := e
    have hx := (keep_iff N L u v).mpr ⟨p, ho⟩
    exact ⟨v, hv, by simp [flag, bit, hx]⟩
  rintro ⟨v, h, h0⟩
  have hx : Reaches N L (Keep N u v) := by
    by_contra hf
    simp [flag, bit, hf] at h0
  obtain ⟨p, ha, ho⟩ := (unary_iff h (reaches_taxon n hn hL v)).mp hx
  exact ⟨p, mt (retained_on_arc hs p ha).mp ho⟩

theorem sibling_visibility {V : Type*} {N : RankedNetwork V} {L : Set V} {u v w : V}
    (hL : L.Nonempty) (hw : N.arc u w) (hne : w ≠ v)
    (hb : ∀ x, N.arc u x → x = v ∨ x = w) :
    flag N L u v = 1 ↔
      (∀ a, N.arc a w → a = u) ∧ ¬LeavesReachable N L {w} := by
  rw [sibling_flag hw hne hb, unavoidable_vertex_iff N L hL w]

end

end SwitchingPruning
