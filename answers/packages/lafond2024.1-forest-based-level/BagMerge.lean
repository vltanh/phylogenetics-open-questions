import Std

/-! The join of two subproblems at a common bag. A table entry stores the
color and the two partial degrees on the bag. Forgotten vertices already
satisfy their full degree requirements. -/
namespace BagMerge

variable {V C : Type}

structure Piece (V : Type) where
  seen : V → Prop
  arcs : List (V × V)
  endpoints : ∀ e, e ∈ arcs → seen e.1 ∧ seen e.2

def Piece.join (a b : Piece V) : Piece V where
  seen v := a.seen v ∨ b.seen v
  arcs := a.arcs ++ b.arcs
  endpoints e h := by
    cases List.mem_append.mp h with
    | inl ha => exact ⟨Or.inl (a.endpoints e ha).1, Or.inl (a.endpoints e ha).2⟩
    | inr hb => exact ⟨Or.inr (b.endpoints e hb).1, Or.inr (b.endpoints e hb).2⟩

section Counts
variable [DecidableEq V] [DecidableEq C]

/-- Count monochromatic arcs at the specified end (source or target). -/
def degree (p : Piece V) (endOf : V × V → V) (c : V → C) (v : V) : Nat :=
  p.arcs.countP (fun e => decide (c e.1 = c e.2 ∧ endOf e = v))

theorem degree_join (a b : Piece V) (endOf : V × V → V) (c : V → C) (v : V) :
    degree (a.join b) endOf c v = degree a endOf c v + degree b endOf c v := by
  simp [degree, Piece.join, List.countP_append]

theorem degree_agrees {p : Piece V} {c d : V → C}
    (h : ∀ v, p.seen v → c v = d v) (endOf : V × V → V) (v : V) :
    degree p endOf c v = degree p endOf d v := by
  unfold degree
  apply List.countP_congr
  intro e he
  rcases p.endpoints e he with ⟨hu, hw⟩
  simp only [h _ hu, h _ hw]

theorem degree_zero {p : Piece V} {v} (h : ¬p.seen v)
    (endOf : V × V → V) (which : ∀ e, endOf e = e.1 ∨ endOf e = e.2)
    (c : V → C) : degree p endOf c v = 0 := by
  unfold degree
  apply List.countP_eq_zero.mpr
  intro e he
  simp only [decide_eq_true_eq]
  rintro ⟨_, hv⟩
  apply h
  rw [← hv]
  rcases which e with ha | hb
  · exact ha ▸ (p.endpoints e he).1
  · exact hb ▸ (p.endpoints e he).2

/-- The two coordinates are the incoming and outgoing monochromatic degree. -/
def counts (p : Piece V) (c : V → C) (v : V) : Nat × Nat :=
  (degree p Prod.snd c v, degree p Prod.fst c v)

def plus (x y : Nat × Nat) : Nat × Nat := (x.1 + y.1, x.2 + y.2)

theorem counts_join (a b : Piece V) (c : V → C) (v : V) :
    counts (a.join b) c v = plus (counts a c v) (counts b c v) := by
  simp only [counts, plus, degree_join]

theorem counts_agrees {p : Piece V} {c d : V → C}
    (h : ∀ v, p.seen v → c v = d v) (v : V) : counts p c v = counts p d v := by
  simp only [counts, degree_agrees h]

theorem counts_zero {p : Piece V} {v} (h : ¬p.seen v) (c : V → C) :
    counts p c v = (0,0) := by
  unfold counts
  rw [degree_zero h Prod.snd (fun _ => Or.inr rfl), degree_zero h Prod.fst (fun _ => Or.inl rfl)]

def Partial (d : Nat × Nat) : Prop := d.1 ≤ 1 ∧ d.2 ≤ 1
def Final (needs : V → Nat) (v : V) (d : Nat × Nat) : Prop := d.1 ≤ 1 ∧ d.2 = needs v

def Entry (p : Piece V) (bag : V → Prop) (needs : V → Nat)
    (boundary : V → C) (d : V → Nat × Nat) : Prop :=
  ∃ c, (∀ v, bag v → c v = boundary v) ∧
    (∀ v, bag v → counts p c v = d v) ∧ (∀ v, bag v → Partial (d v)) ∧
    (∀ v, p.seen v → ¬bag v → Final needs v (counts p c v))

/-- This equality is the DP join rule, in both directions. Boundary colors
agree; degree contributions add. Each interior vertex belongs to one child. -/
theorem entry_join {a b : Piece V} {bag : V → Prop} {needs : V → Nat}
    {boundary : V → C} {d : V → Nat × Nat}
    (inside : ∀ v, bag v → a.seen v ∧ b.seen v)
    (overlap : ∀ v, a.seen v → b.seen v → bag v) :
    Entry (a.join b) bag needs boundary d ↔
      (∀ v, bag v → Partial (d v)) ∧
      ∃ da db, Entry a bag needs boundary da ∧ Entry b bag needs boundary db ∧
        ∀ v, bag v → plus (da v) (db v) = d v := by
  constructor
  · rintro ⟨c, values, sums, bounds, finished⟩
    have eqs : ∀ v, bag v → plus (counts a c v) (counts b c v) = d v :=
      fun v hv => (counts_join a b c v).symm.trans (sums v hv)
    have both : ∀ v, bag v → Partial (counts a c v) ∧ Partial (counts b c v) := by
      intro v hv
      have bnd := bounds v hv
      rw [← eqs v hv] at bnd
      simp only [Partial, plus] at bnd ⊢
      omega
    refine ⟨bounds, counts a c, counts b c, ⟨c, values, fun _ _ => rfl,
      fun v hv => (both v hv).1, ?_⟩, ⟨c, values, fun _ _ => rfl,
      fun v hv => (both v hv).2, ?_⟩, eqs⟩
    · intro v ha hout
      have z := counts_zero (fun hb => hout (overlap v ha hb)) c
      have f := finished v (Or.inl ha) hout
      simpa [counts_join, z, plus] using f
    · intro v hb hout
      have z := counts_zero (fun ha => hout (overlap v ha hb)) c
      have f := finished v (Or.inr hb) hout
      simpa [counts_join, z, plus] using f
  · rintro ⟨bounds, da, db, ⟨ca, va, sa, _, fa⟩, ⟨cb, vb, sb, _, fb⟩, sums⟩
    classical
    let c := fun v => if a.seen v then ca v else cb v
    have onA : ∀ v, a.seen v → c v = ca v := fun v hv => by simp [c, hv]
    have onB : ∀ v, b.seen v → c v = cb v := by
      intro v hb
      by_cases ha : a.seen v
      · have inBag := overlap v ha hb
        simpa [c, ha] using (va v inBag).trans (vb v inBag).symm
      · simp [c, ha]
    have degrees : ∀ v, counts (a.join b) c v = plus (counts a ca v) (counts b cb v) := by
      intro v
      rw [counts_join, counts_agrees onA, counts_agrees onB]
    refine ⟨c, fun v hv => (onA v (inside v hv).1).trans (va v hv), ?_, bounds, ?_⟩
    · intro v hv
      rw [degrees, sa v hv, sb v hv, sums v hv]
    · intro v seen hout
      rcases seen with ha | hb
      · have z := counts_zero (fun hb => hout (overlap v ha hb)) cb
        simpa [degrees, z, plus] using fa v ha hout
      · have z := counts_zero (fun ha => hout (overlap v ha hb)) ca
        simpa [degrees, z, plus] using fb v hb hout

/-- On a single bag containing exactly the piece's vertices, comparing its
fixed endpoint colors determines all degree bits. -/
theorem entry_single {p : Piece V} {bag : V → Prop} {needs : V → Nat}
    {boundary : V → C} {d : V → Nat × Nat} (h : ∀ v, p.seen v ↔ bag v) :
    Entry p bag needs boundary d ↔
      ∀ v, bag v → counts p boundary v = d v ∧ Partial (d v) := by
  constructor
  · rintro ⟨c, vals, sums, bounds, _⟩ v hv
    have eqs := counts_agrees (p := p) (fun w hw => vals w ((h w).mp hw)) v
    exact ⟨eqs.symm.trans (sums v hv), bounds v hv⟩
  · intro hs
    exact ⟨boundary, fun _ _ => rfl, fun v hv => (hs v hv).1,
      fun v hv => (hs v hv).2, fun v hv hn => False.elim (hn ((h v).mp hv))⟩

/-- Sending a child message forgets interior vertices only after their
outgoing count is complete. The rest of the table projects exactly. -/
theorem entry_forget {p : Piece V} {small big : V → Prop} {needs : V → Nat}
    {boundary : V → C} {d : V → Nat × Nat}
    (sub : ∀ v, small v → big v) (known : ∀ v, big v → p.seen v)
    (limit : ∀ v, needs v ≤ 1) :
    Entry p small needs boundary d ↔
      ∃ colors e, Entry p big needs colors e ∧
        (∀ v, small v → colors v = boundary v ∧ e v = d v) ∧
        (∀ v, big v → ¬small v → Final needs v (e v)) := by
  constructor
  · rintro ⟨c, vals, sums, bounds, final⟩
    refine ⟨c, counts p c, ⟨c, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩,
      fun v hv => ⟨vals v hv, sums v hv⟩, fun v hb hs => final v (known v hb) hs⟩
    · intro v hb
      by_cases hs : small v
      · rw [sums v hs]
        exact bounds v hs
      · have ok := final v (known v hb) hs
        exact ⟨ok.1, ok.2 ▸ limit v⟩
    · exact fun v seen hn => final v seen (fun hs => hn (sub v hs))
  · rintro ⟨colors, e, ⟨c, vals, sums, bounds, final⟩, same, done⟩
    refine ⟨c, fun v hv => (vals v (sub v hv)).trans (same v hv).1,
      fun v hv => (sums v (sub v hv)).trans (same v hv).2, ?_, ?_⟩
    · intro v hs
      rw [← (same v hs).2]
      exact bounds v (sub v hs)
    · intro v seen hn
      by_cases hb : big v
      · rw [sums v hb]
        exact done v hb hn
      · exact final v seen hb

/-- Add fresh bag vertices with no arcs to a projected child message. -/
def Piece.pad (p : Piece V) (bag : V → Prop) : Piece V where
  seen v := p.seen v ∨ bag v
  arcs := p.arcs
  endpoints e h := ⟨Or.inl (p.endpoints e h).1, Or.inl (p.endpoints e h).2⟩

theorem entry_pad {p : Piece V} {bag : V → Prop} {needs : V → Nat}
    {boundary : V → C} {d : V → Nat × Nat} :
    Entry (p.pad bag) bag needs boundary d ↔
      Entry p (fun v => bag v ∧ p.seen v) needs boundary d ∧
      ∀ v, bag v → ¬p.seen v → d v = (0,0) := by
  constructor
  · rintro ⟨c, vals, sums, bounds, done⟩
    refine ⟨⟨c, fun v h => vals v h.1, fun v h => sums v h.1, fun v h => bounds v h.1,
      fun v hp hn => done v (Or.inl hp) (fun hb => hn ⟨hb, hp⟩)⟩, ?_⟩
    intro v hb hn
    exact (sums v hb).symm.trans (counts_zero hn c)
  · rintro ⟨⟨c, vals, sums, bounds, done⟩, new⟩
    classical
    let c' := fun v => if p.seen v then c v else boundary v
    have eqs : ∀ v, counts (p.pad bag) c' v = counts p c v :=
      fun v => counts_agrees (p := p) (fun x hx => by simp [c', hx]) v
    refine ⟨c', ?_, ?_, ?_, ?_⟩
    · intro v hb
      by_cases hp : p.seen v
      · simpa [c', hp] using vals v ⟨hb, hp⟩
      · simp [c', hp]
    · intro v hb
      rw [eqs]
      by_cases hp : p.seen v
      · exact sums v ⟨hb, hp⟩
      · exact (counts_zero hp c).trans (new v hb hp).symm
    · intro v hb
      by_cases hp : p.seen v
      · exact bounds v ⟨hb, hp⟩
      · rw [new v hb hp]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · intro v seen hn
      rw [eqs]
      exact done v (seen.resolve_right hn) (fun h => hn h.1)

/-- At the final empty bag the table is nonempty exactly when a complete
coloring with the required degrees exists. -/
theorem entry_root {p : Piece V} {needs : V → Nat} {boundary : V → C}
    {d : V → Nat × Nat} :
    Entry p (fun _ => False) needs boundary d ↔
    ∃ c : V → C, ∀ v, p.seen v → Final needs v (counts p c v) := by
  constructor
  · rintro ⟨c, _, _, _, done⟩
    exact ⟨c, fun v hv => done v hv id⟩
  · rintro ⟨c, done⟩
    exact ⟨c, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim,
      fun v hv _ => done v hv⟩

end Counts
end BagMerge
