module

public import QuartetOracle.Shortcuts

@[expose] public section

namespace QuartetOracle

variable {V W : Type} {E : Graph V} {F : Graph W} {p : Bool → V} {q : Bool → W}
  {P : Sum V W → Prop} {a : V} {b : W}

private theorem first_port (h : Reach (seam E F p q) P (.inl a) (.inr b)) :
    ∃ i, Reach E (fun x => P (.inl x)) a (p i) := by
  let T := Reach E (fun x => P (.inl x)) a
  let S : Sum V W → Prop := Sum.elim (fun u => T u ∨ ∃ i, T (p i)) (fun _ => ∃ i, T (p i))
  suffices ∀ x, Reach (seam E F p q) P (.inl a) x → S x from this _ h
  intro x hx
  induction hx with
  | refl ha => exact .inl (.refl ha)
  | @tail y z _ e hz ih =>
    cases y <;> cases z
    · exact Or.imp (fun hv => Reach.tail hv e hz) id ih
    · obtain ⟨i, rfl, _⟩ := e
      exact Or.elim ih (fun hv => ⟨i, hv⟩) id
    · exact Or.inr ih
    · exact ih

private theorem last_port (h : Reach (seam E F p q) P (.inl a) (.inr b)) :
    ∃ i, P (.inl (p i)) ∧ Reach F (fun x => P (.inr x)) (q i) b := by
  let S : Sum V W → Prop := Sum.elim (fun _ => True)
    (fun u => ∃ i, P (.inl (p i)) ∧ Reach F (fun x => P (.inr x)) (q i) u)
  suffices ∀ x, Reach (seam E F p q) P (.inl a) x → S x from this _ h
  intro x hx
  induction hx with
  | refl _ => trivial
  | @tail y z h e hz ih =>
    cases y <;> cases z
    · trivial
    · obtain ⟨i, rfl, rfl⟩ := e
      exact ⟨i, h.finish, .refl hz⟩
    · trivial
    · obtain ⟨i, hi, p⟩ := ih
      exact ⟨i, hi, .tail p e hz⟩

private theorem lift_cross {i : Bool} (ha : Reach E (fun x => P (.inl x)) a (p i))
    (hb : Reach F (fun x => P (.inr x)) (q i) b) :
    Reach (seam E F p q) P (.inl a) (.inr b) := by
  have h₁ : Reach (seam E F p q) P (.inl a) (.inl (p i)) :=
    ha.map Sum.inl P (fun _ h => h) (fun _ _ e => e)
  have h₂ : Reach (seam E F p q) P (.inr (q i)) (.inr b) :=
    hb.map Sum.inr P (fun _ h => h) (fun _ _ e => e)
  have e : seam E F p q (.inl (p i)) (.inr (q i)) := ⟨i, rfl, rfl⟩
  exact (h₁.tail e hb.start).trans h₂

private theorem other {i j : Bool} (h : i ≠ j) : i = !j := by
  cases i <;> cases j <;> simp_all

theorem one_inside (E : Graph V) (F : Graph W) (p : Bool → V) (q : Bool → W)
    (hF : Connected F) (a b c : V) (d : W) :
    Quartet (seam E F p q) (.inl a) (.inl b) (.inl c) (.inr d) ↔
      ∃ i, Quartet E a b c (p i) := by
  constructor
  · rintro ⟨P, h, k⟩
    obtain ⟨i, r⟩ := first_port k
    refine ⟨i, fun x => P (.inl x), erase_shortcuts (project_walk h) ?_, r⟩
    intro u v hu hv
    exact (other (j := i) (fun e => r.finish (e ▸ hu))).trans
      (other (j := i) (fun e => r.finish (e ▸ hv))).symm
  · rintro ⟨i, R, h, k⟩
    let P : Sum V W → Prop := Sum.elim R (fun _ => False)
    refine ⟨P, h.map Sum.inl P (fun _ h => h) (fun _ _ e => e), ?_⟩
    exact lift_cross k ((hF (q i) d).mono (fun _ _ => not_false))

theorem one_hub (E : Graph V) (F : Graph W) (p : Bool → V) (q : Bool → W)
    (hF : Connected F) (a b c : V) (d : W) :
    Quartet (seam E F p q) (.inl a) (.inl b) (.inl c) (.inr d) ↔
      Quartet (hub E p) (.inl a) (.inl b) (.inl c) (.inr ()) := by
  have hc : Connected (fun _ _ : Unit => False) := by
    intro x y
    cases x
    cases y
    exact .refl trivial
  exact (one_inside E F p q hF a b c d).trans
    (one_inside E _ p (fun _ => ()) hc a b c ()).symm

theorem same_side (E : Graph V) (F : Graph W) (p : Bool → V) (q : Bool → W)
    (hE : Connected E) (hF : Connected F) (a b : V) (c d : W) :
    Quartet (seam E F p q) (.inl a) (.inl b) (.inr c) (.inr d) := by
  let P : Sum V W → Prop := Sum.elim (fun _ => True) (fun _ => False)
  exact ⟨P, (hE a b).map Sum.inl P (fun _ _ => trivial) (fun _ _ e => e),
    (hF c d).map Sum.inr (fun x => ¬P x) (fun _ _ => not_false) (fun _ _ e => e)⟩

theorem crossing (E : Graph V) (F : Graph W) (p : Bool → V) (q : Bool → W)
    (a b : V) (c d : W) :
    Quartet (seam E F p q) (.inl a) (.inr c) (.inl b) (.inr d) ↔
      ∃ i, Quartet E a (p i) b (p (!i)) ∧ Quartet F (q i) c (q (!i)) d := by
  constructor
  · rintro ⟨P, h, k⟩
    obtain ⟨i, ai⟩ := first_port h
    obtain ⟨j, bj⟩ := first_port k
    obtain ⟨u, hu, uc⟩ := last_port h
    obtain ⟨v, hv, vd⟩ := last_port k
    have ji : j = !i := other (fun e => bj.finish (e.symm ▸ ai.finish))
    have vi : v = !i := other (fun e => hv (e.symm ▸ ai.finish))
    have uj : u = !j := other (fun e => bj.finish (e ▸ hu))
    subst j v u
    rw [Bool.not_not] at uc
    exact ⟨i, ⟨fun x => P (.inl x), ai, bj⟩, ⟨fun x => P (.inr x), uc, vd⟩⟩
  · rintro ⟨i, ⟨R, h, k⟩, S, h', k'⟩
    exact ⟨Sum.elim R S, lift_cross h h', lift_cross k k'⟩

theorem double_marks (E : Graph V) (p : Bool → V) (a b : V) (i : Bool) :
    Quartet (doubled E p) (.inl a) (.inr i) (.inl b) (.inr (!i)) ↔
      Quartet E a (p i) b (p (!i)) := by
  rw [doubled, crossing]
  constructor
  · rintro ⟨j, h, P, r, s⟩
    have ji : j = i := by
      by_contra ne
      exact s.finish ((other ne) ▸ (show P j from r.start))
    exact ji ▸ h
  · intro h
    refine ⟨i, h, fun x => x = i, .refl rfl, .refl ?_⟩
    exact Bool.not_ne_self _

theorem join_link (A B : Segment) :
    (A.join B).link = product A.link B.link := by
  funext x y
  exact propext (crossing A.E B.E A.r B.l (A.l x) (A.l (!x)) (B.r y) (B.r (!y)))

theorem path_product (A : Segment) (segments : List Segment) :
    (segments.foldl Segment.join A).link =
      (segments.map Segment.link).foldl product A.link := by
  induction segments generalizing A with
  | nil => rfl
  | cons B segments ih =>
    simp only [List.map_cons, List.foldl_cons, ih, join_link]

theorem product_assoc (A B C : Transfer) :
    product (product A B) C = product A (product B C) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨i, ⟨j, a, b⟩, c⟩
    exact ⟨j, a, i, b, c⟩
  · rintro ⟨j, a, i, b, c⟩
    exact ⟨i, ⟨j, a, b⟩, c⟩

end QuartetOracle
