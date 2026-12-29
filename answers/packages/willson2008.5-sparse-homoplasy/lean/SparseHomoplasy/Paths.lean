module

public import SparseHomoplasy.Defs

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


abbrev Reach (N : Network m n) := ReflTransGen (fun a b => (a, b) ∈ N.arcs)

abbrev Line (N : Network m n) :=
  ReflTransGen (fun a b => (a, b) ∈ N.arcs ∧ (parents N b).card = 1)

@[simp] lemma mem_parents : p ∈ parents N v ↔ (p, v) ∈ N.arcs := by
  simp [parents]

@[simp] lemma mem_children :
    y ∈ normalChildren N x ↔ (x, y) ∈ N.arcs ∧ (parents N y).card = 1 := by
  simp [normalChildren]

@[simp] lemma mem_samples : x ∈ N.samples ↔ ∃ a, N.name a = x := by
  simp [Network.samples]

lemma source_active (N : Network m n) : N.root ∈ N.samples :=
  mem_samples.mpr ⟨N.rootName, rfl⟩

lemma normal_parent (h : (parents N x).card = 1)
    (hp : (p, x) ∈ N.arcs) (hq : (q, x) ∈ N.arcs) : p = q :=
  card_le_one.mp h.le p (mem_parents.mpr hp) q (mem_parents.mpr hq)

lemma parent_cases (h : (v, x) ∈ N.arcs) :
    (parents N x).card = 1 ∨ 2 ≤ (parents N x).card := by
  have hp := card_pos.mpr (show (parents N x).Nonempty from ⟨v, mem_parents.mpr h⟩)
  omega

lemma root_or_cases (c : Clock N t) (x : Fin n) :
    x = N.root ∨ (parents N x).card = 1 ∨ 2 ≤ (parents N x).card := by
  rw [← c.source x]
  omega

lemma no_root_edge (c : Clock N t) (p : Fin n) : (p, N.root) ∉ N.arcs := by
  intro hp
  have h := (c.source N.root).mpr rfl
  rcases parent_cases hp with h'|h' <;> omega

lemma parents_two (c : Clock N t) (h : 2 ≤ (parents N x).card) :
    ∃ p q, p ≠ q ∧ parents N x = {p, q} := by
  obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (parents N x).card)
  exact card_eq_two.mp (c.hybrid p x (mem_parents.mp hp) h).1

lemma via_parent (h : (parents N x).card = 1)
    (a : (p, x) ∈ N.arcs) (r : Reach N u x) : u = x ∨ Reach N u p := by
  rcases r.cases_tail with r|⟨z, r, hz⟩
  · exact .inl r.symm
  · rw [normal_parent h hz a] at r
    exact .inr r

lemma line_reach (h : Line N x y) : Reach N x y :=
  ReflTransGen.mono (fun _ _ hh => hh.1) _ _ h

lemma line_cut (h : Line N x y) (r : Reach N u y) :
    Reach N u x ∨ Line N x u ∧ Line N u y := by
  induction h with
  | refl => exact .inl r
  | @tail b d line step ih =>
    rcases via_parent step.2 step.1 r with rfl|r'
    · exact .inr ⟨line.tail step, .refl⟩
    rcases ih r' with l|⟨l, l'⟩
    · exact .inl l
    · exact .inr ⟨l, l'.tail step⟩

lemma line_path (h : Line N x y) :
    ∃ tail, NormalPath N x tail ∧ endpoint x tail = y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], ⟨trivial, by simp⟩, rfl⟩
  | @head a b step _ ih =>
    obtain ⟨tail, ⟨path, norm⟩, last⟩ := ih
    exact ⟨b :: tail, ⟨⟨step.1, path⟩, by simpa using And.intro step.2 norm⟩, last⟩

lemma path_line {ls : List (Fin n)} (h : NormalPath N x ls) :
    Line N x (endpoint x ls) := by
  induction ls generalizing x with
  | nil => exact .refl
  | cons v ls ih =>
    have hh : (parents N v).card = 1 ∧ ∀ w ∈ ls, (parents N w).card = 1 := by
      simpa using h.2
    exact ReflTransGen.head ⟨h.1.1, hh.1⟩ (ih (x := v) ⟨h.1.2, hh.2⟩)

lemma reach_path (h : Reach N x y) : ∃ tail, Path N x tail ∧ endpoint x tail = y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], trivial, rfl⟩
  | @head a b step _ ih =>
    obtain ⟨tail, path, last⟩ := ih
    exact ⟨b :: tail, ⟨step, path⟩, last⟩

lemma no_return (ac : Acyclic N) (a : (x, y) ∈ N.arcs) (r : Reach N y x) : False := by
  obtain ⟨tail, h, he⟩ := reach_path r
  exact ac x (y :: tail) (by simp) ⟨a, h⟩ he

lemma time_le (c : Clock N t) (h : Reach N x y) : t x ≤ t y := by
  induction h with
  | refl => exact le_rfl
  | tail _ a ih => exact le_trans ih (c.rise _ _ a).le

lemma time_lt (c : Clock N t) (h : Reach N x y) (hne : x ≠ y) : t x < t y := by
  obtain h'|⟨p, hr, ha⟩ := h.cases_tail
  · exact (hne h'.symm).elim
  · exact lt_of_le_of_lt (time_le c hr) (c.rise _ _ ha)

lemma Clock.acyclic (c : Clock N t) : Acyclic N := by
  have l (a : Fin n) (ls : List (Fin n)) (p : Path N a ls) :
      t a ≤ t (endpoint a ls) := by
    induction ls generalizing a with
    | nil => exact le_rfl
    | cons b ls ih => exact le_trans (c.rise a b p.1).le (ih b p.2)
  rintro a (_|⟨b, ls⟩) ne p h
  · exact ne rfl
  have hl : t a < t (endpoint a (b :: ls)) := lt_of_lt_of_le (c.rise a b p.1) (l b ls p.2)
  rw [h] at hl
  exact (lt_irrefl _ hl)

lemma Clock.short (c : Clock N t) (a : (x, y) ∈ N.arcs) (r : Reach N x z)
    (r' : Reach N z y) : x = z ∨ z = y := by
  by_contra! hn
  have hx := time_lt c r hn.1
  rcases parent_cases a with n|h
  · have hv := time_le c ((via_parent n a r').resolve_left hn.2)
    omega
  · have hv := time_lt c r' hn.2
    have := (c.hybrid _ _ a h).2.1
    omega

lemma line_separate (ac : Acyclic N)
    (a : u ∈ normalChildren N x) (b : v ∈ normalChildren N x)
    (lu : Line N u z) (lv : Line N v z) : u = v := by
  have aux {i j : Fin n} (ai : i ∈ normalChildren N x) (aj : j ∈ normalChildren N x)
      (r : Reach N i j) : i = j := by
    rcases via_parent (mem_children.mp aj).2 (mem_children.mp aj).1 r with h|h
    · exact h
    exact (no_return ac (mem_children.mp ai).1 h).elim
  rcases line_cut lu (line_reach lv) with h|⟨h, _⟩
  · exact (aux b a h).symm
  exact aux a b (line_reach h)

lemma line_to_arc {ls : List (Fin n)} {a : Fin n × Fin n}
    (h : NormalPath N x ls) (ha : a ∈ pathArcs x ls) :
    Line N x a.2 ∧ a ∈ N.arcs ∧ (parents N a.2).card = 1 := by
  induction ls generalizing x with
  | nil => simp [pathArcs] at ha
  | cons y ls ih =>
    have hh : (parents N y).card = 1 ∧ ∀ z ∈ ls, (parents N z).card = 1 := by
      simpa using h.2
    have st : (x, y) ∈ N.arcs ∧ (parents N y).card = 1 := ⟨h.1.1, hh.1⟩
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨.single st, st⟩
    obtain ⟨r, st'⟩ := ih (x := y) ⟨h.1.2, hh.2⟩ ha
    exact ⟨.head st r, st'⟩

end SparseHomoplasy
