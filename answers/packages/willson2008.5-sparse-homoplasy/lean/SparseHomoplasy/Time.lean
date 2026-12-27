module

public import SparseHomoplasy.Stage

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


def phase (N : Network m n) (t : Fin n → ℕ) (x : Fin n) : ℕ :=
  if 2 ≤ (parents N x).card then t x - 1 else t x

lemma phase_hybrid (c : Clock N t) (a : (p, x) ∈ N.arcs) (hh : 2 ≤ (parents N x).card) :
    phase N t x = phase N t p := by
  have h := c.hybrid _ _ a hh
  simp [phase, hh, h.2.1, h.2.2.1]

lemma phase_normal (c : Clock N t) (a : (p, x) ∈ N.arcs) (nh : ¬ 2 ≤ (parents N x).card) :
    phase N t p < phase N t x := by
  have := c.rise _ _ a
  unfold phase
  split <;> omega

lemma clock_root (c : Clock N t) (v : Fin n) : Reach N N.root v := by
  induction v using (measure t).wf.induction with
  | h v ih =>
    by_cases eq : v = N.root
    · exact eq.symm ▸ ReflTransGen.refl
    have h := mt (c.source v).mp eq
    obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    have a := mem_parents.mp hp
    exact (ih p (c.rise _ _ a)).tail a

namespace Proof

/-- Lemma `lem:clock`. Level and degree checks certify the base network conditions. -/
theorem clock_structure {m n : ℕ} (N : Network m n) (t : Fin n → ℕ)
    (c : Clock N t) (fork : ∀ v ∉ N.samples, 2 ≤ (normalChildren N v).card) :
    Acyclic N ∧ HasNormalWitnesses N ∧
    (∀ v, ∃ tail, Path N N.root tail ∧ endpoint N.root tail = v) ∧
    (∀ a b z, (a, b) ∈ N.arcs →
      ReflTransGen (fun i j => (i, j) ∈ N.arcs) a z →
      ReflTransGen (fun i j => (i, j) ∈ N.arcs) z b → a = z ∨ z = b) := by
  refine ⟨c.acyclic, ?_, fun v => reach_path (clock_root c v), fun _ _ _ => c.short⟩
  intro x
  have step (u : Fin n) (_ : u ∈ univ) (hu : u ∉ N.samples) :
      ∃ v ∈ (univ : Finset (Fin n)), v ∈ normalChildren N u := by
    obtain ⟨v, hv, _⟩ := one_lt_card.mp (fork u hu)
    exact ⟨v, mem_univ _, hv⟩
  obtain ⟨y, hy, l⟩ := to_active c univ N.samples step (mem_univ x)
  obtain ⟨ls, p, eq⟩ := line_path l
  exact ⟨ls, p, eq.symm ▸ hy⟩

/-- Lemma `lem:literal`. Reusing a hybrid permits a closed sequence of allowed steps. -/
theorem literal_walk {m n : ℕ} (N : Network m n) (h : Fin n)
    (hh : 2 ≤ (parents N h).card) :
    ∃ x : Fin 4 → Fin n, x 1 = x 3 ∧ ∀ i,
      (x i, x (i+1)) ∈ N.arcs ∨
      (2 ≤ (parents N (x i)).card ∧ x (i-1) ≠ x (i+1) ∧
        (x (i-1), x i) ∈ N.arcs ∧ (x (i+1), x i) ∈ N.arcs) := by
  obtain ⟨p, hp, q, hq, ne⟩ := one_lt_card.mp hh
  have a := mem_parents.mp hp
  have b := mem_parents.mp hq
  refine ⟨![p, h, q, h], rfl, ?_⟩
  intro i
  fin_cases i
  · exact .inl a
  · exact .inr ⟨hh, ne, a, b⟩
  · exact .inl b
  exact .inr ⟨hh, ne.symm, b, a⟩

/-- Lemma `lem:repeat`. Every closed sequence of allowed steps revisits a hybrid. -/
theorem reverse_repeats {m n : ℕ} (N : Network m n) (t : Fin n → ℕ)
    (c : Clock N t) (d : ℕ) (hd : 0 < d) (x : ℕ → Fin n)
    (period : ∀ i, x (i + d) = x i)
    (walk : ∀ i, (x (i+1), x (i+2)) ∈ N.arcs ∨
      (2 ≤ (parents N (x (i+1))).card ∧ x i ≠ x (i+2) ∧
        (x i, x (i+1)) ∈ N.arcs ∧ (x (i+2), x (i+1)) ∈ N.arcs)) :
    3 ≤ d ∧ ∃ i, x i = x (i + 2) ∧ 2 ≤ (parents N (x i)).card := by
  let f (i : ℕ) := phase N t (x (i+1))
  have mon : Monotone f := by
    apply monotone_nat_of_le_succ
    intro i
    rcases walk i with a|⟨hh, _, _, a⟩
    · by_cases h : 2 ≤ (parents N (x (i+2))).card
      · exact (phase_hybrid c a h).symm.le
      exact (phase_normal c a h).le
    exact (phase_hybrid c a hh).le
  have forward (i : ℕ) (a : (x (i+1), x (i+2)) ∈ N.arcs) :
      2 ≤ (parents N (x (i+2))).card := by
    by_contra nh
    have less : f i < f (i+1) := phase_normal c a nh
    have eq : f (i+d) = f i := by
      unfold f
      rw [show i + d + 1 = i + 1 + d by omega, period]
    exact (not_lt.mpr ((mon (show i+1 ≤ i+d by omega)).trans_eq eq)) less
  have rev : ∃ i, 2 ≤ (parents N (x (i+1))).card ∧ x i ≠ x (i+2) ∧
      (x (i+2), x (i+1)) ∈ N.arcs := by
    rcases walk 0 with a|⟨h, ne, _, b⟩
    · have h := forward 0 a
      rcases walk 1 with b|⟨hh, ne, _, b⟩
      · have : (parents N (x (0 + 2))).card = 1 := (c.hybrid _ _ b (forward 1 b)).2.2.1
        omega
      exact ⟨1, hh, ne, b⟩
    exact ⟨0, h, ne, b⟩
  obtain ⟨i, hh, ne, b⟩ := rev
  have par := c.hybrid _ _ b hh
  constructor
  · by_contra small
    have cases : d = 1 ∨ d = 2 := by omega
    rcases cases with rfl|rfl
    · exact ne (((period (i+1)).trans (period i)).symm)
    exact ne (period i).symm
  refine ⟨i+1, ?_, hh⟩
  rcases walk (i+1) with a|⟨h, _⟩
  · exact (par.2.2.2 _ a (forward (i+1) a)).symm
  have : (parents N (x (i + 1 + 1))).card = 1 := par.2.2.1
  omega

end Proof

end SparseHomoplasy
