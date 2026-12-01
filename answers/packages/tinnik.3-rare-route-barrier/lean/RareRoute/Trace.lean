import RareRoute.Graph

/-! Backward ancestry follows the actual retained incoming hybrid arcs. -/
namespace RareRoute.Graph

variable {k : ℕ}

/-- 0 denotes A, 1 denotes C, and i+2 denotes S_(i+1).
The recursion inspects the source of the selected *literal graph arc*. -/
def prefixExit (bits : Fin (k+1) → Bool) : (n : ℕ) → n ≤ k → ℕ
  | 0, _ => match (selectedParentArc bits 0).src with
    | .aNode => 0
    | _ => 1
  | n+1, hn =>
    let i : Fin k := ⟨n, by omega⟩
    match (selectedParentArc bits i.succ).src with
    | .hybrid _ => prefixExit bits n (by omega)
    | _ => n+2

theorem prefixExit_zero (bits : Fin (k+1) → Bool) (h : 0 ≤ k) :
    prefixExit bits 0 h = if bits 0 then 0 else 1 := by
  cases hb : bits 0 <;>
    simp [prefixExit, selectedParentArc_zero, hb]

theorem prefixExit_succ (bits : Fin (k+1) → Bool) (n : ℕ) (h : n+1 ≤ k) :
    prefixExit bits (n+1) h =
      if bits ⟨n+1, by omega⟩ then prefixExit bits n (by omega) else n+2 := by
  let i : Fin k := ⟨n, by omega⟩
  have hi : i.succ = (⟨n+1, by omega⟩ : Fin (k+1)) := by
    apply Fin.ext
    rfl
  cases hb : bits i.succ <;>
    simp [prefixExit, selectedParentArc_succ, i, hi, hb] at *

theorem prefixExit_bound (bits : Fin (k+1) → Bool) (n : ℕ) (h : n ≤ k) :
    prefixExit bits n h ≤ n+1 := by
  revert h
  induction n with
  | zero =>
    intro h
    rw [prefixExit_zero]
    split <;> omega
  | succ n ih =>
    intro h
    rw [prefixExit_succ]
    split
    · exact (ih (by omega)).trans (by omega)
    · omega

theorem prefixExit_eq_zero_iff (bits : Fin (k+1) → Bool) (n : ℕ) (h : n ≤ k) :
    prefixExit bits n h = 0 ↔
      ∀ i : Fin (k+1), i.val ≤ n → bits i = true := by
  revert h
  induction n with
  | zero =>
    intro h
    rw [prefixExit_zero]
    constructor
    · intro hz i hi
      have hi0 : i = 0 := by apply Fin.ext; simp; omega
      subst i
      cases hb : bits 0 <;> simp_all
    · intro hall
      simp [hall 0 (by simp)]
  | succ n ih =>
    intro h
    let i : Fin (k+1) := ⟨n+1, by omega⟩
    constructor
    · intro hz
      have hbit : bits i = true := by
        cases hb : bits i
        · rw [prefixExit_succ] at hz
          simp [i, hb] at hz
        · rfl
      have hp : prefixExit bits n (by omega) = 0 := by
        simpa [prefixExit_succ, i, hbit] using hz
      have old := (ih (by omega)).mp hp
      intro j hj
      by_cases hjn : j.val ≤ n
      · exact old j hjn
      · have hji : j = i := by apply Fin.ext; dsimp [i]; omega
        simpa [hji] using hbit
    · intro hall
      have hbit : bits i = true := hall i (by simp [i])
      have hp : prefixExit bits n (by omega) = 0 :=
        (ih (by omega)).mpr (fun j hj => hall j (by omega))
      simpa [prefixExit_succ, i, hbit] using hp

theorem terminalExit_eq_zero_iff (bits : Fin (k+1) → Bool) :
    prefixExit bits k le_rfl = 0 ↔ ∀ i, bits i = true := by
  rw [prefixExit_eq_zero_iff]
  constructor
  · intro h i
    exact h i (by omega)
  · intro h i _
    exact h i

def BackwardSelected (bits : Fin (k+1) → Bool) (u v : Vertex k) : Prop :=
  ∃ i : Fin (k+1), u = .hybrid i ∧ v = (selectedParentArc bits i).src

def ExitOf (q : ℕ) (v : Vertex k) : Prop :=
  (q = 0 ∧ v = .aNode) ∨ (q = 1 ∧ v = .cNode) ∨
    ∃ i : Fin k, q = i.val+2 ∧ v = .side i

theorem backwardSelected_is_reversed_arc (bits : Fin (k+1) → Bool)
    (u v : Vertex k) (h : BackwardSelected bits u v) : Directed v u := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact ⟨selectedParentArc bits i, rfl, selectedParentArc_target bits i⟩

theorem prefixExit_has_literal_trace (bits : Fin (k+1) → Bool) (n : ℕ) (h : n ≤ k) :
    ∃ v : Vertex k, ExitOf (prefixExit bits n h) v ∧
      Reach (BackwardSelected bits) (.hybrid ⟨n, by omega⟩) v := by
  revert h
  induction n with
  | zero =>
    intro h
    cases hb : bits 0
    · refine ⟨.cNode, ?_, ?_⟩
      · exact Or.inr (Or.inl ⟨by simp [prefixExit_zero, hb], rfl⟩)
      · exact .single ⟨0, rfl, by simp [selectedParentArc_zero, hb]⟩
    · refine ⟨.aNode, ?_, ?_⟩
      · exact Or.inl ⟨by simp [prefixExit_zero, hb], rfl⟩
      · exact .single ⟨0, rfl, by simp [selectedParentArc_zero, hb]⟩
  | succ n ih =>
    intro h
    let i : Fin k := ⟨n, by omega⟩
    cases hb : bits i.succ
    · refine ⟨.side i, ?_, ?_⟩
      · exact Or.inr (Or.inr ⟨i, by simp [prefixExit_succ, i, hb], rfl⟩)
      · exact .single ⟨i.succ, by rfl, by simp [selectedParentArc_succ, hb]⟩
    · obtain ⟨v, hv, path⟩ := ih (by omega)
      refine ⟨v, ?_, ?_⟩
      · simpa [prefixExit_succ, i, hb] using hv
      · have step : BackwardSelected bits (.hybrid i.succ) (.hybrid i.castSucc) :=
          ⟨i.succ, rfl, by simp [selectedParentArc_succ, hb]⟩
        exact (Reach.single step).trans path

end RareRoute.Graph
