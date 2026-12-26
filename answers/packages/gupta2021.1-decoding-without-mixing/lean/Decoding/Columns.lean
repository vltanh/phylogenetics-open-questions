module
public import Decoding.Model

@[expose] public noncomputable section

namespace Decoding

variable {X : Type} [DecidableEq X] {n : ℕ} {rows : Rows X n}
  {A B : Alignment X} {samples : List (Alignment X)}

theorem atFilter (good : WellFormed rows A) (x : X) :
    (A.filter (fun c => decide (x ∈ c))) = [columnAt A x] := by
  obtain ⟨c, h⟩ := List.length_eq_one_iff.mp (good.1 x)
  simp [columnAt, ← List.head?_filter, h]

theorem atMem (good : WellFormed rows A) (x : X) :
    columnAt A x ∈ A ∧ x ∈ columnAt A x := by
  have h : columnAt A x ∈ A.filter (fun c => decide (x ∈ c)) := by
    rw [atFilter good]
    simp
  simpa using List.mem_filter.mp h

theorem atOfMem (good : WellFormed rows A) {c : Finset X} {x : X}
    (hc : c ∈ A) (hx : x ∈ c) : columnAt A x = c := by
  have h : c ∈ A.filter (fun c => decide (x ∈ c)) := List.mem_filter.mpr
    ⟨hc, decide_eq_true hx⟩
  rw [atFilter good] at h
  exact (List.mem_singleton.mp h).symm

theorem atIff (good : WellFormed rows A) (ref : WellFormed rows B) (x : X) :
    columnAt B x ∈ A ↔ columnAt A x = columnAt B x := by
  exact ⟨fun h => atOfMem good h (atMem ref x).2, fun h => h ▸ (atMem good x).1⟩

theorem freqDisjoint (good : ∀ s ∈ samples, WellFormed rows s)
    (ha : WellFormed rows A) (hb : WellFormed rows B) {x : X}
    (hne : columnAt A x ≠ columnAt B x) :
    frequency samples (columnAt A x) + frequency samples (columnAt B x) ≤ 1 := by
  have aux : ∀ l : List (Alignment X), (∀ s ∈ l, WellFormed rows s) →
      (l.filter fun t => decide (columnAt A x ∈ t)).length +
      (l.filter fun t => decide (columnAt B x ∈ t)).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      intro hl
      have h := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      have gs := hl s (by simp)
      have ex : columnAt A x ∈ s → columnAt B x ∉ s := fun a b =>
        hne (((atIff gs ha x).mp a).symm.trans ((atIff gs hb x).mp b))
      by_cases a : columnAt A x ∈ s
      · simp [a, ex a]; omega
      · by_cases b : columnAt B x ∈ s <;> simp [a,b] <;> omega
  unfold frequency
  by_cases h : samples.length = 0
  · simp [h]
  rw [← add_div, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast aux samples good

omit [DecidableEq X] in
theorem exchange {Y : Type} [Fintype X] (l : List Y) (f : Y → X → ℝ) :
    (l.map fun c => ∑ x, f c x).sum = ∑ x, (l.map fun c => f c x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

variable [Fintype X]

theorem scoreAt (good : WellFormed rows A) (samples : List (Alignment X)) :
    score samples A = ∑ x, frequency samples (columnAt A x) := by
  have he (c : Finset X) : (c.card : ℝ) * frequency samples c =
      ∑ x, if x ∈ c then frequency samples c else 0 := by
    rw [← Finset.sum_filter]
    simp
  unfold score
  simp_rw [he]
  rw [exchange]
  apply Finset.sum_congr rfl
  intro x _
  have aux (l : Alignment X) :
      (l.map fun c => if x ∈ c then frequency samples c else 0).sum =
      ((l.filter fun c => decide (x ∈ c)).map (frequency samples)).sum := by
    induction l with
    | nil => simp
    | cons c cs ih => by_cases h : x ∈ c <;> simp [h, ih]
  rw [aux, atFilter good]
  simp

/-- A feasible alignment with strict column majorities is optimal and all
maximizers have the same columns at every residue. -/
theorem majorityDecoder {X : Type} [DecidableEq X] [Fintype X] {n : ℕ}
    (rows : Rows X n) (samples : List (Alignment X)) (B : Alignment X)
    (good : ∀ s ∈ samples, WellFormed rows s) (feas : SupportedPath rows samples B)
    (major : ∀ x, 1/2 < frequency samples (columnAt B x)) :
    IsDecoder rows samples B ∧ ∀ A, IsDecoder rows samples A → mismatch A B = 0 := by
  have strict (A) (ha : WellFormed rows A) (x : X)
      (h : columnAt A x ≠ columnAt B x) :
      frequency samples (columnAt A x) < frequency samples (columnAt B x) := by
    linarith [freqDisjoint good ha feas.1 h, major x]
  have weak (A) (ha : WellFormed rows A) (x : X) (_ : x ∈ Finset.univ) :
      frequency samples (columnAt A x) ≤ frequency samples (columnAt B x) := by
    by_cases h : columnAt A x = columnAt B x
    · rw [h]
    · exact (strict A ha x h).le
  refine ⟨⟨feas, ?_⟩, ?_⟩
  · intro A h
    rw [scoreAt h.1, scoreAt feas.1]
    exact Finset.sum_le_sum (weak A h.1)
  intro A h
  have hs := h.2 B feas
  rw [scoreAt h.1.1, scoreAt feas.1] at hs
  have eq (x : X) : columnAt A x = columnAt B x := by
    by_contra hx
    exact (not_lt_of_ge hs) (Finset.sum_lt_sum (weak A h.1.1)
      ⟨x, Finset.mem_univ x, strict A h.1.1 x hx⟩)
  simp [mismatch, eq]

end Decoding
