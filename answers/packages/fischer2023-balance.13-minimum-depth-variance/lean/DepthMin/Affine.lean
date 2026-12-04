module
public import Mathlib

@[expose] public section
namespace DepthMin

open scoped BigOperators

/-- A height and the distinct exceptional deficits below its top two levels. -/
structure Candidate where
  height : ℕ
  offsets : List ℕ
  deriving DecidableEq

def Candidate.capacity (t : Candidate) : ℤ :=
  (2 : ℤ)^t.height - (t.offsets.map fun r => (2 : ℤ)^r - 1).sum

def Candidate.offsetSum (t : Candidate) : ℤ :=
  (t.offsets.map Int.ofNat).sum

def Candidate.offsetSquare (t : Candidate) : ℤ :=
  (t.offsets.map fun r => (r : ℤ)^2).sum

def Candidate.penultimate (t : Candidate) (n : ℤ) : ℤ := t.capacity - n

def Candidate.deepest (t : Candidate) (n : ℤ) : ℤ :=
  2*n - t.capacity - t.offsets.length

def Candidate.feasible (t : Candidate) (n : ℤ) : Prop :=
  0 ≤ t.penultimate n ∧ 0 < t.deepest n

instance (t : Candidate) (n : ℤ) : Decidable (t.feasible n) :=
  inferInstanceAs (Decidable (0 ≤ t.penultimate n ∧ 0 < t.deepest n))

def Candidate.slope (t : Candidate) : ℤ := 3*t.capacity + t.offsetSquare + 2*t.offsetSum

def Candidate.intercept (t : Candidate) : ℤ := (t.capacity + t.offsetSum)^2

def Candidate.score (t : Candidate) (n : ℤ) : ℤ := t.slope*n - t.intercept - 2*n^2

def Candidate.deficitScore (t : Candidate) (n : ℤ) : ℤ :=
  n*(t.penultimate n + t.offsetSquare) - (t.penultimate n + t.offsetSum)^2

/-- Kraft's identity and the leaf count recover the two remaining multiplicities. -/
theorem remaining_multiplicities (t : Candidate) (n u v : ℤ)
    (leaves : u + v + t.offsets.length = n)
    (kraft : 2*u + v + t.offsets.length = t.capacity) :
    u = t.penultimate n ∧ v = t.deepest n := by
  unfold Candidate.penultimate Candidate.deepest
  omega

theorem feasibility_interval (t : Candidate) (n : ℤ) :
    t.feasible n ↔ (t.capacity + t.offsets.length) / 2 + 1 ≤ n ∧ n ≤ t.capacity := by
  unfold Candidate.feasible Candidate.penultimate Candidate.deepest
  omega

theorem affine_score (t : Candidate) (n : ℤ) : t.deficitScore n = t.score n := by
  unfold Candidate.deficitScore Candidate.penultimate Candidate.score Candidate.slope Candidate.intercept
  ring

theorem strict_competitor (s t : Candidate) (n : ℤ) :
    s.score n < t.score n ↔ (s.slope - t.slope)*n < s.intercept - t.intercept := by
  unfold Candidate.score
  rw [sub_mul]
  omega

/-- Integer half-lines cut out every strictly better affine competitor. -/
theorem competitor_halfline (a b n : ℤ) :
    a*n < b ↔
      if 0 < a then n ≤ (b-1)/a
      else if a < 0 then (-b)/(-a)+1 ≤ n
      else 0 < b := by
  by_cases ha : 0 < a
  · rw [if_pos ha, Int.le_ediv_iff_mul_le ha, mul_comm n a]
    omega
  · rw [if_neg ha]
    by_cases hn : a < 0
    · rw [if_pos hn]
      have hdiv := Int.ediv_lt_iff_lt_mul (a := -b) (b := n) (c := -a) (by omega)
      rw [mul_comm n (-a), neg_mul] at hdiv
      omega
    · have hz : a = 0 := by omega
      simp [hz]

/-- The list keeps every feasible type whose score has no strict competitor. -/
def activeTypes (types : List Candidate) (n : ℤ) : List Candidate :=
  types.filter fun t => decide (t.feasible n) &&
    types.all (fun s => !decide (s.feasible n ∧ s.score n < t.score n))

theorem active_types_spec (types : List Candidate) (n : ℤ) (t : Candidate) :
    t ∈ activeTypes types n ↔ t ∈ types ∧ t.feasible n ∧
      ∀ s ∈ types, s.feasible n → t.score n ≤ s.score n := by
  simp only [activeTypes, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_lt]

theorem least_type_exists (types : List Candidate) (n : ℤ)
    (h : ∃ t ∈ types, t.feasible n) : activeTypes types n ≠ [] := by
  let available := types.toFinset.filter (·.feasible n)
  obtain ⟨t, ht, hf⟩ := h
  have hm : t ∈ available := by simp [available, ht, hf]
  obtain ⟨u, hu, hmin⟩ := available.exists_min_image (·.score n) ⟨t, hm⟩
  have hu' : u ∈ types ∧ u.feasible n := by simpa [available] using hu
  exact List.ne_nil_of_mem ((active_types_spec types n u).mpr
    ⟨hu'.1, hu'.2, fun s hs hs' => hmin s (by simp [available, hs, hs'])⟩)

/-- No tied type is lost when pruning at a strict competitor boundary. -/
theorem active_types_tie (types : List Candidate) (n : ℤ) (a b : Candidate)
    (ha : a ∈ activeTypes types n) (hb : b ∈ types) (hf : b.feasible n) :
    b ∈ activeTypes types n ↔ b.score n = a.score n := by
  have ha := (active_types_spec types n a).mp ha
  rw [active_types_spec]
  constructor
  · intro h
    exact le_antisymm (h.2.2 a ha.1 ha.2.1) (ha.2.2 b hb hf)
  · intro h
    exact ⟨hb,hf,fun t ht hf => h ▸ ha.2.2 t ht hf⟩

/-- Enumerate all subsets of the given list, keeping its input order within them. -/
def subsets {A : Type} : List A → List (List A)
  | [] => [[]]
  | x :: xs => let tail := subsets xs; tail ++ tail.map (x :: ·)

def typesInBlock (m : ℕ) : List Candidate :=
  [m+1, m+2].flatMap fun h =>
    (subsets (List.range' 5 (h-6))).map fun offsets => ⟨h, offsets⟩

theorem minimum_184_active :
    (activeTypes (typesInBlock 7) 184).map
      (fun t => (t.height, t.offsets, t.penultimate 184, t.deepest 184, t.score 184)) =
        [(8, [6], 9, 174, 8055)] := by decide

end DepthMin
