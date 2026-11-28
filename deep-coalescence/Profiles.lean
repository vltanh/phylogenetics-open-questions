import Std

/-! Height-profile optimization. All arithmetic is exact natural-number arithmetic.
Widths are indexed from zero and padded with zeros above the root. -/
namespace HeightProfile

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k + f k

def triangle : Nat → Nat
  | 0 => 0
  | k+1 => triangle k + k

def decreasing (f : Nat → Nat) := ∀ i j, i ≤ j → f j ≤ f i

def majorizes (g f : Nat → Nat) (len : Nat) :=
  ∀ k, k ≤ len → total f k ≤ total g k

theorem total_le {f g : Nat → Nat} (len : Nat) (h : ∀ i, i < len → f i ≤ g i) :
    total f len ≤ total g len := by
  induction len with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [total]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem total_mono (f : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    total f i ≤ total f j := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    simp [e]
  | succ j ih =>
    by_cases e : i = j+1
    · simp [e]
    · have := ih (by omega); simp only [total]; omega

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_swap (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (f i) n) m = total (fun j => total (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [total]
    induction n with
    | zero => rfl
    | succ n ih => simp only [total, Nat.add_zero] at *; exact ih
  | succ m ih => simp only [total, total_add, ih]

private theorem hingeLower (f : Nat → Nat) (t k : Nat) :
    total f k ≤ total (fun i => f i - t) k + k*t := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp only [total, Nat.succ_mul]; omega

private theorem hingeExact (f : Nat → Nat) (t k : Nat) (h : ∀ i, i < k → t ≤ f i) :
    total (fun i => f i - t) k + k*t = total f k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have prev := ih (fun i hi => h i (by omega))
    have last := h k (by omega)
    simp only [total, Nat.succ_mul]; omega

private theorem hingePrefix (f : Nat → Nat) (h : decreasing f) (t n : Nat) :
    ∃ k ≤ n, total (fun i => f i-t) n + k*t = total f k := by
  induction n with
  | zero => exact ⟨0, by decide, by simp [total]⟩
  | succ n ih =>
    by_cases hn : t ≤ f n
    · exact ⟨n+1, by omega, hingeExact f t (n+1) (fun i hi =>
        Nat.le_trans hn (h i n (by omega)))⟩
    · obtain ⟨k, hk, eq⟩ := ih
      exact ⟨k, by omega, by simp only [total]; omega⟩

theorem hinge_majorized {g f : Nat → Nat} {n : Nat} (h : decreasing f)
    (dom : majorizes g f n) (t : Nat) :
    total (fun i => f i - t) n ≤ total (fun i => g i - t) n := by
  obtain ⟨k, hk, eq⟩ := hingePrefix f h t n
  have a := dom k hk
  have b := hingeLower g t k
  have d := total_mono (fun i => g i - t) hk
  omega

private theorem triangle_hinges (x cap : Nat) (hx : x ≤ cap) :
    triangle x = total (fun j => x-(j+1)) cap := by
  have base : ∀ k, total (fun j => (k+1)-(j+1)) k =
      total (fun j => k-(j+1)) k + k := by
    intro k
    have addOne : ∀ m ≤ k, total (fun j => (k+1)-(j+1)) m =
        total (fun j => k-(j+1)) m + m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        have h := ih (by omega)
        simp only [total]; omega
    exact addOne k (by omega)
  have diagonal : ∀ k, triangle k = total (fun j => k-(j+1)) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hb := base k
      simp only [triangle, total]; omega
  induction cap with
  | zero =>
    have e : x = 0 := by omega
    simp [e, triangle,total]
  | succ k ih =>
    by_cases e : x = k+1
    · subst x; apply diagonal
    · have e' := ih (by omega); simp only [total]; omega

theorem convex_penalty {g f : Nat → Nat} {n cap : Nat} (h : decreasing f)
    (dom : majorizes g f n) (hf : ∀ i, f i ≤ cap) (hg : ∀ i, g i ≤ cap) :
    total (fun i => triangle (f i)) n ≤ total (fun i => triangle (g i)) n := by
  have sums (p : Nat → Nat) (hp : ∀ i, p i ≤ cap) :
      total (fun i => triangle (p i)) n = total (fun j => total (fun i => p i-(j+1)) n) cap := by
    simp only [triangle_hinges _ cap (hp _)]
    exact total_swap (fun i j => p i-(j+1)) n cap
  rw [sums f hf, sums g hg]
  exact total_le cap (fun j _ => hinge_majorized h dom (j+1))

/-- Greedy width for a subtree of remaining mass r under cherry cap c. -/
def step (c r : Nat) := min c ((r+1)/2)

def remainder (c N : Nat) : Nat → Nat
  | 0 => N
  | i+1 => remainder c N i - step c (remainder c N i)

def widest (c N i : Nat) := step c (remainder c N i)

theorem step_le (c r : Nat) : step c r ≤ r := by unfold step; omega

theorem accounting (c N i : Nat) : total (widest c N) i + remainder c N i = N := by
  induction i with
  | zero => simp [total, remainder]
  | succ i ih =>
    have := step_le c (remainder c N i)
    simp only [total, remainder, widest]; omega

theorem widest_prefix {f : Nat → Nat} (c N : Nat)
    (cap : ∀ i, f i ≤ c) (slots : ∀ i, 2*f i + total f i ≤ N+1) (k : Nat) :
    total f k ≤ total (widest c N) k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have hc := cap i
    have hs := slots i
    have ha := accounting c N i
    simp only [total, widest, step]
    omega

/-- The sharp upper penalty for every feasible decreasing width sequence. -/
theorem maximal_penalty {f : Nat → Nat} (c N : Nat) (h : decreasing f)
    (cap : ∀ i, f i ≤ c) (slots : ∀ i, 2*f i + total f i ≤ N+1) :
    total (fun i => triangle (f i)) N ≤ total (fun i => triangle (widest c N i)) N :=
  convex_penalty h (fun k _ => widest_prefix c N cap slots k) cap
    (fun _ => Nat.min_le_left _ _)

theorem widest_decreasing (c N : Nat) : decreasing (widest c N) := by
  intro i j hij
  have hr : remainder c N j ≤ remainder c N i := by
    induction j with
    | zero =>
      have e : i = 0 := by omega
      simp [e]
    | succ k ih =>
      by_cases e : i = k+1
      · simp [e]
      · have hp := ih (by omega); simp only [remainder]; omega
  unfold widest step; omega

theorem widest_slots (c N i : Nat) :
    2 * widest c N i + total (widest c N) i ≤ N+1 := by
  have ha := accounting c N i
  have hw : widest c N i ≤ (remainder c N i+1)/2 := Nat.min_le_right _ _
  omega

theorem remainder_bound {c : Nat} (hc : 0 < c) (N i : Nat) :
    remainder c N i ≤ N-i := by
  induction i with
  | zero => simp [remainder]
  | succ i ih =>
    simp only [remainder, step]; omega

theorem widest_total {c : Nat} (hc : 0 < c) (N : Nat) : total (widest c N) N = N := by
  have := remainder_bound hc N N
  have := accounting c N N
  omega

theorem widest_first {c N : Nat} (h : 2*c ≤ N+1) : widest c N 0 = c := by
  simp only [widest, remainder, step]; omega

end HeightProfile
