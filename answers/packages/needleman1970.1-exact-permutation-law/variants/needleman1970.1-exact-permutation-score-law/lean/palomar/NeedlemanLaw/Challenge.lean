import Mathlib

namespace NeedlemanLaw

def choices {α : Type} (alphabet : List α) (c : α → ℕ) : List α :=
  alphabet.filter (fun a => decide (0 < c a))

def dec {α : Type} [DecidableEq α] (c : α → ℕ) (a : α) : α → ℕ :=
  fun b => if b = a then c b - 1 else c b

def words {α : Type} [DecidableEq α] (alphabet : List α) :
    ℕ → (α → ℕ) → List (List α)
  | 0, _ => [[]]
  | n+1, c => (choices alphabet c).flatMap
      (fun a => (words alphabet n (dec c a)).map (List.cons a))

def run {α σ : Type} (step : σ → α → σ) : σ → List α → σ
  | s, [] => s
  | s, a :: w => run step (step s a) w

def wsum {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: as => f a + wsum f as

def rawCount {α σ : Type} [DecidableEq α]
    (alphabet : List α) (step : σ → α → σ) (accept : σ → Bool)
    (n : ℕ) (c : α → ℕ) (s : σ) : ℕ :=
  wsum (fun w => if accept (run step s w) then 1 else 0)
    (words alphabet n c)

def memoCount {α σ : Type} [DecidableEq α]
    (alphabet : List α) (step : σ → α → σ) (accept : σ → Bool) :
    ℕ → (α → ℕ) → σ → ℕ
  | 0, _, s => if accept s then 1 else 0
  | n+1, c, s => wsum
      (fun a => memoCount alphabet step accept n (dec c a) (step s a))
      (choices alphabet c)

def rawDouble {α σ : Type} [DecidableEq α]
    (alphabet : List α) (init : List α → σ)
    (step : List α → σ → α → σ) (accept : σ → Bool)
    (m n : ℕ) (c d : α → ℕ) : ℕ :=
  wsum (fun x => rawCount alphabet (step x) accept n d (init x))
    (words alphabet m c)

def memoDouble {α σ : Type} [DecidableEq α]
    (alphabet : List α) (init : List α → σ)
    (step : List α → σ → α → σ) (accept : σ → Bool)
    (m n : ℕ) (c d : α → ℕ) : ℕ :=
  wsum (fun x => memoCount alphabet (step x) accept n d (init x))
    (words alphabet m c)

def cell (u l d w : ℕ) : ℕ := max (max u l) (d+w)

def scan (l : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => []
  | (u,d,w) :: xs =>
    let v := cell u l d w
    v :: scan v xs

def scanCap (k l : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => []
  | (u,d,w) :: xs =>
    let v := min k (cell (min k u) l (min k d) w)
    v :: scanCap k v xs

theorem memo_exact {α σ : Type} [DecidableEq α]
    (alphabet : List α) (step : σ → α → σ) (accept : σ → Bool)
    (n : ℕ) (c : α → ℕ) (s : σ) :
    memoCount alphabet step accept n c s = rawCount alphabet step accept n c s := by
  sorry

theorem double_exact {α σ : Type} [DecidableEq α]
    (alphabet : List α) (init : List α → σ)
    (step : List α → σ → α → σ) (accept : σ → Bool)
    (m n : ℕ) (c d : α → ℕ) :
    memoDouble alphabet init step accept m n c d =
      rawDouble alphabet init step accept m n c d := by
  sorry

theorem cap_cell (k u l d w : ℕ) :
    min k (cell u l d w) =
      min k (cell (min k u) (min k l) (min k d) w) := by
  sorry

theorem cap_scan (k l : ℕ) (xs : List (ℕ × ℕ × ℕ)) :
    (scan l xs).map (min k) = scanCap k (min k l) xs := by
  sorry

end NeedlemanLaw
