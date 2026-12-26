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

private theorem wsum_append {α : Type} (f : α → ℕ) (xs ys : List α) :
    wsum f (xs ++ ys) = wsum f xs + wsum f ys := by
  induction xs with
  | nil => simp [wsum]
  | cons x xs ih => simp [wsum, ih, Nat.add_assoc]

private theorem wsum_map {α β : Type} (f : β → ℕ) (g : α → β) (xs : List α) :
    wsum f (xs.map g) = wsum (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [wsum, ih]

private theorem wsum_flatMap {α β : Type} (f : β → ℕ)
    (g : α → List β) (xs : List α) :
    wsum f (xs.flatMap g) = wsum (fun x => wsum f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, wsum_append, wsum, ih]

theorem memo_exact {α σ : Type} [DecidableEq α]
    (alphabet : List α) (step : σ → α → σ) (accept : σ → Bool)
    (n : ℕ) (c : α → ℕ) (s : σ) :
    memoCount alphabet step accept n c s = rawCount alphabet step accept n c s := by
  induction n generalizing c s with
  | zero => cases h : accept s <;> simp [memoCount, rawCount, words, wsum, run, h]
  | succ n ih =>
    unfold rawCount
    simp only [memoCount, words, wsum_flatMap, wsum_map, run]
    apply congrArg (fun f => wsum f (choices alphabet c))
    funext a
    exact ih (dec c a) (step s a)

theorem double_exact {α σ : Type} [DecidableEq α]
    (alphabet : List α) (init : List α → σ)
    (step : List α → σ → α → σ) (accept : σ → Bool)
    (m n : ℕ) (c d : α → ℕ) :
    memoDouble alphabet init step accept m n c d =
      rawDouble alphabet init step accept m n c d := by
  unfold memoDouble rawDouble
  apply congrArg (fun f => wsum f (words alphabet m c))
  funext x
  exact memo_exact alphabet (step x) accept n d (init x)

theorem cap_cell (k u l d w : ℕ) :
    min k (cell u l d w) =
      min k (cell (min k u) (min k l) (min k d) w) := by
  unfold cell
  omega

theorem cap_scan (k l : ℕ) (xs : List (ℕ × ℕ × ℕ)) :
    (scan l xs).map (min k) = scanCap k (min k l) xs := by
  induction xs generalizing l with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨u,d,w⟩
    simp only [scan, scanCap, List.map_cons]
    rw [← cap_cell k u l d w]
    rw [ih]

end NeedlemanLaw
