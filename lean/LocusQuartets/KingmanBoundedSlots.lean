module

public import LocusQuartets.KingmanBoundedCrown

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open scoped NNReal
open Root (Split)

/-- Number the active slots and the marked lineages within them. -/
abbrev Numbering := (n m : ℕ) → m ≤ n → (Fin m ↪ Fin n)

def consecutive : Numbering := fun _ _ h => Fin.castLEEmb h

variable (E : Numbering) {m : ℕ} (y : Pair m → ℝ)

/-- Run to the first visible merger in an unbounded population, averaging
over the hidden mergers of all other lineage pairs. -/
def unbounded : ℕ → ℝ
  | 0 => 0
  | n+1 =>
    if h : m ≤ n+1 then
      pairMean (onPair (E _ _ h) y (fun _ => unbounded n))
    else 0

theorem unbounded_mean (hm : 2 ≤ m) (n : ℕ) (hn : m ≤ n) :
    unbounded E y n = pairMean y := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [unbounded, dite_eq_left hn]
    exact pair_projection hm (E _ _ hn) y _ fun h _ => ih (by omega)

variable (N : Capacity)

/-- A Poisson clock tick selects an ordered pair of distinct slots. Once
a marked pair has merged, the full lineage count continues to evolve. -/
def slotTick (V : Value) : Value where
  full n :=
    if hn : n ≤ N.val then
      if 2 ≤ n then pairMean (onPair (E _ _ hn) (fun _ => V.full (n-1)) (fun _ => V.full n))
      else V.full n
    else 0
  score n :=
    if hn : n ≤ N.val then
      if hm : m ≤ n then pairMean (onPair (E _ _ hn)
        (onPair (E _ _ hm) (fun p => y p * V.full (n-1)) (fun _ => V.score (n-1)))
        (fun _ => V.score n))
      else 0
    else 0

def slotInterval (t : ℝ≥0) (V : Value) : Value where
  full n := average N t fun k => ((slotTick E y N)^[k] V).full n
  score n := average N t fun k => ((slotTick E y N)^[k] V).score n

def slotTrace : Path → Value → Value
  | [], V => V
  | x::s,V => addLineages x.arrivals (slotInterval E y N x.duration (slotTrace s V))

def slotFinish (u : Split) (m : ℕ) : Horizon → Value
  | .bounded t _ => slotInterval E (reward (m := m) u) N t (terminal true)
  | .unbounded => ⟨fun _ => 1,unbounded E (reward (m := m) u)⟩

/-- Total arrivals on a path bound the number of additional slots needed. -/
def arrivals : Path → ℕ
  | [] => 0
  | x::s => x.arrivals + arrivals s

/-- On reachable counts the scalar recurrence reproduces the explicit
uniform slot draws. The score is needed only before the first focal pair
merges and only when the contrast is still unresolved. -/
structure Agrees (unresolved : Prop) (m bound : ℕ) (U V : Value) : Prop where
  full : ∀ n, n ≤ bound → U.full n = V.full n
  score : unresolved → ∀ n, m ≤ n → n ≤ bound → U.score n = V.score n

variable {P : Prop} {B : ℕ} {U V : Value}

private theorem slotTick_agrees (h : Agrees P m B U V) (hm : 2 ≤ m) (hB : B ≤ N.val) :
    Agrees P m B (slotTick E y N U) (pairTick N y V) := by
  constructor
  · intro n hn
    have hn' := hn.trans hB
    simp only [slotTick,pairTick,dite_eq_left hn']
    split
    next h₂ =>
      rw [← full_tick N _ h₂, tick,tick,h.full n hn,h.full _ (by omega)]
    next h₂ =>
      rw [h.full _ hn,tick,active_eq hn',visibleFraction,pairs_card]
      have hz : n*n-n = 0 := by interval_cases n <;> decide
      simp [hz]
  · intro hp n hmn hn
    have hn' := hn.trans hB
    simp only [slotTick,dite_eq_left hn',dite_eq_left hmn]
    rw [← marked_tick N y _ _ hm]
    simp only [pairTick,tick,avoid,h.full n hn,h.full (n-1) (by omega),h.score hp n hmn hn]
    by_cases he : m = n
    · subst m
      simp [hidden]
    · rw [h.score hp (n-1) (by omega) (by omega)]

theorem slotInterval_agrees (h : Agrees P m B U V) (hm : 2 ≤ m) (hB : B ≤ N.val) (t : ℝ≥0) :
    Agrees P m B (slotInterval E y N t U) (interval N y t V) := by
  have eq (k : ℕ) : Agrees P m B ((slotTick E y N)^[k] U) ((pairTick N y)^[k] V) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact slotTick_agrees E y N ih hm hB
  constructor
  · intro n hn
    simp only [slotInterval,interval,evolve]
    apply congrArg (average N t)
    funext k
    rw [(eq k).full n hn,pairTick_full]
  · intro hp n hmn hn
    simp only [slotInterval,interval]
    exact congrArg (average N t) (funext fun k => (eq k).score hp n hmn hn)

theorem Agrees.addLineages {k r : ℕ} (h : Agrees P k (B+r) U V) (hm : P → k ≤ m+r) :
    Agrees P m B (Bounded.addLineages r U) (Bounded.addLineages r V) :=
  ⟨fun n hn => h.full (n+r) (by omega),
    fun hp n hmn hn => h.score hp (n+r) (by have := hm hp; omega) (by omega)⟩

theorem slotTrace_agrees (s : Path) (hm : 2 ≤ m) (hB : B + arrivals s ≤ N.val)
    (h : Agrees P m (B + arrivals s) U V) :
    Agrees P m B (slotTrace E y N s U) (trace N y s V) := by
  induction s generalizing B with
  | nil => simpa [slotTrace,trace,arrivals] using h
  | cons x s ih =>
    rw [arrivals,← Nat.add_assoc] at hB h
    rw [slotTrace,trace]
    exact (slotInterval_agrees E y N (ih hB h) hm (by omega) x.duration).addLineages (by omega)

theorem slotFinish_agrees (u : Split) (d : Horizon) (hm : m = 3 ∨ m = 4) (hB : B ≤ N.val) :
    Agrees True m B (slotFinish E N u m d) (finish N u m d) := by
  cases d with
  | bounded t ht =>
    exact slotInterval_agrees E _ N ⟨by intros; rfl,by intros; rfl⟩ (by omega) hB t
  | unbounded =>
    refine ⟨by intros; rfl,fun _ n hn _ => ?_⟩
    exact (unbounded_mean E _ (by omega : 2 ≤ m) n hn).trans (late_mean u hm)

end LocusQuartets.Kingman.Bounded
