module

public import LocusQuartets.KingmanBoundedLimbs

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open scoped NNReal
open Root (Split)

variable {V : Value} (N : Capacity) (u : Split)

/-- The last population above a restricted species tree has a finite
deadline, or it continues until coalescence. -/
inductive Horizon
  | bounded (duration : ℝ≥0) (positive : 0 < duration)
  | unbounded

/-- Complete coalescence includes the neutral
lineages. An empty population is taken to be complete. -/
def complete (n : ℕ) : ℝ := if n ≤ 1 then 1 else 0

def terminal (finite : Bool) : Value :=
  ⟨if finite then complete else fun _ => 1, 0⟩

def finish (m : ℕ) : Horizon → Value
  | .bounded t _ => interval N (reward (m := m) u) t (terminal true)
  | .unbounded => terminal false

theorem complete_prob : Probability complete := by
  intro n
  unfold complete
  split <;> simp

theorem complete_antitone : Antitone complete := by
  intro a b hab
  unfold complete
  split <;> split <;> first | omega | norm_num

theorem finish_symmetric {m : ℕ} (hm : m = 3 ∨ m = 4) (d : Horizon) :
    Symmetric (finish N u m d) := by
  cases d with
  | unbounded =>
    exact ⟨rfl,fun _ => ⟨zero_le_one,le_rfl⟩,fun _ _ _ => le_rfl,fun _ => zero_lt_one⟩
  | bounded t ht =>
    refine ⟨interval_fair N _ _ _ (late_mean u hm) rfl, evolve_prob N t complete_prob,
      evolve_antitone N t complete_prob complete_antitone, ?_⟩
    rintro (_ | n)
    · exact average_pos N t (fun k => ticks_bounds N k complete_prob 0) 0
        (by simp [weight,Real.exp_pos]) (by simp [terminal,complete])
    · exact completion_pos N t ht complete_prob (by simp [complete]) n

theorem Symmetric.addLineages (h : Symmetric V) (r : ℕ) : Symmetric (Bounded.addLineages r V) := by
  refine ⟨?_,fun n => h.prob (n+r),fun _ _ he => h.decreasing (Nat.add_le_add_right he r),
    fun n => h.positive (n+r)⟩
  funext n
  simp [Bounded.addLineages,h.fair]

theorem Symmetric.trace {m : ℕ} (h : Symmetric V) (hm : m = 3 ∨ m = 4) (s : Path) :
    Symmetric (Bounded.trace N (reward (m := m) u) s V) := by
  refine ⟨trace_fair N (late_mean u hm) s V h.fair,?_,?_,?_⟩
  · rw [trace_full]
    exact through_prob N s h.prob
  · rw [trace_full]
    exact through_antitone N s h.prob h.decreasing
  · rw [trace_full]
    exact through_pos N s h.prob h.positive

/-- After the first meeting, a rooted triple has three marks. A quartet
either brings both pairs together, or has three marks until the fourth
arrives along with its neutral lineages. -/
inductive Crown
  | triple (path : Path)
  | balanced (path : Path)
  | sequential (before : Path) (neutral : ℕ) (after : Path)

def Crown.marks : Crown → ℕ
  | .triple _ => 3
  | .balanced _ => 4
  | .sequential .. => 3

def crown (d : Horizon) : Crown → Value
  | .triple s => trace N (reward (m := 3) u) s (finish N u 3 d)
  | .balanced s => trace N (reward (m := 4) u) s (finish N u 4 d)
  | .sequential a k b => trace N (reward (m := 3) u) a
      (addLineages (k+1) (trace N (reward (m := 4) u) b (finish N u 4 d)))

theorem crown_symmetric (d : Horizon) (c : Crown) : Symmetric (crown N u d c) := by
  cases c with
  | triple s =>
    exact (finish_symmetric N u (.inl rfl) d).trace N u (.inl rfl) s
  | balanced s =>
    exact (finish_symmetric N u (.inr rfl) d).trace N u (.inr rfl) s
  | sequential a k b =>
    exact (((finish_symmetric N u (.inr rfl) d).trace N u (.inr rfl) b).addLineages (k+1)).trace
      N u (.inl rfl) a

theorem crown_all (c : Crown) : (crown N u .unbounded c).full = fun _ => 1 := by
  cases c with
  | triple s => rw [crown,trace_full]; exact through_const N s 1
  | balanced s => rw [crown,trace_full]; exact through_const N s 1
  | sequential a k b =>
    simp only [crown,trace_full,addLineages,finish,terminal,Bool.false_eq_true,ite_false,through_const]

/-- Positive probability of meeting a finite deadline, however many
neutral lineages arrive. -/
theorem completion_positive (d : Horizon) (l r : Limb) (c : Crown) :
    0 < (limbs N u l r (crown N u d c)).full l.initial :=
  limbs_positive N u l r (crown_symmetric N u d c)

theorem daughter_weighted (d : Horizon) (l r : Limb) (c : Crown) (hu : u ≠ .xy) :
    (1 - Real.exp (-distance l r)) * (limbs N u l r (crown N u d c)).full l.initial ≤
      (limbs N u l r (crown N u d c)).score l.initial := by
  have h := gap_bound N hu l r (crown_symmetric N u d c)
  exact (le_div_iff₀ (completion_positive N u d l r c)).mp h

theorem daughter_bound (d : Horizon) (l r : Limb) (c : Crown) (hu : u ≠ .xy) :
    1 - Real.exp (-distance l r) ≤ gap N u l r (crown N u d c) :=
  gap_bound N hu l r (crown_symmetric N u d c)

theorem ordinary_exact (l r : Limb) (c : Crown) (hu : u ≠ .xy) :
    gap N u l r (crown N u .unbounded c) = 1 - Real.exp (-distance l r) :=
  gap_exact N hu l r (crown_symmetric N u _ _) (crown_all _ _ _)

end LocusQuartets.Kingman.Bounded
