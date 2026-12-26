import DirectSum

/-! An exact four-parameter example on two actual eight-letter strings.
All finite certificates below reduce in Lean's kernel. -/
namespace ParametricAlignment.DNA
open List
open DirectSum

inductive Base where
  | A | C | G | T
  deriving DecidableEq, Repr
open Base

def x : List Base := [A,T,A,C,T,C,G,T]
def y : List Base := [T,A,A,T,C,C,T,G]

def choices (a c g : Base) : List Base := [a,A,c,C,g]

private def subs : List Base → List (List Base)
  | [] => [[]]
  | a :: s => subs s ++ (subs s).map (a :: ·)

private theorem mem_subs {z s : List Base} (h : z <+ s) : z ∈ subs s := by
  induction h with
  | slnil => decide
  | cons a _ ih => exact mem_append_left _ ih
  | cons₂ a _ ih => exact mem_append_right _ (mem_map.mpr ⟨_, ih, rfl⟩)

def corners : List (List Base) :=
  [A,T].flatMap fun a => [C,T].flatMap fun c => [G,T].map (choices a c)

private def covers (u v : List Base) : Prop :=
  v.count A ≤ u.count A ∧ v.count C ≤ u.count C ∧
  v.count G ≤ u.count G ∧ v.count T ≤ u.count T

private instance (u v : List Base) : Decidable (covers u v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

set_option maxRecDepth 8000 in
private theorem certificate : ∀ z ∈ subs x, z <+ y → ∃ u ∈ corners, covers u z := by decide

private theorem feasible : ∀ u ∈ corners, u <+ x ∧ u <+ y := by decide

private theorem by_counts (w : Base → Nat) (s : List Base) :
    mass w s = s.count A * w A + s.count C * w C + s.count G * w G + s.count T * w T := by
  induction s with
  | nil => simp [mass]
  | cons b s ih => cases b <;> simp [mass, count_cons, ih, Nat.succ_mul] <;> omega

private theorem covers_le (w : Base → Nat) {u v : List Base} (h : covers u v) :
    mass w v ≤ mass w u := by
  obtain ⟨ha,hc,hg,ht⟩ := h
  rw [by_counts w v, by_counts w u]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hc))
    (Nat.mul_le_mul_right _ hg)) (Nat.mul_le_mul_right _ ht)

private def heavier (w : Base → Nat) (a : Base) := if w T ≤ w a then a else T

private theorem chosen (w : Base → Nat) (a : Base) :
    w (heavier w a) = max (w a) (w T) ∧ heavier w a ∈ [a,T] := by
  unfold heavier
  split <;> rename_i h
  · simp [Nat.max_eq_left h]
  · simp [Nat.max_eq_right (by omega : w a ≤ w T)]

/-- All four nucleotide weights are independent. The sign of each of
three comparisons to T can be prescribed independently on the positive cone. -/
theorem eight_base_formula (w : Base → Nat) : Optimal w x y
    (w A + w C + max (w A) (w T) + max (w C) (w T) + max (w G) (w T)) := by
  constructor
  · intro z hx hy
    obtain ⟨u, hu, hzu⟩ := certificate z (mem_subs hx) hy
    have h := covers_le w hzu
    change u ∈ [_,_,_,_,_,_,_,_] at hu
    simp only [mem_cons, not_mem_nil, or_false] at hu
    rcases hu with h1|h1|h1|h1|h1|h1|h1|h1 <;> subst u <;>
      simp [choices, mass] at h <;> omega
  · let u := choices (heavier w A) (heavier w C) (heavier w G)
    have ha := chosen w A
    have hc := chosen w C
    have hg := chosen w G
    have hm : u ∈ corners := by
      simp only [corners, List.mem_flatMap, List.mem_map]
      exact ⟨_,ha.2,_,hc.2,_,hg.2,rfl⟩
    obtain ⟨hx,hy⟩ := feasible u hm
    exact ⟨u,hx,hy,by simp [u, choices, mass, ha.1, hc.1, hg.1]; omega⟩

end ParametricAlignment.DNA
