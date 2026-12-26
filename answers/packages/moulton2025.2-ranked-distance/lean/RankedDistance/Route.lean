module
public import RankedDistance.Connect
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

abbrev Ranks (n : ℕ) := Finset (Fin n)
abbrev Tally (n : ℕ) := Fin n → ℕ

def unitAt (i : Fin n) : Tally n := fun j => if j = i then 1 else 0
def mismatch (X Y : Chain n) : Tally n := fun i => if X i = Y i then 0 else 1

def localPath (I : Ranks n) (X : Chain n) :=
  ∀ i ∈ I, ∀ j ∈ I, j.val = i.val+1 → Step (X i) (X j)

def matchesOn (I : Ranks n) (X Y : Chain n) := ∀ i ∈ I, X i = Y i

def changed (I : Ranks n) (Y Z : Chain n) (a : Fin n) :=
  a ∈ I ∧ Y a ≠ Z a ∧ ∀ i ∈ I, i ≠ a → Y i = Z i

inductive Route (I : Ranks n) (X : Chain n) : Tally n → Chain n → Prop where
  | nil {Y : Chain n} (v : localPath I X) (t : matchesOn I X Y) : Route I X 0 Y
  | snoc {d : Tally n} {Y Z : Chain n} {a : Fin n} (q : Route I X d Y) (m : changed I Y Z a) (v : localPath I Z) :
      Route I X (d + unitAt a) Z

variable {I J : Ranks n} {Z V : Chain n} {d e : Tally n} {i : Fin n}

theorem localPath.copy (v : localPath I X) (h : matchesOn I X Y) : localPath I Y := by
  intro i l j r g
  rw [← h i l,← h j r]
  exact v i l j r g

theorem localPath.cut (v : localPath I X) (h : J ⊆ I) : localPath J X :=
  fun _ i _ j => v _ (h i) _ (h j)

theorem Route.last (r : Route I X d Y) : localPath I Y := by
  cases r with
  | nil v t => exact v.copy t
  | snoc _ _ v => exact v

theorem Route.changeEnd (r : Route I X d Y) (h : matchesOn I Y Z) : Route I X d Z := by
  have v := r.last.copy h
  cases r with
  | nil l t => exact .nil l (fun i a => (t i a).trans (h i a))
  | @snoc d U _ a p m _ =>
    exact .snoc p ⟨m.1,by rw [← h _ m.1];exact m.2.1,
      fun i j k => (m.2.2 i j k).trans (h i j)⟩ v

theorem Route.cut (r : Route I X d Y) (h : J ⊆ I) :
    ∃ e, Route J X e Y ∧ ∀ i ∈ J, e i = d i := by
  induction r with
  | nil v t => exact ⟨_,.nil (v.cut h) (fun i j => t i (h j)),fun _ _ => rfl⟩
  | @snoc d Y Z a p m v ih =>
    obtain ⟨e,w,f⟩ := ih
    by_cases j : a ∈ J
    · refine ⟨_,.snoc w (a := a) ⟨j,m.2.1,fun i l => m.2.2 i (h l)⟩ (v.cut h),?_⟩
      intro i l
      simp [f i l]
    have z (i) (l : i ∈ J) : i ≠ a := fun t => j (t ▸ l)
    refine ⟨_,w.changeEnd (fun i l => m.2.2 i (h l) (z i l)),?_⟩
    intro i l
    simp [unitAt,z i l,f i l]

theorem Route.zero (r : Route I X d Y) (l : i ∈ I) (h : d i = 0) : X i = Y i := by
  induction r with
  | nil _ t => exact t i l
  | @snoc d Y Z a _ m _ ih =>
    by_cases u : i = a
    · simp [unitAt,u] at h
    simp [unitAt,u] at h
    exact (ih h).trans (m.2.2 _ l u)

theorem Route.once (r : Route I X d Y) (l : i ∈ I) (h : d i = 1) : X i ≠ Y i := by
  induction r with
  | nil => simp at h
  | @snoc d Y Z a p m _ ih =>
    by_cases u : i = a
    · subst a
      simp [unitAt] at h
      rw [p.zero l h]
      exact m.2.1
    simp [unitAt,u] at h
    rw [← m.2.2 _ l u]
    exact ih h

theorem Route.minimum (r : Route I X d Y) (l : i ∈ I) : mismatch X Y i ≤ d i := by
  unfold mismatch
  by_cases h : d i = 0
  · simp [r.zero l h]
  split <;> omega

theorem Route.tight (r : Route I X d Y) (l : i ∈ I) (h : d i ≤ 1) : mismatch X Y i = d i := by
  by_cases k : d i = 0
  · simp [mismatch,r.zero l k,k]
  have t : d i = 1 := by omega
  simp [mismatch,r.once l t,t]

theorem unit_sum (h : i ∈ I) : ∑ j ∈ I, unitAt i j = 1 := by simp [unitAt,h]

theorem tally_succ (d : Tally n) (h : i ∈ I) :
    (∑ j ∈ I, (d + unitAt i) j) = (∑ j ∈ I, d j)+1 := by
  simp only [Pi.add_apply,sum_add_distrib,unit_sum h]

theorem total_mismatch (X Y : Chain n) : ∑ i, mismatch X Y i = hamming X Y := by
  have e (i : Fin n) : mismatch X Y i = if X i ≠ Y i then 1 else 0 := by
    by_cases h : X i = Y i <;> simp [mismatch,h]
  simp only [hamming,e,sum_boole,Nat.cast_id]

end RankedDistance
