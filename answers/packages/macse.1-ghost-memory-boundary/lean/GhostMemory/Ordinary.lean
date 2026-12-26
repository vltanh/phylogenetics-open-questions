import GhostMemory.Defs

/-!
The exact nonghost boundary.  Under double-gap erasure, the pair memory is
determined by comparisons of the rows' last-residue timestamps.  Conversely,
every such timestamp comparison is realized by a ghost-free column history.
No enumeration of ordered partitions is used in this file.
-/
namespace GhostMemory

def Ordinary {n : ℕ} (c : Column n) : Prop :=
  ∀ i, c i ≠ .ghost

def OrdinaryHistory {n : ℕ} (h : List (Column n)) : Prop :=
  ∀ c ∈ h, Ordinary c

def timeMode (a b : ℕ) : Mode :=
  if a = b then .base else if b < a then .left else .right

def timeState {n : ℕ} (τ : Fin n → ℕ) : State n :=
  fun p => timeMode (τ p.val.1) (τ p.val.2)

def stamp {n : ℕ} (t : ℕ) (τ : Fin n → ℕ) (c : Column n) : Fin n → ℕ :=
  fun i => if c i = .residue then t else τ i

def timestampsFrom {n : ℕ} (t : ℕ) (τ : Fin n → ℕ) :
    List (Column n) → Fin n → ℕ
  | [] => τ
  | c :: cs => timestampsFrom (t + 1) (stamp t τ c) cs

theorem timeMode_left_iff (a b : ℕ) :
    timeMode a b = .left ↔ b < a := by
  unfold timeMode
  split_ifs <;> simp_all <;> omega

theorem timeMode_right_iff (a b : ℕ) :
    timeMode a b = .right ↔ a < b := by
  unfold timeMode
  split_ifs <;> simp_all <;> omega

theorem timeMode_base_iff (a b : ℕ) :
    timeMode a b = .base ↔ a = b := by
  unfold timeMode
  split_ifs <;> simp_all

theorem ordinary_pair_timestamp (a b : Cell) (ha : a ≠ .ghost)
    (hb : b ≠ .ghost) (x y t : ℕ) (hx : x < t) (hy : y < t) :
    (pairEvent a b).getD (timeMode x y) =
      timeMode (if a = .residue then t else x)
        (if b = .residue then t else y) := by
  cases a <;> cases b <;>
    simp_all [pairEvent, timeMode, ne_of_lt hx, ne_of_gt hx,
      ne_of_lt hy, ne_of_gt hy, not_lt_of_ge (le_of_lt hx),
      not_lt_of_ge (le_of_lt hy)]

theorem ordinary_step {n : ℕ} (c : Column n) (τ : Fin n → ℕ) (t : ℕ)
    (hc : Ordinary c) (ht : ∀ i, τ i < t) :
    step (timeState τ) c = timeState (stamp t τ c) := by
  funext p
  exact ordinary_pair_timestamp (c p.val.1) (c p.val.2)
    (hc p.val.1) (hc p.val.2) (τ p.val.1) (τ p.val.2) t
    (ht p.val.1) (ht p.val.2)

theorem stamp_lt_succ {n : ℕ} (c : Column n) (τ : Fin n → ℕ) (t : ℕ)
    (ht : ∀ i, τ i < t) :
    ∀ i, stamp t τ c i < t + 1 := by
  intro i
  have hi := ht i
  unfold stamp
  split_ifs <;> omega

theorem ordinary_run {n : ℕ} (cs : List (Column n)) :
    ∀ (t : ℕ) (τ : Fin n → ℕ), OrdinaryHistory cs →
      (∀ i, τ i < t) →
      run (timeState τ) cs = timeState (timestampsFrom t τ cs) := by
  induction cs with
  | nil =>
      intro t τ hh ht
      rfl
  | cons c cs ih =>
      intro t τ hh ht
      have hc : Ordinary c := hh c (by simp)
      have hcs : OrdinaryHistory cs := by
        intro d hd
        exact hh d (by simp [hd])
      simp only [run, timestampsFrom]
      rw [ordinary_step c τ t hc ht]
      exact ih (t + 1) (stamp t τ c) hcs (stamp_lt_succ c τ t ht)

theorem ordinary_initial_run {n : ℕ} (cs : List (Column n))
    (hh : OrdinaryHistory cs) :
    run initial cs = timeState (timestampsFrom 1 (fun _ => 0) cs) := by
  have hz : timeState (fun _ : Fin n => 0) = initial := by
    funext p
    simp [timeState, timeMode, initial]
  rw [← hz]
  exact ordinary_run cs 1 (fun _ => 0) hh (by intro i; omega)

private theorem ordinary_run_append {n : ℕ} (q : State n)
    (a b : List (Column n)) :
    run q (a ++ b) = run (run q a) b := by
  induction a generalizing q with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.cons_append, run]
      exact ih (step q c)

/-- A literal ordinary column assigning timestamp `t` to its chosen rows. -/
def clockColumn {n : ℕ} (τ : Fin n → ℕ) (t : ℕ) : Column n :=
  fun i => if τ i = t then .residue else .gap

def clockHistory {n : ℕ} (τ : Fin n → ℕ) : ℕ → List (Column n)
  | 0 => []
  | b + 1 => clockHistory τ b ++ [clockColumn τ (b + 1)]

def clippedTime {n : ℕ} (τ : Fin n → ℕ) (b : ℕ) : Fin n → ℕ :=
  fun i => if τ i ≤ b then τ i else 0

theorem clockColumn_ordinary {n : ℕ} (τ : Fin n → ℕ) (t : ℕ) :
    Ordinary (clockColumn τ t) := by
  intro i
  unfold clockColumn
  split_ifs <;> simp

theorem clockHistory_ordinary {n : ℕ} (τ : Fin n → ℕ) (b : ℕ) :
    OrdinaryHistory (clockHistory τ b) := by
  induction b with
  | zero => simp [OrdinaryHistory, clockHistory]
  | succ b ih =>
      intro c hc
      simp only [clockHistory, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | hc
      · exact ih c hc
      · subst c
        exact clockColumn_ordinary τ (b + 1)

theorem clippedTime_bound {n : ℕ} (τ : Fin n → ℕ) (b : ℕ) :
    ∀ i, clippedTime τ b i < b + 1 := by
  intro i
  unfold clippedTime
  split_ifs <;> omega

theorem clock_stamp {n : ℕ} (τ : Fin n → ℕ) (b : ℕ) :
    stamp (b + 1) (clippedTime τ b) (clockColumn τ (b + 1)) =
      clippedTime τ (b + 1) := by
  funext i
  by_cases h : τ i = b + 1
  · simp [stamp, clockColumn, clippedTime, h]
  · by_cases hle : τ i ≤ b
    · have hle' : τ i ≤ b + 1 := by omega
      simp [stamp, clockColumn, clippedTime, h, hle, hle']
    · have hle' : ¬ τ i ≤ b + 1 := by omega
      simp [stamp, clockColumn, clippedTime, h, hle, hle']

theorem clockHistory_run {n : ℕ} (τ : Fin n → ℕ) (b : ℕ) :
    run initial (clockHistory τ b) = timeState (clippedTime τ b) := by
  induction b with
  | zero =>
      have hz : clippedTime τ 0 = fun _ => 0 := by
        funext i
        unfold clippedTime
        split_ifs <;> omega
      simp only [clockHistory, run, hz]
      funext p
      simp [timeState, timeMode, initial]
  | succ b ih =>
      rw [clockHistory, ordinary_run_append, ih]
      simp only [run]
      rw [ordinary_step (clockColumn τ (b + 1)) (clippedTime τ b) (b + 1)
        (clockColumn_ordinary τ (b + 1)) (clippedTime_bound τ b)]
      rw [clock_stamp]

theorem ordinary_timeState_reachable {n : ℕ} (τ : Fin n → ℕ) (b : ℕ)
    (hb : ∀ i, τ i ≤ b) :
    run initial (clockHistory τ b) = timeState τ := by
  rw [clockHistory_run]
  have heq : clippedTime τ b = τ := by
    funext i
    simp [clippedTime, hb i]
  rw [heq]

/-- Exactly the timestamp comparison states are reachable without ghosts. -/
theorem ordinary_reachable_iff {n : ℕ} (q : State n) :
    (∃ h, OrdinaryHistory h ∧ run initial h = q) ↔
      ∃ τ : Fin n → ℕ, timeState τ = q := by
  constructor
  · rintro ⟨h, ho, hq⟩
    exact ⟨timestampsFrom 1 (fun _ => 0) h,
      (ordinary_initial_run h ho).symm.trans hq⟩
  · rintro ⟨τ, hq⟩
    let b := Finset.univ.sup τ
    have hb : ∀ i, τ i ≤ b := by
      intro i
      exact Finset.le_sup (Finset.mem_univ i)
    exact ⟨clockHistory τ b, clockHistory_ordinary τ b,
      (ordinary_timeState_reachable τ b hb).trans hq⟩

theorem timeState_no_strict_cycle {n : ℕ} (τ : Fin n → ℕ)
    (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    ¬ (timeState τ ⟨(i, j), hij⟩ = .left ∧
      timeState τ ⟨(j, k), hjk⟩ = .left ∧
      timeState τ ⟨(i, k), lt_trans hij hjk⟩ = .right) := by
  rintro ⟨ha, hb, hc⟩
  have ha' : τ j < τ i := (timeMode_left_iff (τ i) (τ j)).mp ha
  have hb' : τ k < τ j := (timeMode_left_iff (τ j) (τ k)).mp hb
  have hc' : τ i < τ k := (timeMode_right_iff (τ i) (τ k)).mp hc
  omega

theorem ordinary_no_strict_cycle {n : ℕ} (h : List (Column n))
    (ho : OrdinaryHistory h) (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    ¬ (run initial h ⟨(i, j), hij⟩ = .left ∧
      run initial h ⟨(j, k), hjk⟩ = .left ∧
      run initial h ⟨(i, k), lt_trans hij hjk⟩ = .right) := by
  rw [ordinary_initial_run h ho]
  exact timeState_no_strict_cycle _ i j k hij hjk

end GhostMemory
