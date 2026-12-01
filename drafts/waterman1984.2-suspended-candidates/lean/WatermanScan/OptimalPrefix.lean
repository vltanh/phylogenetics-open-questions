module
public import WatermanScan.Feasible
public import WatermanScan.PathPotential
@[expose] public noncomputable section
namespace WatermanScan

theorem first_potential_upper (m i h : ℕ) (hm : 0 < m) (lo : 10*m ≤ i) (hh : h ≤ 2*m) :
    «prefix» m h+gap m (i-h)-slope m*((i:ℤ)+h) ≤ opener m := by
  have lt : h < i := by omega
  have nz : i-h ≠ 0 := by omega
  simp only [«prefix»,gap,if_neg nz,Nat.cast_sub lt.le]
  split <;> (try dsimp [shock]) <;> nlinarith [sq_nonneg ((i:ℤ)-h),Nat.cast_nonneg (α := ℤ) m,Nat.cast_nonneg (α := ℤ) h,mul_nonneg (show 0 ≤ (m:ℤ) by positivity) (show 0 ≤ (h:ℤ) by positivity)]

theorem second_potential_upper (m i j h : ℕ) (hm : 0 < m) (lo : 10*m ≤ i)
    (hh : h ≤ 2*m) (past : 2*m < j) :
    «prefix» m h+gap m (i-h)+gap m (j-h)-slope m*((i:ℤ)+j) ≤ 2*opener m := by
  have lt : h < i := by omega
  have ltj : h < j := by omega
  have nz : i-h ≠ 0 := by omega
  have nzj : j-h ≠ 0 := by omega
  simp only [«prefix»,gap,if_neg nz,if_neg nzj,Nat.cast_sub lt.le,Nat.cast_sub ltj.le]
  split <;> (try dsimp [shock]) <;> nlinarith [sq_nonneg ((i:ℤ)-h),sq_nonneg ((j:ℤ)-h),mul_nonneg (show 0 ≤ (m:ℤ) by positivity) (show 0 ≤ (h:ℤ) by positivity)]

theorem single_gap_cost {m i h : ℕ} {c : ℤ} (S : PathSummary m i h c)
    (hm : 0 < m) (lo : 10*m ≤ i) (hh : h ≤ 2*m) (few : S.runs ≤ 1) :
    c = «prefix» m h+gap m (i-h) := by
  have vert := path_has_vertical S (by omega)
  have vlen : S.vertical.length = 1 := by dsimp [PathSummary.runs] at few; omega
  have hlen : S.horizontal.length = 0 := by dsimp [PathSummary.runs] at few; omega
  obtain ⟨v,vEq⟩ := List.length_eq_one_iff.mp vlen
  have hEq := List.length_eq_zero_iff.mp hlen
  have pEq := S.no_horizontal hlen
  have left := S.left
  have cost := S.cost
  rw [vEq,pEq] at left
  simp only [List.length_range',List.sum_singleton] at left
  have vsub : v = i-h := by omega
  rw [vEq,hEq,pEq] at cost
  simpa only [prefix_sum m h hm hh,vsub,List.map_singleton,List.sum_singleton,
    List.map_nil,List.sum_nil,add_zero] using cost

theorem first_prefix_le (m i h : ℕ) (hm : 0 < m) (lo : 10*m ≤ i) (hi : i ≤ 11*m)
    (hh : h ≤ 2*m) {c : ℤ} (path : Reach m i h c) :
    «prefix» m h+gap m (i-h) ≤ c := by
  obtain ⟨S⟩ := summarize_path path
  by_cases many : 2 ≤ S.runs
  · have lower := too_many_runs S hm (by omega) (by omega) 1 many
    have upper := first_potential_upper m i h hm lo hh
    norm_num only [Nat.cast_one,one_mul] at lower
    omega
  · have eq := single_gap_cost S hm lo hh (by omega)
    exact eq.ge

theorem first_prefix_optimum (m i h : ℕ) (hm : 0 < m) (lo : 10*m ≤ i) (hi : i ≤ 11*m)
    (hh : h ≤ 2*m) : optimum m i h = «prefix» m h+gap m (i-h) := by
  apply IsLeast.csInf_eq
  exact ⟨first_prefix_feasible m i h hm lo hh,fun c hc => first_prefix_le m i h hm lo hi hh hc⟩

theorem no_later_positions {m : ℕ} {xs : List ℕ} (zero : laterCount m xs = 0) :
    ∀ r ∈ xs, r ≤ 2*m := by
  have no := List.countP_eq_zero.mp zero
  intro r hr
  have := no r hr
  simpa only [decide_eq_true_eq,not_lt] using this

theorem two_gap_cost {m i j : ℕ} {c : ℤ} (S : PathSummary m i j c)
    (hm : 0 < m) (lo : 10*m ≤ i) (hj : j ≤ 9*m) (past : 2*m < j)
    (few : S.runs ≤ 2) (zero : laterCount m S.positions = 0) :
    ∃ h ≤ 2*m, c = «prefix» m h+gap m (i-h)+gap m (j-h) := by
  have vert := path_has_vertical S (by omega)
  have noLate := no_later_positions zero
  have hpos : 1 ≤ S.horizontal.length := by
    by_contra neg
    have len : S.horizontal.length = 0 := by omega
    have eq := S.no_horizontal len
    have mem : j ∈ S.positions := by
      rw [eq]
      simp only [List.mem_range'_1]
      omega
    have := noLate j mem
    omega
  have vlen : S.vertical.length = 1 := by dsimp [PathSummary.runs] at few; omega
  have hlen : S.horizontal.length = 1 := by dsimp [PathSummary.runs] at few; omega
  obtain ⟨v,vEq⟩ := List.length_eq_one_iff.mp vlen
  obtain ⟨a,d,q,hEq,pEq,rightShape⟩ := S.one_horizontal hlen
  have qzero : q = 0 := by
    by_contra neg
    have mem : j ∈ S.positions := by
      rw [pEq]
      apply List.mem_append_right
      simp only [List.mem_range'_1]
      omega
    have := noLate j mem
    omega
  have posEq : S.positions = List.range' 1 a := by simpa [qzero] using pEq
  have small : a ≤ 2*m := by
    by_cases azero : a = 0
    · omega
    · have mem : a ∈ S.positions := by rw [posEq]; simp only [List.mem_range'_1]; omega
      exact noLate a mem
  have left := S.left
  rw [vEq,posEq] at left
  simp only [List.length_range',List.sum_singleton] at left
  have vsub : v = i-a := by omega
  have dsub : d = j-a := by omega
  have cost := S.cost
  rw [vEq,hEq,posEq] at cost
  exact ⟨a,small,by simpa only [prefix_sum m a hm small,vsub,dsub,List.map_singleton,List.sum_singleton] using cost⟩

def CandidateSet (m i j : ℕ) : Set ℤ :=
  {c | ∃ h ≤ 2*m, c = «prefix» m h+gap m (i-h)+gap m (j-h)}

theorem candidate_least (m i j : ℕ) : ∃ v, IsLeast (CandidateSet m i j) v := by
  let f := fun h => «prefix» m h+gap m (i-h)+gap m (j-h)
  let s := (Finset.range (2*m+1)).image f
  have ne : s.Nonempty := ⟨f 0,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩⟩
  refine ⟨s.min' ne,?_,?_⟩
  · obtain ⟨h,hh,eq⟩ := Finset.mem_image.mp (s.min'_mem ne)
    exact ⟨h,by have := Finset.mem_range.mp hh; omega,eq.symm⟩
  · rintro c ⟨h,hh,rfl⟩
    exact s.min'_le _ (Finset.mem_image.mpr ⟨h,Finset.mem_range.mpr (by omega),rfl⟩)

theorem second_prefix_least (m i j : ℕ) (hm : 0 < m) (lo : 10*m ≤ i) (hi : i ≤ 11*m)
    (past : 2*m < j) (hj : j ≤ 9*m) : IsLeast (CandidateSet m i j) (optimum m i j) := by
  obtain ⟨v,least⟩ := candidate_least m i j
  obtain ⟨h,hh,veq⟩ := least.1
  have feasible : Reach m i j v := by rw [veq]; exact second_prefix_feasible m i j h hm lo hh past
  have vBound : v-slope m*((i:ℤ)+j) ≤ 2*opener m := by
    rw [veq]
    exact second_potential_upper m i j h hm lo hh past
  have paths : IsLeast {c : ℤ | Reach m i j c} v := by
    refine ⟨feasible,?_⟩
    intro c path
    obtain ⟨S⟩ := summarize_path path
    by_cases many : 3 ≤ S.runs
    · have lower := too_many_runs S hm (by omega) (by omega) 2 many
      norm_num only [Nat.cast_ofNat] at lower
      omega
    · by_cases late : 1 ≤ laterCount m S.positions
      · have lower := expensive_diagonal S hm (by omega) (by omega) (by omega) late
        omega
      · obtain ⟨a,ha,eq⟩ := two_gap_cost S hm lo hj past (by omega) (by omega)
        exact least.2 ⟨a,ha,eq⟩
  have eq : optimum m i j = v := paths.csInf_eq
  rwa [eq]

/-- **Lemma 1** (`lem:cost`). Minimum over all unrestricted block-gap paths. -/
theorem prefix_paths (m i : ℕ) (hm : 0< m) (lo : 10*m≤ i) (hi : i≤11*m) :
    (∀ h, h≤2*m → optimum m i h=«prefix» m h+gap m (i-h)) ∧
    (∀ j, 2*m< j → j≤9*m →
      IsLeast {c : ℤ | ∃ h : ℕ, h≤2*m ∧ c=«prefix» m h+gap m (i-h)+gap m (j-h)}
        (optimum m i j)) := by
  exact ⟨fun h hh => first_prefix_optimum m i h hm lo hi hh,
    fun j past hj => second_prefix_least m i j hm lo hi past hj⟩


end WatermanScan
