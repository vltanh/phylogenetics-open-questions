module
public import WatermanScan.Defs
@[expose] public noncomputable section
namespace WatermanScan

/-- Exact accounting for an unrestricted original Reach path. -/
structure PathSummary (m i j : ℕ) (c : ℤ) where
  vertical : List ℕ
  horizontal : List ℕ
  positions : List ℕ
  vertical_pos : ∀ d ∈ vertical, 0 < d
  horizontal_pos : ∀ d ∈ horizontal, 0 < d
  left : i = positions.length+vertical.sum
  right : j = positions.length+horizontal.sum
  cost : c = (positions.map (sub m)).sum+(vertical.map (gap m)).sum+(horizontal.map (gap m)).sum
  bounded : ∀ r ∈ positions, 1 ≤ r ∧ r ≤ j
  distinct : positions.Nodup
  no_horizontal : horizontal.length = 0 → positions = List.range' 1 j
  one_horizontal : horizontal.length = 1 → ∃ a d q : ℕ,
    horizontal = [d] ∧ positions = List.range' 1 a ++ List.range' (a+d+1) q ∧ j = a+d+q

theorem summarize_path {m i j : ℕ} {c : ℤ} (path : Reach m i j c) :
    Nonempty (PathSummary m i j c) := by
  induction path with
  | start =>
    refine ⟨⟨[],[],[],?_,?_,rfl,rfl,rfl,?_,by simp,?_,?_⟩⟩
    · simp
    · simp
    · simp
    · simp
    · simp
  | @diagonal i j c path ih =>
    obtain ⟨S⟩ := ih
    have left := S.left
    have right := S.right
    refine ⟨⟨S.vertical,S.horizontal,S.positions++[j+1],S.vertical_pos,S.horizontal_pos,
      ?_,?_,?_,?_,?_,?_,?_⟩⟩
    · simp only [List.length_append,List.length_singleton]; omega
    · simp only [List.length_append,List.length_singleton]; omega
    · simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
      linarith [S.cost]
    · intro r hr
      rcases List.mem_append.mp hr with old | fresh
      · have h := S.bounded r old; omega
      · have eq : r = j+1 := by simpa using fresh
        omega
    · apply List.nodup_append.mpr
      refine ⟨S.distinct,by simp,?_⟩
      intro r hr s hs eq
      have h := S.bounded r hr
      have equal : s = j+1 := by simpa using hs
      omega
    · intro none
      rw [S.no_horizontal none]
      simpa [Nat.add_comm] using (List.range'_1_concat (s := 1) (n := j)).symm
    · intro one
      obtain ⟨a,d,q,hd,hp,hj⟩ := S.one_horizontal one
      refine ⟨a,d,q+1,hd,?_,by omega⟩
      rw [hp,List.append_assoc]
      have eq : j+1 = a+d+1+q := by omega
      rw [eq,← List.range'_1_concat]
  | @vertical i j d c path positive ih =>
    obtain ⟨S⟩ := ih
    have left := S.left
    have right := S.right
    refine ⟨⟨S.vertical++[d],S.horizontal,S.positions,?_,S.horizontal_pos,
      ?_,S.right,?_,S.bounded,S.distinct,S.no_horizontal,S.one_horizontal⟩⟩
    · intro e he
      rcases List.mem_append.mp he with old | fresh
      · exact S.vertical_pos e old
      · have eq : e = d := by simpa using fresh
        simpa [eq] using positive
    · simp only [List.sum_append,List.sum_singleton]; omega
    · simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
      linarith [S.cost]
  | @horizontal i j d c path positive ih =>
    obtain ⟨S⟩ := ih
    have left := S.left
    have right := S.right
    refine ⟨⟨S.vertical,S.horizontal++[d],S.positions,S.vertical_pos,?_,S.left,
      ?_,?_,?_,S.distinct,?_,?_⟩⟩
    · intro e he
      rcases List.mem_append.mp he with old | fresh
      · exact S.horizontal_pos e old
      · have eq : e = d := by simpa using fresh
        simpa [eq] using positive
    · simp only [List.sum_append,List.sum_singleton]; omega
    · simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
      linarith [S.cost]
    · intro r hr
      have h := S.bounded r hr
      omega
    · simp
    · intro one
      have no : S.horizontal.length = 0 := by simpa using one
      have empty : S.horizontal = [] := List.length_eq_zero_iff.mp no
      refine ⟨j,d,0,?_,?_,by omega⟩
      · simp [empty]
      · simp [S.no_horizontal no]

end WatermanScan
