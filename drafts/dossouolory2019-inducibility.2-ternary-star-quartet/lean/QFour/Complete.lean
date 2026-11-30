import QFour.Branches

namespace QFour

theorem leaves_complete (h : ℕ) : leaves (complete h)=3^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [complete,leaves,ih,pow_succ]
    omega

theorem complete_perfect (h : ℕ) : Perfect (complete h) := by
  induction h with
  | zero => trivial
  | succ h ih => simp [complete,Perfect,ih]

theorem perfect_has_height : ∀ T : Tree, Perfect T → ∃ h, T=complete h := by
  intro T
  induction T with
  | leaf => intro _; exact ⟨0,rfl⟩
  | fork a b ia ib => intro hp; exact False.elim hp
  | triple a b c ia ib ic =>
    rintro ⟨hpa,hpb,hpc,hab,hac⟩
    obtain ⟨i,hi⟩ := ia hpa
    obtain ⟨j,hj⟩ := ib hpb
    obtain ⟨k,hk⟩ := ic hpc
    have hij : i=j := Nat.pow_right_injective (by norm_num : 2≤(3:ℕ))
      (by simpa [hi,hj,leaves_complete] using hab)
    have hik : i=k := Nat.pow_right_injective (by norm_num : 2≤(3:ℕ))
      (by simpa [hi,hk,leaves_complete] using hac)
    subst j
    subst k
    exact ⟨i+1,by rw [hi,hj,hk]; rfl⟩

theorem perfect_iff_complete (T : Tree) : Perfect T ↔ ∃ h, T=complete h := by
  constructor
  · exact perfect_has_height T
  · rintro ⟨h,rfl⟩
    exact complete_perfect h

theorem perfect_eq_of_leaves_eq {A B : Tree} (hA : Perfect A) (hB : Perfect B)
    (hn : leaves A=leaves B) : A=B := by
  obtain ⟨i,rfl⟩ := perfect_has_height A hA
  obtain ⟨j,rfl⟩ := perfect_has_height B hB
  have hij : i=j := Nat.pow_right_injective (by norm_num : 2≤(3:ℕ))
    (by simpa [leaves_complete] using hn)
  rw [hij]

theorem stars_complete (h : ℕ) :
    stars (complete h)=((leaves (complete h) : ℝ)^3-(leaves (complete h) : ℝ))/24 := by
  induction h with
  | zero => norm_num [complete,stars,leaves]
  | succ h ih =>
    simp only [complete,stars,leaves,Nat.cast_add,ih]
    ring

theorem copies_complete (h : ℕ) :
    copies (complete h)=(leaves (complete h) : ℝ)^4/312-
      (leaves (complete h) : ℝ)^2/24+(leaves (complete h) : ℝ)/26 := by
  induction h with
  | zero => norm_num [complete,copies,leaves]
  | succ h ih =>
    simp only [complete,copies,leaves,Nat.cast_add,ih,stars_complete]
    ring

theorem extremal_leaves (h : ℕ) : leaves (extremalTree h)=4*3^h := by
  simp only [extremalTree,leaves,leaves_complete]
  omega

theorem extremal_copies (h : ℕ) :
    copies (extremalTree h)=upper (leaves (extremalTree h) : ℝ) := by
  simp only [extremalTree,copies,leaves,Nat.cast_add,copies_complete,stars_complete,stars,upper]
  ring

theorem extremal_centre_total (h : ℕ) : total (extremalCentre h)=4*3^h := by
  simp only [extremalCentre,total,branches,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,leaves_complete]
  omega

theorem extremal_centre_value (h : ℕ) :
    value (extremalCentre h)=upper (total (extremalCentre h) : ℝ) := by
  simp [extremalCentre,value,total,contribution,copies_complete,stars_complete,upper,Nat.cast_add]
  ring

end QFour

