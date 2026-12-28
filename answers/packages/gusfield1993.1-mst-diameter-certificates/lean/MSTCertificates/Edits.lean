import MSTCertificates.EditDefs
import MSTCertificates.Stars
import MSTCertificates.Images

namespace MSTCertificates

variable {α : Type*}

theorem edit_spec (s t : List α) : EditWalk s t (editNatDistance s t) := by
  classical
  exact Nat.find_spec (edit_connected s t)

theorem edit_minimal {s t : List α} {n : ℕ} (h : EditWalk s t n) :
    editNatDistance s t ≤ n := by
  classical
  exact Nat.find_min' (edit_connected s t) h

@[simp] theorem editNat_self (s : List α) : editNatDistance s s = 0 :=
  Nat.eq_zero_of_le_zero (edit_minimal (EditWalk.refl s))

theorem editNat_symm (s t : List α) : editNatDistance s t = editNatDistance t s := by
  exact Nat.le_antisymm (edit_minimal (edit_spec t s).reverse)
    (edit_minimal (edit_spec s t).reverse)

theorem editNat_triangle (s t u : List α) :
    editNatDistance s u ≤ editNatDistance s t + editNatDistance t u :=
  edit_minimal (EditWalk.trans (edit_spec s t) (edit_spec t u))

/-- The distance used in the examples is proved to satisfy the hypotheses of
the general tree theorem directly from insertion/deletion scripts. -/
theorem edit_distance_law : DistanceLaw (editDistance (α := α)) := by
  constructor
  · intro s t; exact Nat.cast_nonneg _
  · intro s; simp [editDistance]
  · intro s t; dsimp [editDistance]; exact_mod_cast editNat_symm s t
  · intro s t u; dsimp [editDistance]; exact_mod_cast editNat_triangle s t u

theorem EditWalk.length_le {s t : List α} {n : ℕ} (h : EditWalk s t n) :
    s.length ≤ t.length + n := by
  induction h with
  | refl s => simp
  | erase u a v => simp only [List.length_append, List.length_cons]; omega
  | insert u a v => simp only [List.length_append, List.length_cons]; omega
  | trans _ _ ih₁ ih₂ => omega

@[simp] theorem editNat_empty (s : List α) : editNatDistance s [] = s.length := by
  apply Nat.le_antisymm
  · exact edit_minimal (EditWalk.to_empty s)
  · simpa using (edit_spec s []).length_le

theorem edit_delete_insert_bound (s t : List α) :
    editNatDistance s t ≤ s.length + t.length :=
  edit_minimal (EditWalk.trans (EditWalk.to_empty s) (EditWalk.to_empty t).reverse)

theorem EditWalk.signedCount_le [DecidableEq α] (a : α) {s t : List α} {n : ℕ}
    (h : EditWalk s t n) : signedCount a s ≤ signedCount a t + (n : ℤ) := by
  induction h with
  | refl s => simp
  | erase u b v =>
      by_cases hb : b = a
      · subst b
        simp [signedCount, List.map_append, List.sum_append] <;> omega
      · simp [signedCount, List.map_append, List.sum_append, hb] <;> omega
  | insert u b v =>
      by_cases hb : b = a
      · subst b
        simp [signedCount, List.map_append, List.sum_append] <;> omega
      · simp [signedCount, List.map_append, List.sum_append, hb] <;> omega
  | trans _ _ ih₁ ih₂ =>
      push_cast
      omega

/-- Paper Theorem 8: actual edit distance between distinct-letter homopolymers. -/
theorem homopolymer_distance [DecidableEq α] (a b : α) (hne : a ≠ b) (p q : ℕ) :
    editNatDistance (List.replicate p a) (List.replicate q b) = p + q := by
  apply Nat.le_antisymm
  · simpa using edit_delete_insert_bound (List.replicate p a) (List.replicate q b)
  · have h := (edit_spec (List.replicate p a) (List.replicate q b)).signedCount_le a
    have hb : b ≠ a := Ne.symm hne
    simp [signedCount, List.map_replicate, List.sum_replicate, hb] at h
    have h' : (p : ℤ) + (q : ℤ) ≤
        (editNatDistance (List.replicate p a) (List.replicate q b) : ℤ) := by omega
    exact_mod_cast h'

theorem radius_length (m a b : ℕ) (x : StarLeaf m) :
    (leafLength m a b x : ℝ) = radius m a b (some x) := by
  cases x <;> rfl

/-- Paper Theorem 8: the complete extremal pseudometric is realized by strings,
including the empty ancestral centre. At zero radii the map need not be injective. -/
theorem homopolymer_isometry (m a b : ℕ) (x y : StarPoint m) :
    editDistance (homopolymerWord m a b x) (homopolymerWord m a b y) =
      starDistance m a b x y := by
  cases x with
  | none =>
      cases y with
      | none => simp [homopolymerWord, editDistance, starDistance]
      | some y =>
          rw [homopolymerWord, homopolymerWord, editDistance,
            editNat_symm, editNat_empty]
          simp [starDistance, radius, radius_length]
  | some x =>
      cases y with
      | none =>
          rw [homopolymerWord, homopolymerWord, editDistance, editNat_empty]
          simp [starDistance, radius, radius_length]
      | some y =>
          by_cases hxy : x = y
          · subst y
            simp [editDistance, starDistance]
          · have hne : (some x : StarPoint m) ≠ some y := by simpa using hxy
            rw [homopolymerWord, homopolymerWord, editDistance,
              homopolymer_distance x y hxy]
            simp [starDistance, hne, Nat.cast_add, radius_length]

/-- Paper Theorem 8(a): the computed MST is the actual MST of the strings,
including duplicate empty words at a=0. -/
theorem homopolymer_mst (m : ℕ) (hm : 0 < m) (a b : ℕ) (hab : a ≤ b) :
    IsMST editDistance ((starTerminals m).image (homopolymerWord m a b))
      (2 * (m : ℝ) * (a : ℝ) + 2 * (b : ℝ)) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact mst_isometric_image
    (star_distance_law m (Nat.cast_nonneg a) (Nat.cast_nonneg b))
    edit_distance_law (homopolymerWord m a b) (homopolymer_isometry m a b)
    (sharp_star_mst m hm (Nat.cast_nonneg a) hab')

theorem homopolymer_diameter (m a b : ℕ) (hab : a ≤ b) :
    IsDiameter editDistance ((starTerminals m).image (homopolymerWord m a b))
      (2 * (b : ℝ)) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact diameter_isometric_image (homopolymerWord m a b) (homopolymer_isometry m a b)
    (sharp_star_diameter m (Nat.cast_nonneg a) hab')

/-- Paper Theorem 8(b): the bound is attained in the full space of ancestral
strings, not merely in an abstract tree metric or a restricted label set. -/
theorem homopolymer_optimum (m : ℕ) (hm : 0 < m) (a b : ℕ) (hab : a ≤ b) :
    IsSteinerOptimum editDistance ((starTerminals m).image (homopolymerWord m a b))
      ((m : ℝ) * (a : ℝ) + 2 * (b : ℝ)) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hM := homopolymer_mst m hm a b hab
  have hD := homopolymer_diameter m a b hab
  have hstar := sharp_star_optimum m hm (Nat.cast_nonneg a) hab'
  constructor
  · rcases hstar.1 with ⟨t, ht, hc⟩
    refine ⟨t.map (homopolymerWord m a b), ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [Tree.map_nodes]
      exact Finset.mem_image.mpr ⟨x, ht hx, rfl⟩
    · rw [t.map_cost_of (homopolymerWord m a b) (starDistance m a b) editDistance
        (fun x _ y _ => homopolymer_isometry m a b x y), hc]
  · intro t ht
    have h := mst_diameter_bound edit_distance_law hM hD t ht
    unfold certificate at h
    linarith

end MSTCertificates
