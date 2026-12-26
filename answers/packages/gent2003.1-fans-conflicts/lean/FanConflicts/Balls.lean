module
public import FanConflicts.Defs
public section
open scoped Classical

namespace FanConflicts

private theorem entry_le_diagonal {n : ℕ} (D : Matrix n) (hD : admissible D)
    (i j : Fin n) : D i j ≤ D i i := by
  by_cases hij : i = j
  · subst j
    exact le_rfl
  · rw [hD.2.1 i]
    exact (hD.2.2.1 i j hij).trans (by omega)

@[simp] theorem mem_ball {n : ℕ} (D : Matrix n) (i j x : Fin n) :
    x ∈ ball D i j ↔ D i j ≤ D i x := by
  simp [ball]

private theorem left_mem_ball {n : ℕ} (D : Matrix n) (hD : admissible D) (i j : Fin n) :
    i ∈ ball D i j := (mem_ball D i j i).mpr (entry_le_diagonal D hD i j)

private theorem right_mem_ball {n : ℕ} (D : Matrix n) (i j : Fin n) :
    j ∈ ball D i j := (mem_ball D i j j).mpr le_rfl

/-- Two threshold classes with a common leaf are nested in reverse threshold order. -/
private theorem ball_subset_of_common {n : ℕ} (D : Matrix n) (hD : admissible D)
    {a b i j w : Fin n} (h : D a b ≤ D i j) (hwa : w ∈ ball D a b)
    (hwi : w ∈ ball D i j) : ball D i j ⊆ ball D a b := by
  intro x hx
  rw [mem_ball] at hx hwa hwi ⊢
  have hwx : D i j ≤ D w x := by
    apply le_trans _ (hD.2.2.2 w i x)
    exact le_min (by rwa [hD.1 w i]) hx
  exact (le_min hwa (h.trans hwx)).trans (hD.2.2.2 a w x)

private theorem ball_symm {n : ℕ} (D : Matrix n) (hD : admissible D) (i j : Fin n) :
    ball D i j = ball D j i := by
  apply Finset.Subset.antisymm
  · exact ball_subset_of_common D hD (le_of_eq (hD.1 j i))
      (right_mem_ball D j i) (left_mem_ball D hD i j)
  · exact ball_subset_of_common D hD (le_of_eq (hD.1 i j))
      (right_mem_ball D i j) (left_mem_ball D hD j i)

/-- The smallest threshold class containing both endpoints has threshold `D i j`. -/
private theorem ball_minimal {n : ℕ} (D : Matrix n) (hD : admissible D)
    {a b i j : Fin n} (hi : i ∈ ball D a b) (hj : j ∈ ball D a b) :
    ball D i j ⊆ ball D a b := by
  have h : D a b ≤ D i j := by
    rw [mem_ball] at hi hj
    exact (le_min (by rwa [hD.1 i a]) hj).trans (hD.2.2.2 i a j)
  exact ball_subset_of_common D hD h hi (left_mem_ball D hD i j)

@[simp] theorem mem_decode {n : ℕ} (D : Matrix n) (C : Finset (Fin n)) :
    C ∈ decode D ↔ ∃ i j, C = ball D i j := by
  simp only [decode, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor <;> rintro ⟨i, j, h⟩ <;> exact ⟨i, j, h.symm⟩

private theorem ball_self {n : ℕ} (hn : 2 ≤ n) (D : Matrix n) (hD : admissible D)
    (i : Fin n) : ball D i i = {i} := by
  ext j
  simp only [mem_ball, Finset.mem_singleton]
  constructor
  · intro hj
    by_contra hne
    have hlt := hD.2.2.1 i j (Ne.symm hne)
    rw [hD.2.1] at hj
    omega
  · rintro rfl
    exact le_rfl

/-- The classes form a hierarchy because intersecting classes are nested. -/
theorem tree_decode {n : ℕ} (hn : 2 ≤ n) (D : Matrix n) (hD : admissible D) :
    tree (decode D) := by
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) (D i)
    ⟨i, Finset.mem_univ i⟩
  refine ⟨(mem_decode D _).mpr ⟨i, j, ?_⟩, ?_, ?_, ?_⟩
  · ext x
    simp [hj x (Finset.mem_univ x)]
  · intro a
    exact (mem_decode D _).mpr ⟨a, a, (ball_self hn D hD a).symm⟩
  · intro C hC
    obtain ⟨a,b,rfl⟩ := (mem_decode D C).mp hC
    exact ⟨b, right_mem_ball D a b⟩
  · intro C hC K hK
    obtain ⟨a,b,rfl⟩ := (mem_decode D C).mp hC
    obtain ⟨i,j,rfl⟩ := (mem_decode D K).mp hK
    by_cases h : Disjoint (ball D a b) (ball D i j)
    · exact Or.inr (Or.inr h)
    · rw [Finset.disjoint_left] at h
      push_neg at h
      obtain ⟨w, hwa, hwi⟩ := h
      rcases le_total (D a b) (D i j) with hab | hij
      · exact Or.inr (Or.inl (ball_subset_of_common D hD hab hwa hwi))
      · exact Or.inl (ball_subset_of_common D hD hij hwi hwa)

/-- The LCA cluster in the threshold hierarchy is the least class containing the pair. -/
theorem cluster_decode {n : ℕ} (D : Matrix n) (hD : admissible D) (i j : Fin n) :
    cluster (decode D) i j = ball D i j := by
  ext x
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    exact hx _ ((mem_decode D _).mpr ⟨i, j, rfl⟩) (left_mem_ball D hD i j)
      (right_mem_ball D i j)
  · intro hx C hC hi hj
    obtain ⟨a,b,rfl⟩ := (mem_decode D C).mp hC
    exact ball_minimal D hD hi hj hx

/-- Counting leaves outside each ball gives the row-normalized code. -/
theorem encode_decode {n : ℕ} (D : Matrix n) (hD : admissible D) :
    encode (decode D) = rank D := by
  funext i j
  rw [encode, cluster_decode D hD]
  have h : Finset.univ.filter (fun k => D i k < D i j) = Finset.univ \ ball D i j := by
    ext k
    simp [not_le]
  unfold rank
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

private theorem ball_subset_iff {n : ℕ} (D : Matrix n) {a b c : Fin n} :
    ball D a b ⊆ ball D a c ↔ D a c ≤ D a b := by
  constructor
  · intro h
    exact (mem_ball D a c b).mp (h (right_mem_ball D a b))
  · intro h x hx
    exact (mem_ball D a c x).mpr (h.trans ((mem_ball D a b x).mp hx))

private theorem ball_eq_iff {n : ℕ} (D : Matrix n) {a b c : Fin n} :
    ball D a b = ball D a c ↔ D a b = D a c := by
  constructor
  · intro h
    exact le_antisymm (ball_subset_iff D |>.mp (h.symm ▸ Finset.Subset.rfl))
      (ball_subset_iff D |>.mp (h ▸ Finset.Subset.rfl))
  · intro h
    exact Finset.Subset.antisymm ((ball_subset_iff D).mpr h.ge) ((ball_subset_iff D).mpr h.le)

private theorem ball_ssubset_iff {n : ℕ} (D : Matrix n) {a b c : Fin n} :
    ball D a b ⊂ ball D a c ↔ D a c < D a b := by
  rw [Finset.ssubset_iff_subset_ne, ball_subset_iff, Ne, ball_eq_iff]
  omega

/-- Comparisons among pairs in a rooted triple determine its resolution or hard fan. -/
theorem agrees_decode {n : ℕ} (D : Matrix n) (hD : admissible D) (o : Observation n) :
    agrees D o ↔ treeAgrees (decode D) o := by
  simp only [agrees, treeAgrees, cluster_decode D hD]
  have hq : ball D o.a o.c = ball D o.b o.c ↔ D o.a o.c = D o.b o.c := by
    rw [ball_symm D hD o.a o.c, ball_symm D hD o.b o.c, ball_eq_iff,
        hD.1 o.c o.a, hD.1 o.c o.b]
  split <;> simp only [ball_eq_iff, ball_ssubset_iff, hq, gt_iff_lt]

end FanConflicts
