import PathCubics.WordFibres

namespace PathCubics

-- BEGIN REVERSAL DEFINITIONS
def reverseWord {L : ℕ} (w : Word L) : Word L :=
  ⟨w.1.reverse, by simpa using w.2⟩

def reverseCoord : Fin 4 → Fin 4 := ![0,2,1,3]

noncomputable def reverseExponents {L : ℕ} (u : Word L →₀ ℕ) : Word L →₀ ℕ :=
  u.mapDomain reverseWord

def UpWordInFibre (L s : ℕ) (u : Word L →₀ ℕ) : Prop :=
  u.degree = 3 ∧ wordColumnMap L u = ![L+s,2,0,2*L-2-s]
-- END REVERSAL DEFINITIONS

theorem count_append_last (a b x y : Bool) (w : List Bool) :
    countTransition a b (w ++ [x,y]) =
      countTransition a b (w ++ [x]) + (if x = a ∧ y = b then 1 else 0) := by
  induction w with
  | nil => simp [countTransition]
  | cons z w ih =>
    cases w with
    | nil => simp [countTransition]
    | cons t w =>
      simp only [List.cons_append,countTransition] at ih ⊢
      omega

/-- Reversing an arbitrary actual word swaps the ordered transition counts. -/
theorem count_reverse (a b : Bool) (w : List Bool) :
    countTransition a b w.reverse = countTransition b a w := by
  induction w with
  | nil => simp [countTransition]
  | cons x w ih =>
    cases w with
    | nil => simp [countTransition]
    | cons y w =>
      have hrev : (x :: y :: w).reverse = w.reverse ++ [y,x] := by
        simp [List.reverse_cons,List.append_assoc]
      rw [hrev,count_append_last]
      have ht : countTransition a b (w.reverse ++ [y]) =
          countTransition b a (y :: w) := by
        simpa only [List.reverse_cons] using ih
      rw [ht]
      simp only [countTransition]
      simp [and_comm,add_comm]

@[simp] theorem reverseWord_reverse {L : ℕ} (w : Word L) :
    reverseWord (reverseWord w) = w := by
  apply Subtype.ext
  simp [reverseWord]

theorem reverseWord_injective (L : ℕ) : Function.Injective (@reverseWord L) := by
  intro u v h
  simpa using congrArg reverseWord h

theorem wordColumn_reverse {L : ℕ} (w : Word L) (r : Fin 4) :
    wordColumn (reverseWord w) r = wordColumn w (reverseCoord r) := by
  fin_cases r <;> simp [wordColumn,reverseWord,reverseCoord,count_reverse]

@[simp] theorem reverseExponents_reverse {L : ℕ} (u : Word L →₀ ℕ) :
    reverseExponents (reverseExponents u) = u := by
  classical
  simp only [reverseExponents,← Finsupp.mapDomain_comp]
  have h : (@reverseWord L) ∘ reverseWord = id := by
    funext w
    exact reverseWord_reverse w
  rw [h,Finsupp.mapDomain_id]

@[simp] theorem reverseExponents_degree {L : ℕ} (u : Word L →₀ ℕ) :
    (reverseExponents u).degree = u.degree :=
  Finsupp.degree_mapDomain reverseWord u

theorem reverseExponents_column {L : ℕ} (u : Word L →₀ ℕ) (r : Fin 4) :
    wordColumnMap L (reverseExponents u) r = wordColumnMap L u (reverseCoord r) := by
  classical
  induction u using Finsupp.induction with
  | zero => simp [reverseExponents]
  | single_add w a u hw ha ih =>
    simp only [reverseExponents,Finsupp.mapDomain_add,Finsupp.mapDomain_single,
      map_add,wordColumnMap_single_n,Pi.add_apply,Pi.smul_apply,wordColumn_reverse]
    exact congrArg (fun n : ℕ => a • wordColumn w (reverseCoord r) + n) ih

theorem reverse_word_fibre_iff {L s : ℕ} (u : Word L →₀ ℕ) :
    WordInFibre L s (reverseExponents u) ↔ UpWordInFibre L s u := by
  constructor
  · rintro ⟨hd,hc⟩
    refine ⟨by simpa using hd,?_⟩
    ext r
    have h := congrArg (fun c : Fin 4 → ℕ => c (reverseCoord r)) hc
    rw [reverseExponents_column] at h
    fin_cases r <;> simpa [reverseCoord] using h
  · rintro ⟨hd,hc⟩
    refine ⟨by simpa using hd,?_⟩
    ext r
    rw [reverseExponents_column,hc]
    fin_cases r <;> simp [reverseCoord]

theorem upWordInFibre_iff_columns {L s : ℕ} (hL : 2 ≤ L) (hs : s ≤ L-2)
    (u : Word L →₀ ℕ) :
    UpWordInFibre L s u ↔ wordColumnMap L u = ![L+s,2,0,2*L-2-s] := by
  constructor
  · exact fun h => h.2
  · intro hc
    apply (reverse_word_fibre_iff u).mp
    apply (wordInFibre_iff_columns hL hs _).mpr
    ext r
    rw [reverseExponents_column,hc]
    fin_cases r <;> simp [reverseCoord]

/-- The complete cubic normal form in the second orientation, derived by a
proved symmetry on the full original-word exponent vectors. -/
theorem up_word_fibre_normal_form {L s : ℕ} (u : Word L →₀ ℕ)
    (hu : UpWordInFibre L s u) :
    (∃ p : Pair L s, u = reverseExponents (expandMono (leftMono p))) ∨
    (∃ p : Pair L (L+s), u = reverseExponents (expandMono (rightMono p))) := by
  have hd := (reverse_word_fibre_iff u).mpr hu
  rcases word_fibre_normal_form (reverseExponents u) hd with ⟨p,hp⟩ | ⟨p,hp⟩
  · exact Or.inl ⟨p,by simpa using congrArg reverseExponents hp⟩
  · exact Or.inr ⟨p,by simpa using congrArg reverseExponents hp⟩

theorem up_expanded_vertex_in_fibre {L s : ℕ} (v : Vertex L s) :
    UpWordInFibre L s (reverseExponents (expandMono (asMono v))) := by
  apply (reverse_word_fibre_iff _).mp
  simpa using expanded_vertex_in_fibre v

@[simp] theorem reverseExponents_apply {L : ℕ} (u : Word L →₀ ℕ) (w : Word L) :
    reverseExponents u (reverseWord w) = u w :=
  Finsupp.mapDomain_apply_of_injective (reverseWord_injective L) u w

/-- The symmetry preserves the actual quadratic fibre graph. -/
theorem reverseExponents_shares_iff {L : ℕ} (u v : Word L →₀ ℕ) :
    (∃ w : Word L, 0 < reverseExponents u w ∧ 0 < reverseExponents v w) ↔
      ∃ w : Word L, 0 < u w ∧ 0 < v w := by
  constructor
  · rintro ⟨w,hu,hv⟩
    refine ⟨reverseWord w,?_,?_⟩
    · have h : reverseExponents u w = u (reverseWord w) := by
        simpa only [reverseWord_reverse] using reverseExponents_apply u (reverseWord w)
      exact h ▸ hu
    · have h : reverseExponents v w = v (reverseWord w) := by
        simpa only [reverseWord_reverse] using reverseExponents_apply v (reverseWord w)
      exact h ▸ hv
  · rintro ⟨w,hu,hv⟩
    exact ⟨reverseWord w,by simpa using hu,by simpa using hv⟩

end PathCubics
