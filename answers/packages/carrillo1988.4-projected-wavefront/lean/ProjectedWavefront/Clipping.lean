module
public import ProjectedWavefront.ClipCredit
@[expose] public section
noncomputable section
namespace ProjectedWavefront

def clipCol (left : Pos k) (q : Col α k) : Col α k := fun i => clipNat (left i) (q i)
def nextLeft (left : Pos k) (q : Col α k) : Pos k := fun i => nextNat (left i) (q i)

lemma clipped_cons_eq (left : Pos k) (q : Col α k) (A : Aln α k) :
    clipped left (q::A) = if (List.finRange k).any (fun i => (clipCol left q i).isSome)
      then clipCol left q :: clipped (nextLeft left q) A else clipped (nextLeft left q) A := rfl

lemma empty_column (q : Col α k)
    (h : ¬(List.finRange k).any (fun i => (q i).isSome) = true) (i : Fin k) : q i = none := by
  have hh : ¬(q i).isSome = true := by
    intro hi
    exact h (List.any_eq_true.mpr ⟨i,List.mem_finRange i,hi⟩)
  cases hi : q i <;> simp_all

lemma pair_clip_credit (d : Price α) (gL gR : Nat) (hd : zeroDiag d)
    (hL : ∀ a, d (some a) none = gL) (hR : ∀ a, d none (some a) = gR)
    (A : Aln α k) (left : Pos k) (i j : Fin k) :
    pairSum d (clipped left A) i j ≤ pairSum d A i j + natCredit (left i) (left j) gL gR := by
  induction A generalizing left with
  | nil => simp [clipped,pairSum]
  | cons q A ih =>
    have hc := nat_column_credit d gL gR hd hL hR (left i) (left j) (q i) (q j)
    have ht := ih (nextLeft left q)
    rw [clipped_cons_eq]
    split_ifs with h
    · simp only [pairSum,List.map_cons,List.sum_cons] at ht ⊢
      dsimp only [clipCol,nextLeft] at ht ⊢
      omega
    · have hz : d (clipNat (left i) (q i)) (clipNat (left j) (q j)) = 0 := by
        change d (clipCol left q i) (clipCol left q j) = 0
        rw [empty_column _ h i,empty_column _ h j]
        exact hd none
      simp only [pairSum,List.map_cons,List.sum_cons] at ht ⊢
      dsimp only [nextLeft] at ht
      omega

lemma spell_cons (q : Col α k) (A : Aln α k) (i : Fin k) :
    spell (q::A) i = match q i with | none => spell A i | some a => a :: spell A i := rfl

lemma spell_clipped (A : Aln α k) (left : Pos k) (i : Fin k) :
    spell (clipped left A) i = (spell A i).drop (left i) := by
  induction A generalizing left with
  | nil => simp [clipped,spell]
  | cons q A ih =>
    rw [clipped_cons_eq]
    split_ifs with h
    · simp only [spell_cons,ih]
      cases hn : left i <;> cases hq : q i <;>
        simp [clipCol,clipNat,nextLeft,nextNat,hn,hq]
    · have he := empty_column (clipCol left q) h i
      rw [ih,spell_cons]
      cases hn : left i <;> cases hq : q i <;>
        simp [clipCol,clipNat,hn,hq] at he <;>
        simp [nextLeft,nextNat,hn,hq]

lemma live_clipped (A : Aln α k) (left : Pos k) : ∀ q ∈ clipped left A, live q := by
  induction A generalizing left with
  | nil => simp [clipped]
  | cons q A ih =>
    rw [clipped_cons_eq]
    split_ifs with h
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
        exact ⟨i,hi⟩
      · exact ih _ _ hv
    · exact ih _

lemma valid_clipped (A : Aln α k) (w : Words α k) (ha : valid A w) (left : Pos k) :
    valid (clipped left A) (fun i => (w i).drop (left i)) := by
  refine ⟨live_clipped A left,?_⟩
  intro i
  rw [spell_clipped,ha.2 i]

lemma cost_eq_pairs (d : Prices α k) (A : Aln α k) :
    cost d A = ∑ i, ∑ j, if i < j then pairSum (d i j) A i j else 0 := by
  induction A with
  | nil => simp [cost,pairSum]
  | cons q A ih =>
    change colCost d q + cost d A = _
    rw [ih]
    unfold colCost
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j <;> simp [pairSum,hij]

lemma cost_clipped (d : Prices α k) (hd : ∀ i j, i < j → sides (d i j) ∧ zeroDiag (d i j))
    (A : Aln α k) (r : Nat) : cost d (clipped (fun _ => r) A) ≤ cost d A := by
  rw [cost_eq_pairs,cost_eq_pairs]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    obtain ⟨gL,gR,hL,hR⟩ := gap_constants (d i j) (hd i j hij).1
    simpa [natCredit] using pair_clip_credit (d i j) gL gR (hd i j hij).2 hL hR A (fun _ => r) i j
  · simp [hij]

end ProjectedWavefront
