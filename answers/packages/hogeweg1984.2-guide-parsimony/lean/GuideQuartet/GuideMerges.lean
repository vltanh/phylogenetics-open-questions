module
public import GuideQuartet.GroupDistances

@[expose] public section
namespace GuideQuartet
open Finset
open scoped BigOperators
set_option maxHeartbeats 3000000

abbrev GroupPiece := Fin 7

def pairAC (g : ℕ) : Tree := .join (groupLeaf g 0) (groupLeaf g 2)
def clusterACB (g : ℕ) : Tree := .join (pairAC g) (groupLeaf g 1)

def piece (g : ℕ) (c : GroupPiece) : Tree :=
  if c.val < 4 then groupLeaf g c.val
  else if c = 4 then pairAC g
  else if c = 5 then clusterACB g
  else wrongGroup g

def pieceIndices (c : GroupPiece) : Finset ℕ :=
  if c.val < 4 then {c.val}
  else if c = 4 then {0,2}
  else if c = 5 then {0,2,1}
  else {0,2,1,3}

def piecesAt (s : Fin 4) : Finset GroupPiece :=
  if s = 0 then {0,1,2,3}
  else if s = 1 then {4,1,3}
  else if s = 2 then {5,3}
  else {6}

def mergeFirst (s : Fin 3) : GroupPiece :=
  if s = 0 then 0 else if s = 1 then 4 else 5

def mergeSecond (s : Fin 3) : GroupPiece :=
  if s = 0 then 2 else if s = 1 then 1 else 3

def mergeResult (s : Fin 3) : GroupPiece :=
  if s = 0 then 4 else if s = 1 then 5 else 6

def mergeValue (b w : ℚ) (s : Fin 3) : ℚ :=
  if s = 0 then w else if s = 1 then b+w/2 else (4*b+2*w)/3

theorem leaves_piece (g : ℕ) (c : GroupPiece) :
    leaves (piece g c) = (pieceIndices c).image (fun i => 4*g+i) := by
  fin_cases c <;> ext i <;>
    simp [piece, pieceIndices, pairAC, clusterACB, wrongGroup, groupLeaf, leaves,
      or_comm, or_left_comm, or_assoc]

theorem pieceIndices_lt (c : GroupPiece) (i : ℕ) (hi : i ∈ pieceIndices c) : i < 4 := by
  fin_cases c <;> simp [pieceIndices] at hi <;> omega

theorem located_piece (g : ℕ) (c : GroupPiece) (i : ℕ) (hi : i ∈ leaves (piece g c)) :
    i/4 = g := by
  rw [leaves_piece] at hi
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hi
  have h := pieceIndices_lt c l hl
  omega

theorem piece_injective : Function.Injective (fun p : ℕ × GroupPiece => piece p.1 p.2) := by
  rintro ⟨g,c⟩ ⟨u,d⟩ he
  change piece g c = piece u d at he
  obtain ⟨i, hi⟩ := leaves_nonempty (piece g c)
  have hi' : i ∈ leaves (piece u d) := he ▸ hi
  have E : g = u := (located_piece g c i hi).symm.trans (located_piece u d i hi')
  subst u
  have hh : c = d := by
    fin_cases c <;> fin_cases d <;> simp [piece, pairAC, clusterACB, wrongGroup, groupLeaf] at he ⊢
  exact Prod.ext rfl hh

theorem mergeFirst_mem (s : Fin 3) : mergeFirst s ∈ piecesAt s.castSucc := by
  fin_cases s <;> decide

theorem mergeSecond_mem (s : Fin 3) : mergeSecond s ∈ piecesAt s.castSucc := by
  fin_cases s <;> decide

theorem mergePieces_ne (s : Fin 3) : mergeFirst s ≠ mergeSecond s := by
  fin_cases s <;> decide

theorem piece_merge (g : ℕ) (s : Fin 3) :
    Tree.join (piece g (mergeFirst s)) (piece g (mergeSecond s)) = piece g (mergeResult s) := by
  fin_cases s <;> rfl

theorem piece_transition (s : Fin 3) :
    piecesAt s.succ = insert (mergeResult s)
      (((piecesAt s.castSucc).erase (mergeFirst s)).erase (mergeSecond s)) := by
  fin_cases s <;> decide

def withinMean (b w : ℚ) (c d : GroupPiece) : ℚ :=
  (∑ i ∈ pieceIndices c, ∑ j ∈ pieceIndices d, localDist b w i j) /
    ((pieceIndices c).card * (pieceIndices d).card : ℚ)

theorem mean_piece (m g : ℕ) (hg : g < m) (b w : ℚ) (c d : GroupPiece) :
    meanDist (groupedMatrix m b w) (piece g c) (piece g d) = withinMean b w c d := by
  have hshift : Function.Injective (fun i : ℕ => 4*g+i) := by
    intro x y h
    change 4*g+x = 4*g+y at h
    omega
  unfold meanDist withinMean
  rw [leaves_piece, leaves_piece, card_image_of_injective _ hshift, card_image_of_injective _ hshift,
    sum_image hshift.injOn]
  simp_rw [sum_image hshift.injOn]
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have H := pieceIndices_lt c i hi
  have J := pieceIndices_lt d j hj
  rw [groupedMatrix_same _ _ _ _ _ (by omega) (by omega)]
  simp [Nat.mul_add_mod, Nat.mod_eq_of_lt H, Nat.mod_eq_of_lt J]

theorem mean_lower_bound (dist : ℕ → ℕ → ℚ) (A B : Tree) (L : ℚ)
    (h : ∀ i ∈ leaves A, ∀ j ∈ leaves B, L ≤ dist i j) :
    L ≤ meanDist dist A B := by
  have hA : 0 < ((leaves A).card : ℚ) := by exact_mod_cast card_pos.mpr (leaves_nonempty A)
  have hB : 0 < ((leaves B).card : ℚ) := by exact_mod_cast card_pos.mpr (leaves_nonempty B)
  unfold meanDist
  apply (le_div_iff₀ (mul_pos hA hB)).2
  calc
    _ = ∑ i ∈ leaves A, ∑ _j ∈ leaves B, L := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum (fun i hi => sum_le_sum (h i hi))

theorem phase_mean (b w : ℚ) (s : Fin 3) :
    withinMean b w (mergeFirst s) (mergeSecond s) = mergeValue b w s := by
  fin_cases s <;>
    norm_num [withinMean, mergeFirst, mergeSecond, mergeValue, pieceIndices,
      localDist, localState, Fin.sum_univ_four, siteWeight] <;> ring

theorem phase_mean_le (b w : ℚ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hwb : w ≤ b)
    (s : Fin 3) (c d : GroupPiece) (hne : c ≠ d)
    (hcd : (c ∈ piecesAt s.castSucc ∧ d ∈ piecesAt s.castSucc) ∨
      (c ∈ piecesAt s.succ ∧ d ∈ piecesAt s.succ)) :
    mergeValue b w s ≤ withinMean b w c d := by
  fin_cases s <;> fin_cases c <;> fin_cases d <;>
    norm_num [piecesAt] at * <;>
    norm_num [withinMean, mergeValue, pieceIndices, localDist, localState,
      Fin.sum_univ_four, siteWeight] <;> linarith

theorem phase_mean_cap (b w : ℚ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hwb : w ≤ b) (s : Fin 3) :
    mergeValue b w s ≤ 6*b := by
  fin_cases s <;> norm_num [mergeValue] <;> linarith

end GuideQuartet
