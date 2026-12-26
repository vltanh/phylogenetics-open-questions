module
public import AlignmentScores.Defs

@[expose] public noncomputable section
open AlignmentScores Finset
namespace AlignmentScoresProof
attribute [local instance] Classical.propDecidable

structure Block (n : ℕ) where
  size : ℕ
  data : Fin n → Fin size → Fin 4
  align : Placement n size

namespace Block
variable {n : ℕ}

abbrev width (A : Block n) := A.align.width
def original (A : Block n) := gaplessColumns A.data
def output (A : Block n) := placedColumns A.data A.align
def full (A : Block n) : ℝ :=
  ∑ j : Fin A.size, if ∀ i k, A.align.place i j = A.align.place k j then (1 : ℝ) else 0
def pairs (A : Block n) : ℝ := ∑ j : Fin A.size, (recovered A.align j : ℝ)

lemma colscore (A : Block n) : colScore A.align = A.full / A.size := by
  simp [colScore,full,sum_boole]

lemma pairrecall (A : Block n) :
    pairRecall A.align = A.pairs / ((A.size : ℝ) * (PairIndex n).card) := by
  simp [pairRecall,pairs]

def cell (A : Block n) (w : Fin A.width) (i : Fin n) :=
  ((List.finRange A.size).find? fun j => A.align.place i j == w).map (A.data i)

lemma cell_some (A : Block n) (w : Fin A.width) (i : Fin n) (x : Fin 4) :
    A.cell w i = some x ↔ ∃ j, A.align.place i j = w ∧ A.data i j = x := by
  rw [cell,Option.map_eq_some_iff]
  constructor
  · rintro ⟨j,h,v⟩
    exact ⟨j,eq_of_beq (List.find?_some (p:=fun k => A.align.place i k == w) h),v⟩
  · rintro ⟨j,h,v⟩
    generalize eq : (List.finRange A.size).find? (fun k => A.align.place i k == w) = hit
    cases hit with
    | none => exact (List.find?_eq_none.mp eq j (List.mem_finRange _) (beq_iff_eq.mpr h)).elim
    | some a =>
      have := (A.align.ordered i).injective ((eq_of_beq (List.find?_some (p:=fun k => A.align.place i k == w) eq)).trans h.symm)
      exact ⟨j,by rw [this],v⟩

lemma output_list (A : Block n) : A.output = List.ofFn A.cell := List.ofFn_eq_map.symm
lemma original_list (A : Block n) :
    A.original = List.ofFn (fun j i => some (A.data i j)) := List.ofFn_eq_map.symm

abbrev join (A B : Block n) : Block n where
  size := A.size + B.size
  data i := Fin.append (A.data i) (B.data i)
  align := {
    width := A.width + B.width
    place := fun i => Fin.append (fun j => Fin.castAdd B.width (A.align.place i j))
      (fun j => Fin.natAdd A.width (B.align.place i j))
    ordered := by
      intro i j k
      induction j using Fin.addCases <;> induction k using Fin.addCases <;>
        simp only [Fin.append_left,Fin.append_right,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd]
      · exact fun h => (A.align.ordered i) h
      · intro _
        rename_i a _ _
        exact lt_of_lt_of_le (A.align.place i a).isLt (Nat.le_add_right _ _)
      · omega
      · intro h
        exact Nat.add_lt_add_left ((B.align.ordered i) (Nat.lt_of_add_lt_add_left h)) _
    nonempty_columns := by
      intro w
      induction w using Fin.addCases with
      | left a =>
        obtain ⟨i,j,h⟩ := A.align.nonempty_columns a
        exact ⟨i,Fin.castAdd B.size j,by simp [Fin.append_left,h]⟩
      | right b =>
        obtain ⟨i,j,h⟩ := B.align.nonempty_columns b
        exact ⟨i,Fin.natAdd A.size j,by simp [Fin.append_right,h]⟩
  }

@[simp] lemma size_join (A B : Block n) : (A.join B).size = A.size + B.size := rfl
@[simp] lemma width_join (A B : Block n) : (A.join B).width = A.width + B.width := rfl

private lemma range_sum {α : Type*} {d e : ℕ} (f : Fin (d+e) → α) :
    List.ofFn f = List.ofFn (fun j => f (Fin.castAdd e j)) ++
      List.ofFn (fun j => f (Fin.natAdd d j)) := List.ofFn_add

@[simp] lemma original_join (A B : Block n) :
    (A.join B).original = A.original ++ B.original := by
  simp only [original_list,join]
  rw [range_sum]
  simp

private lemma cell_left (A B : Block n) (w : Fin A.width) :
    (A.join B).cell (Fin.castAdd B.width w) = A.cell w := by
  funext i
  apply Option.ext
  intro x
  rw [cell_some,cell_some]
  constructor
  · rintro ⟨j,h,v⟩
    induction j using Fin.addCases with
    | left j =>
      simp only [join,Fin.append_left] at h v
      exact ⟨j,(Fin.castAdd_injective _ _ h),v⟩
    | right j =>
      simp only [join,Fin.append_right,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at h
      omega
  · rintro ⟨j,h,v⟩
    exact ⟨Fin.castAdd B.size j,by simp [join,h],by simp [v]⟩

private lemma cell_right (A B : Block n) (w : Fin B.width) :
    (A.join B).cell (Fin.natAdd A.width w) = B.cell w := by
  funext i
  apply Option.ext
  intro x
  rw [cell_some,cell_some]
  constructor
  · rintro ⟨j,h,v⟩
    induction j using Fin.addCases with
    | left j =>
      simp only [join,Fin.append_left,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at h
      unfold width at h
      omega
    | right j =>
      simp only [join,Fin.append_right] at h v
      exact ⟨j,Fin.natAdd_injective _ _ h,v⟩
  · rintro ⟨j,h,v⟩
    exact ⟨Fin.natAdd A.size j,by simp [join,h],by simp [v]⟩

@[simp] lemma output_join (A B : Block n) : (A.join B).output = A.output ++ B.output := by
  rw [output_list,range_sum (d:=A.width) (e:=B.width)]
  simp only [output_list,cell_left,cell_right]

@[simp] lemma full_join (A B : Block n) : (A.join B).full = A.full + B.full := by
  simp only [full,join]
  rw [Fin.sum_univ_add]
  simp [Fin.ext_iff]

@[simp] lemma pairs_join (A B : Block n) : (A.join B).pairs = A.pairs + B.pairs := by
  simp only [pairs,join]
  rw [Fin.sum_univ_add]
  simp [recovered,Fin.ext_iff]

def empty : Block n where
  size := 0
  data _ := Fin.elim0
  align := ⟨0,fun _ => Fin.elim0,fun _ a => Fin.elim0 a,fun w => Fin.elim0 w⟩

@[simp] lemma original_empty : (empty : Block n).original = [] := by simp [original_list,empty]
@[simp] lemma output_empty : (empty : Block n).output = [] := by simp [output_list,empty,width]

end Block

end AlignmentScoresProof
