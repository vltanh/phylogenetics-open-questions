module
public import ProjectedWavefront.BandCount
@[expose] public section
noncomputable section
namespace ProjectedWavefront

def proper (q : Col α k) : Prop := (∃ i, (q i).isSome) ∧ ∃ j, q j = none
attribute [local instance] Classical.propDecidable
lemma proper_col_cost (d : Prices α k) (g : Nat)
    (gap : ∀ i j, i < j → ∀ a : α, g ≤ d i j (some a) none ∧ g ≤ d i j none (some a))
    (q : Col α k) (hq : proper q) : (k-1)*g ≤ colCost d q := by
  let b : Fin k → Bool := fun i => (q i).isSome
  have hpos : 0 < occupation b := occupation_pos b hq.1
  have hlt : occupation b < k := occupation_lt b (by
    obtain ⟨j,hj⟩ := hq.2
    exact ⟨j,by simp [b,hj]⟩)
  have hcount : k-1 ≤ separations b := by
    rw [separation_count]
    have he : k-1 = (occupation b-1)+(k-occupation b-1)+1 := by omega
    have hm : occupation b = (occupation b-1)+1 := by omega
    have hn : k-occupation b = (k-occupation b-1)+1 := by omega
    nlinarith [Nat.zero_le ((occupation b-1)*(k-occupation b-1))]
  have hcost : separations b*g ≤ colCost d q := by
    unfold separations colCost
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i < j
    · cases hi : q i with
      | none =>
        cases hj : q j with
        | none => simp [b,hi,hj,hij]
        | some a => simpa [b,hi,hj,hij] using (gap i j hij a).2
      | some a =>
        cases hj : q j with
        | none => simpa [b,hi,hj,hij] using (gap i j hij a).1
        | some a' => simp [b,hi,hj,hij]
    · simp [hij]
  exact (Nat.mul_le_mul_right g hcount).trans hcost

lemma column_offset (q : Col α k) (A : Aln α k) (i j : Fin k) :
    Nat.dist ((spell (q::A) i).length) ((spell (q::A) j).length) ≤
      Nat.dist ((spell A i).length) ((spell A j).length) + if proper q then 1 else 0 := by
  classical
  cases hi : q i with
  | none =>
    cases hj : q j with
    | none => simp [spell_cons,hi,hj]
    | some a =>
      have hp : proper q := ⟨⟨j,by simp [hj]⟩,⟨i,hi⟩⟩
      simp [spell_cons,hi,hj,hp,Nat.dist]
      omega
  | some a =>
    cases hj : q j with
    | none =>
      have hp : proper q := ⟨⟨i,by simp [hi]⟩,⟨j,hj⟩⟩
      simp [spell_cons,hi,hj,hp,Nat.dist]
      omega
    | some a' => simp [spell_cons,hi,hj,Nat.dist_succ_succ]

lemma alignment_offset_cost (d : Prices α k) (g : Nat)
    (gap : ∀ i j, i < j → ∀ a : α, g ≤ d i j (some a) none ∧ g ≤ d i j none (some a))
    (A : Aln α k) (i j : Fin k) :
    Nat.dist ((spell A i).length) ((spell A j).length) * ((k-1)*g) ≤ cost d A := by
  classical
  induction A with
  | nil => simp [spell,cost]
  | cons q A ih =>
    have hcol : (if proper q then 1 else 0)*((k-1)*g) ≤ colCost d q := by
      split_ifs with hp
      · simpa using proper_col_cost d g gap q hp
      · simp
    calc
      _ ≤ (Nat.dist ((spell A i).length) ((spell A j).length) + if proper q then 1 else 0)*((k-1)*g) :=
        Nat.mul_le_mul_right _ (column_offset q A i j)
      _ = Nat.dist ((spell A i).length) ((spell A j).length)*((k-1)*g) +
          (if proper q then 1 else 0)*((k-1)*g) := Nat.add_mul _ _ _
      _ ≤ cost d A + colCost d q := Nat.add_le_add ih hcol
      _ = cost d (q::A) := by simp [cost,Nat.add_comm]

lemma alignment_band (d : Prices α k) (hk : 2 ≤ k) (g : Nat) (hg : 0 < g)
    (gap : ∀ i j, i < j → ∀ a : α, g ≤ d i j (some a) none ∧ g ≤ d i j none (some a))
    (A : Aln α k) (w : Words α k) (ha : valid A w) (i j : Fin k) :
    Nat.dist ((w i).length) ((w j).length) ≤ cost d A / ((k-1)*g) := by
  have hpos : 0 < (k-1)*g := Nat.mul_pos (by omega) hg
  apply (Nat.le_div_iff_mul_le hpos).2
  simpa only [ha.2 i,ha.2 j] using alignment_offset_cost d g gap A i j

end ProjectedWavefront
