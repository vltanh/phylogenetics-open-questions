module
public import Polymorphism.Holding
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {B : ℕ}

lemma liveExit (r : Rates) (s : Fin 3) (A : Finset (Label B)) (c : Fin (B+1)) :
    -generator r s (.inl (A,c)) (.inl (A,c)) ≤ r.birth + r.death A.card := by
  simp only [generator,↓reduceIte,neg_neg]
  have sum := eventSum r s A c (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at sum
  calc
    _ ≤ ∑ y, eventRate r s (.inl (A,c)) y := by
      apply sum_le_sum
      intro z _
      split
      · exact ratesNonneg _ _ _ _
      exact le_rfl
    _ ≤ r.birth + r.death A.card := by
      rw [sum]
      apply add_le_add
      · unfold beta
        split
        · exact le_rfl
        exact r.birth_pos.le
      unfold delta
      split
      · have : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
        rw [div_mul_cancel₀ _ this.ne']
      rw [zero_mul]
      exact r.death_nonneg _

lemma exitDom (r : Rates) (n : ℕ) (hn : n < 3*B+2) :
    r.birth + r.death n ≤ exitBound r B := by
  exact add_le_add_right (single_le_sum (f := fun j : Fin (3*B+2) => r.death j.val)
    (fun _ _ => r.death_nonneg _) (mem_univ ⟨n,hn⟩)) _

lemma exitValid (r : Rates) (s : Fin 3) (x : State B) :
    -generator r s x x ≤ exitBound r B := by
  rcases x with ⟨A,n⟩|⟨⟩
  · apply (liveExit r s A n).trans (exitDom r _ _)
    have h := card_le_univ A
    simp only [Label,Fintype.card_fin] at h
    omega
  simpa [generator,eventRate] using (boundPos r B).le

def newLabel (h : 0 < B) : Label B := freshLabel 0 0 h

lemma newNe (h : 0 < B) : newLabel h ≠ 0 := by
  intro e
  simpa [newLabel,freshLabel] using congrArg Fin.val e

def second (h : 0 < B) : State B :=
  .inl (insert (newLabel h) {0},⟨1,by omega⟩)

lemma rootNe (h : 0 < B) : root B ≠ second h := by
  intro e
  have := congrArg tick e
  simp [tick,root,second] at this

lemma birthEdge (r : Rates) (h : 0 < B) :
    generator r 0 (root B) (second h) = r.birth := by
  have cap : r.capacity.all (fun k => decide (1 < k)) = true := by
    cases e : r.capacity with
    | none => rfl
    | some k => simpa using (show 1 < k from r.cap_min k e)
  have succ : birthTarget 0 {0} (0 : Fin (B+1)) = second h := by
    simp [birthTarget,h,second,newLabel]
  unfold generator
  rw [ite_eq_right (rootNe h)]
  simp [root,eventRate,succ,cap]

lemma rootExit (r : Rates) (B : ℕ) :
    -generator r 0 (root B) (root B) ≤ r.birth := by
  have e := liveExit r 0 {0} (0 : Fin (B+1))
  rw [card_singleton,r.death_one] at e
  simpa [root] using e

lemma secondExit (r : Rates) (h : 0 < B) :
    -generator r 0 (second h) (second h) ≤ r.birth + r.death 2 := by
  have e := liveExit r 0 (insert (newLabel h) {0}) (⟨1,by omega⟩ : Fin (B+1))
  rw [card_insert_of_notMem (by simp [newNe h]),card_singleton] at e
  exact e

def increment (kind : Similarity) : ℝ :=
  match kind with
  | .exactMatch => 1
  | .jaccard => 2 / 3
  | .independentDraw => 1 / 4

lemma positiveGain (kind : Similarity) : 0 < witnessFactor kind ∧
    witnessFactor kind ≤ increment kind := by
  cases kind <;> norm_num [increment,witnessFactor]

lemma newGain (kind : Similarity) (h : 0 < B) :
    masked kind 1 (second h) (second h) - masked kind 0 (second h) (second h) =
    increment kind := by
  have n1 : (newLabel h).val = 1 := by simp [newLabel,freshLabel]
  cases kind <;> norm_num [masked, second, shared, Finset.filter_insert, Finset.filter_singleton,n1,newNe h,
    byCount,increment]

end Polymorphism
