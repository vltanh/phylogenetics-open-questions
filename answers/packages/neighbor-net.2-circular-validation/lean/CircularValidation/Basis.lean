module

public import CircularValidation.Core

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}

lemma chord_iff : p ∈ chords n ↔ p.1 < p.2 := by simp [chords]

def bit (p : Chord n) (x : Fin n) : ℝ := if p.1 < x ∧ x ≤ p.2 then 1 else 0

lemma split_bit (p : Chord n) (x y : Fin n) :
    splitDistance p x y = bit p x + bit p y - 2 * bit p x * bit p y := by
  unfold splitDistance bit
  split_ifs <;> norm_num1
  all_goals tauto

lemma symmetric (p : Chord n) (x y : Fin n) : splitDistance p x y = splitDistance p y x := by
  rw [split_bit,split_bit]; ring

lemma rec_dis (w : Chord n → ℝ) : isDissimilarity (reconstruct w) := by
  constructor
  · intro i j
    unfold reconstruct
    exact sum_congr rfl (fun p _ => by rw [symmetric p i j])
  · intro i
    simp [reconstruct,splitDistance]

lemma circular.dis (h : circular d) : isDissimilarity d := by
  obtain ⟨w,_,rfl⟩ := h
  exact rec_dis _

lemma after_spec (x : Fin n) : (after x).val = x.val+1 ∨ (x.val+1 = n ∧ (after x).val = 0) := by
  by_cases d : x.val+1 < n
  · exact .inl (Nat.mod_eq_of_lt d)
  have a : x.val+1 = n := by omega
  exact .inr ⟨a,by simp [after,a]⟩

lemma jump (hp : p ∈ chords n) (x : Fin n) :
    bit p (after x) - bit p x = if x = p.1 then 1 else if x = p.2 then -1 else 0 := by
  have l := chord_iff.mp hp
  have a := after_spec x
  unfold bit
  split_ifs <;> norm_num1
  all_goals omega

lemma coefficient_split (hp : p ∈ chords n) (hq : q ∈ chords n) :
    coefficient (splitDistance p) q = if p = q then 1 else 0 := by
  have a : coefficient (splitDistance p) q =
      -((bit p (after q.1) - bit p q.1) * (bit p (after q.2) - bit p q.2)) := by
    simp only [coefficient,split_bit]
    ring
  have l := chord_iff.mp hp
  have m := chord_iff.mp hq
  rw [a,jump hp,jump hp]
  simp only [Prod.ext_iff]
  split_ifs <;> norm_num1
  all_goals omega

lemma coefficient_sum (w : Chord n → ℝ) (q : Chord n) :
    coefficient (reconstruct w) q = ∑ p ∈ chords n, w p * coefficient (splitDistance p) q := by
  simp only [coefficient,reconstruct,← sum_add_distrib,← sum_sub_distrib,sum_div]
  exact sum_congr rfl (fun _ _ => by ring)

lemma coefficient_rec (w : Chord n → ℝ) (hq : q ∈ chords n) :
    coefficient (reconstruct w) q = w q := by
  rw [coefficient_sum]
  apply Eq.trans (b := ∑ p ∈ chords n, if p = q then w p else 0)
  · refine sum_congr rfl ?_
    intro p k; rw [coefficient_split k hq]; split <;> simp
  · simp [hq]

lemma table_ext (h : isDissimilarity d) (g : isDissimilarity o)
    (e : ∀ p ∈ chords n, d p.1 p.2 = o p.1 p.2) : d = o := by
  funext i j
  rcases lt_trichotomy i j with t|rfl|t
  · exact e (i,j) (chord_iff.mpr t)
  · rw [h.2,g.2]
  · rw [h.1,g.1]; exact e (j,i) (chord_iff.mpr t)

abbrev Entries (n : ℕ) := ↥(chords n) → ℝ

def embed (u : Entries n) (q : Chord n) : ℝ := if h : q ∈ chords n then u ⟨q,h⟩ else 0

def design (n : ℕ) : Entries n →ₗ[ℝ] Entries n where
  toFun u p := reconstruct (embed u) p.val.1 p.val.2
  map_add' u v := by
    funext p
    simp only [reconstruct,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl (fun _ h => by simp [embed,h,add_mul])
  map_smul' r u := by
    funext p
    simp only [reconstruct,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun _ h => by simp [embed,h,mul_assoc])

lemma onto (n : ℕ) : Function.Surjective (design n) := by
  apply LinearMap.surjective_of_injective
  intro u v h
  have a := table_ext (rec_dis (embed u)) (rec_dis (embed v))
    (fun p d => congrFun h (⟨p,d⟩ : ↥(chords n)))
  funext p
  have k := coefficient_rec (embed u) p.property
  rw [a,coefficient_rec _ p.property] at k
  simpa [embed,p.property] using k.symm

/-- `thm:basis` The signed inverse reconstructs every symmetric array with zero diagonal. -/
theorem Proof.circular_coordinates {n : ℕ} (d : Distance n) (hd : isDissimilarity d) :
    reconstruct (coefficient d) = d ∧
      (∀ w : Chord n → ℝ, reconstruct w = d →
        ∀ p ∈ chords n, coefficient d p = w p) ∧
      (circular d ↔ ∀ p ∈ chords n, 0 ≤ coefficient d p) := by
  obtain ⟨z,hz⟩ := onto n (fun p => d p.val.1 p.val.2)
  have a := table_ext (rec_dis (embed z)) hd
    (fun p k => congrFun hz (⟨p,k⟩ : ↥(chords n)))
  have b (w) (s : reconstruct w = d) (p) (e : p ∈ chords n) : coefficient d p = w p := by
    rw [← s,coefficient_rec _ e]
  have c : reconstruct (coefficient d) = d := by
    apply Eq.trans _ a
    funext i j
    exact sum_congr rfl (fun p e => by rw [b _ a _ e])
  refine ⟨c,b,⟨?_,fun g => ⟨_,g,c⟩⟩⟩
  rintro ⟨w,h,f⟩ p e
  rw [b _ f _ e]
  exact h _ e

end
end CircularValidation
