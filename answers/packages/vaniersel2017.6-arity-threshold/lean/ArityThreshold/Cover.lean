module
public import ArityThreshold.Pair
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

theorem cover_bound {n k L : ℕ} (M : Net n) (T : Finset (Fin n) → Net k)
    (m : Reduced M) (l : Function.Injective M.leaf)
    (B : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℕ)
    (cover : ∀ x y : Fin n, L ≤ ∑ X ∈ B, if x ∈ X ∧ y ∈ X then w X else 0)
    (sub : ∀ X ∈ B, ∃ e : Fin k ↪ Fin n, X = univ.image e ∧ Subnet M e (T X))
    (lt : ∀ X ∈ B, Function.Injective (T X).leaf) :
    (M.size-n) * L ≤ ∑ X ∈ B, ((T X).size-k)*w X := by
  rw [← inside_card M l]
  calc
    _ = ∑ _v ∈ inside M, L := by simp
    _ ≤ ∑ v ∈ inside M, ∑ X ∈ B, if Seen M X v then w X else 0 := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨x,y,h⟩ := vertex_visible M m v (fun i e =>
        (mem_sdiff.mp hv).2 (mem_image.mpr ⟨i,mem_univ _,e⟩))
      apply (cover x y).trans
      refine sum_le_sum fun X _ => ?_
      by_cases a : x ∈ X ∧ y ∈ X
      · simp [a,h X a.1 a.2]
      simp [a]
    _ = ∑ X ∈ B, ((inside M).filter (Seen M X)).card * w X := by
      rw [sum_comm]
      apply sum_congr rfl
      intro X _
      rw [← sum_filter]
      simp
    _ ≤ _ := by
      refine sum_le_sum fun X hx => Nat.mul_le_mul_right _ ?_
      obtain ⟨e,z,s⟩ := sub X hx
      rw [← inside_card _ (lt X hx)]
      exact card_local s z

theorem determines_iff {n k : ℕ} (e : Finset (Fin n) → (Fin k ↪ Fin n))
    (T : Finset (Fin n) → Net k) (hk : 2 ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf)
    (f : Net n → ℕ) (v : ℕ) :
    (fibre e T).image f = {v} ↔
    (∃ M, Realizes M e T) ∧ (∀ M, Realizes M e T → f M = v) := by
  constructor
  · intro eq
    obtain ⟨M,h,_⟩ := (property_range e T hk kn lt f v).mp (by simp [eq])
    refine ⟨⟨M,h⟩, fun N g => ?_⟩
    have mem := (property_range e T hk kn lt f (f N)).mpr ⟨N,g,rfl⟩
    simpa [eq] using mem
  rintro ⟨⟨M,h⟩,c⟩
  ext u
  rw [property_range e T hk kn lt,mem_singleton]
  exact ⟨fun ⟨N,g,a⟩ => a.symm.trans (c N g),fun a => ⟨M,h,(c M h).trans a.symm⟩⟩

theorem information_gain {n j k : ℕ}
    (e : Finset (Fin n) → (Fin k ↪ Fin n)) (T : Finset (Fin n) → Net k)
    (b : Finset (Fin n) → (Fin j ↪ Fin n)) (U : Finset (Fin n) → Net j)
    (hj : 2 ≤ j) (jk : j ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf)
    (lu : ∀ X ∈ univ.powersetCard j, Function.Injective (U X).leaf)
    (f : Net n → ℕ) (M : Net n) (t : Realizes M e T) (u : Realizes M b U) :
    ((fibre e T).image f = {f M} ∧ (fibre b U).image f ≠ {f M}) ↔
      (∀ N, Realizes N e T → f N = f M) ∧ (∃ N, Realizes N b U ∧ f N ≠ f M) := by
  rw [determines_iff e T (hj.trans jk) kn lt,ne_eq,determines_iff b U hj (jk.trans kn) lu]
  have a : ∃ N, Realizes N e T := ⟨_,t⟩
  have c : ∃ N, Realizes N b U := ⟨_,u⟩
  simp only [a,c,true_and,not_forall,exists_prop,ne_eq]

end ArityThreshold
