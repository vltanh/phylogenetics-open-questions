module

public import QuartetBlob.Genie

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob Finset

variable {q m n : ℕ} [NeZero n]

theorem sample_lower (p : 0 < q) (size : 2*q+3 ≤ n ∧ n ≤ 2*q+4)
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
    (Ω : Type) [Fintype Ω] (wt : Ω → ℝ)
    (pos : ∀ x, 0 ≤ wt x) (total : ∑ x, wt x = 1)
    (choices : Ω → (Fin q → Fin m → Bool) → Fin m → Switch)
    (localLaw : ∀ x w j (i : Fin q), choices x w j (handle i.val) = w i j)
    (guess : (Fin m → Support n) → Support n → ℝ)
    (nonneg : ∀ row s, 0 ≤ guess row s) (sub : ∀ row, ∑ s, guess row s ≤ 1) :
    ∃ P, Polygon n P (q+n) ∧ hybrids P = ears q ∧
      (∀ e ∈ imageSet n P,
        (∃ i < q, ∀ z : Switch, z (handle i) = true → e ∈ imageAt n z P) ∨
        (∃ i < q, ∃ o : Bool, ∀ z : Switch, z 1 = o → z (handle i) = false →
          e ∈ imageAt n z P)) ∧
      ∑ w, historyMass t w * ∑ x, wt x *
        guess (fun j => imageAt n (choices x w j) P) (imageSet n P) ≤
          (1 - (1-t)^m/2)^q := by
  classical
  obtain ⟨F,r,u,y,d⟩ := flip_family q n p size
  let ext (b : Fin q → Bool) (i : ℕ) := if h : i < q then b ⟨i,h⟩ else false
  let realSupport (b : Fin q → Bool) := imageSet n (F (ext b))
  have bit (b : Fin q → Bool) (i : Fin q) :
      privateKey n i.val ∈ realSupport b ↔ b i = true := by
    unfold realSupport
    rw [mem_imageSet]
    constructor
    · rintro ⟨w,v⟩
      simpa [ext] using ((u _ _ i.isLt w).mp v).1
    intro g
    exact ⟨fun _ => true,(u _ _ i.isLt _).mpr ⟨by simp [ext,g],rfl⟩⟩
  have inj : Function.Injective realSupport := by
    intro a b e
    funext i
    have h := bit a i
    rw [e,bit] at h
    exact Bool.eq_iff_iff.mpr h.symm
  let row (w : Fin q → Fin m → Bool) (a : Fin q → Bool) (x : Ω) :=
    fun j => imageAt n (choices x w j) (F (ext a))
  let g := fun w a b => ∑ x, wt x * guess (row w a x) (realSupport b)
  have low : ∀ w a b, 0 ≤ g w a b :=
    fun _ _ _ => sum_nonneg (fun _ _ => mul_nonneg (pos _) (nonneg _ _))
  have up (w a) : ∑ b, g w a b ≤ 1 := by
    unfold g
    rw [sum_comm,←total]
    refine sum_le_sum fun x _ => ?_
    rw [←mul_sum]
    apply mul_le_of_le_one_right (pos x)
    rw [←sum_image (f:=guess (row w a x)) inj.injOn]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => nonneg _ _)).trans (sub _)
  obtain ⟨_,b,v⟩ := revelation_bound q m t lo hi g low up
  refine ⟨_,(r (ext b)).1,(r (ext b)).2,d _,?_⟩
  have same (w) (x) : row w (answers w b) x = row w b x := by
    funext j
    apply y
    intro i hi s
    have z : revealed w ⟨i,hi⟩ := ⟨j,(localLaw x w j ⟨i,hi⟩).symm.trans s⟩
    simp [ext,hi,answers,z]
  unfold g at v
  simp_rw [same] at v
  exact v

end QuartetBlobProof
