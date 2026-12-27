module

public import CircularValidation.Intrinsic

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}

variable {B : Fin n → Prop}


lemma within.reindex (h : within ε o d) (σ : Order n) :
    within ε (inOrder σ o) (inOrder σ d) := fun i j => h (σ i) (σ j)

lemma within.mono (h : within ε o d) (k : ε ≤ η) : within η o d :=
  fun i j => (h i j).trans k

lemma isDissimilarity.reindex (h : isDissimilarity d) (σ : Order n) :
    isDissimilarity (inOrder σ d) := ⟨fun _ _ => h.1 _ _, fun _ => h.2 _⟩

lemma within.coeff (h : within ε o d) (p : Chord n) :
    |coefficient o p - coefficient d p| ≤ 2 * ε := by
  have a := abs_le.mp (h p.1 p.2)
  have b := abs_le.mp (h (after p.1) (after p.2))
  have c := abs_le.mp (h p.1 (after p.2))
  have e := abs_le.mp (h (after p.1) p.2)
  simp only [coefficient]
  rw [abs_le];constructor <;> linarith

/-- `lem:coord` Entrywise control bounds all signed coordinates in every order. -/
theorem Proof.coordinate_error {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (σ : Order n) (p : Chord n) :
    |coefficient (inOrder σ observed) p - coefficient (inOrder σ d) p| ≤ 2 * ε := by
  exact (h.reindex σ).coeff p

lemma errMax {a b c e : ℝ} (h : |a-b| ≤ ε) (t : |c-e| ≤ ε) :
    |max a c - max b e| ≤ ε := by
  rw [abs_le] at *
  rw [max_def,max_def]
  split_ifs <;> constructor <;> linarith

lemma errMin {a b c e : ℝ} (h : |a-b| ≤ ε) (t : |c-e| ≤ ε) :
    |min a c - min b e| ≤ ε := by
  rw [abs_le] at *
  rw [min_def,min_def]
  split_ifs <;> constructor <;> linarith

lemma errSub {a b c e : ℝ} (h : |a-b| ≤ ε) (t : |c-e| ≤ ε) :
    |(a-c)-(b-e)| ≤ 2*ε := by
  rw [abs_le] at *
  constructor <;> linarith

lemma sum_errors (h : within ε o d) (q : Quartet n) :
    |firstSum o q - firstSum d q| ≤ 2*ε ∧
    |diagonal o q - diagonal d q| ≤ 2*ε ∧
    |thirdSum o q - thirdSum d q| ≤ 2*ε := by
  have k (a b c e) : |o a b + o c e - (d a b + d c e)| ≤ 2*ε := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (h a b),abs_le.mp (h c e)]
  exact ⟨k _ _ _ _,k _ _ _ _,k _ _ _ _⟩

/-- `lem:gap` The largest-minus-middle quartet gap has entrywise error at most four radii. -/
theorem Proof.quartet_gap_error {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (q : Quartet n) :
    |gap observed q - gap d q| ≤ 4 * ε := by
  obtain ⟨a,b,c⟩ := sum_errors h q
  rw [gap_form,gap_form,show 4*ε = 2*(2*ε) by ring]
  exact errSub (errMax a (errMax b c)) (errMax (errMin a b) (errMax (errMin a c) (errMin b c)))

lemma contrast_error (h : within ε o d) (q : Quartet n) :
    |contrast o q - contrast d q| ≤ 2*ε := by
  obtain ⟨a,b,c⟩ := sum_errors h q
  have e : |(0:ℝ)-0| ≤ 2*(2*ε) := by rw [sub_self,abs_zero];linarith [abs_nonneg (firstSum o q - firstSum d q)]
  have t := errMax e (errMax (errSub b a) (errSub c a))
  unfold contrast
  rw [abs_le] at *
  constructor <;> linarith

lemma contrast_le_iso (d : Distance n) (p : paired B t) :
    isolation d B ≤ contrast d t := by
  apply csInf_le _ (show contrast d t ∈ {r : ℝ | ∃ q, paired B q ∧ contrast d q = r} from
    ⟨t,p,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨q,_,rfl⟩
  exact contrast_nn _ _

lemma iso_ge (d : Distance n) (u : properSide B)
    (f : ∀ t, paired B t → ε ≤ contrast d t) : ε ≤ isolation d B := by
  obtain ⟨⟨a,h⟩,⟨b,k⟩⟩ := u
  refine le_csInf ⟨_,⟨a,a,b,b⟩,.inl ⟨h,h,k,k⟩,rfl⟩ ?_
  rintro _ ⟨t,p,rfl⟩
  exact f t p

def rekey (σ : Order n) (t : Quartet n) : Quartet n := ⟨σ t.a,σ t.b,σ t.c,σ t.e⟩

lemma properSide.reindex (h : properSide B) (σ : Order n) : properSide (B ∘ σ) := by
  obtain ⟨⟨i,t⟩,⟨j,r⟩⟩ := h
  exact ⟨⟨σ.symm i,by simpa⟩,⟨σ.symm j,by simpa⟩⟩

/-- `thm:invariant` Isolation is invariant under a change of order and simultaneous within two radii. -/
theorem Proof.isolation_error {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (B : Fin n → Prop) (b : properSide B) (σ : Order n) :
    isolation (inOrder σ d) (B ∘ σ) = isolation d B ∧
      |isolation observed B - isolation d B| ≤ 2 * ε := by
  constructor
  · apply le_antisymm
    · apply iso_ge _ b
      intro q p
      have t : paired (B ∘ σ) (rekey σ.symm q) := by simpa [paired,side,rekey]
      simpa [contrast,diagonal,thirdSum,firstSum,inOrder,rekey]
        using contrast_le_iso (inOrder σ d) t
    · apply iso_ge _ (b.reindex σ)
      intro q p
      exact contrast_le_iso d (t := rekey σ q) p
  rw [abs_le]
  constructor
  · have k : isolation d B - 2*ε ≤ isolation observed B := by
      apply iso_ge _ b
      intro t w
      linarith [abs_le.mp (contrast_error h t),contrast_le_iso d w]
    linarith
  · apply sub_le_comm.mp
    apply iso_ge _ b
    intro t w
    linarith [abs_le.mp (contrast_error h t),contrast_le_iso observed w]

end
end CircularValidation
