module
public import GridSampling.Envelopes
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp

/-! Strict sign patterns of the PAM250 block score differences. -/
@[expose] public noncomputable section
namespace GridSampling
open Letter

theorem pam_switch (j : ℕ) (x y : ℝ) :
    (44*(j:ℝ) < 50*(j:ℝ)-2*j*x-2*y ↔ y < (j:ℝ)*(3-x)) ∧
    (44*(j:ℝ) = 50*(j:ℝ)-2*j*x-2*y ↔ y = (j:ℝ)*(3-x)) := by
  constructor <;> constructor <;> intro <;> linarith

def suffix (S : Finset ℕ) (j : ℕ) := S.filter (j ≤ ·)
theorem strict_suffix (S : Finset ℕ) (j : ℕ) (hj : 10 ≤ j) :
    ∃ x y, FanCell S (suffix S j) x y := by
  let d : ℝ := 2*j-1
  have hj' : (10:ℝ) ≤ j := by exact_mod_cast hj
  have hd : 1 ≤ d := by unfold d; linarith
  have pd : 0 < d := by linarith
  let x := 3-2/d
  have he : ∀ k : ℕ, (k:ℝ)*(3-x) = (2*k:ℝ)/d := by
    intro k; unfold x; rw [sub_sub_cancel]; ring
  refine ⟨x,1,?_,?_,by norm_num,by norm_num,?_,?_⟩
  · have : 2/d < 3 := by rw [div_lt_iff₀ pd]; linarith
    unfold x; linarith
  · have := div_pos (show (0:ℝ)<2 by norm_num) pd
    unfold x; linarith
  · intro k _ eq
    rw [he,div_eq_iff pd.ne',one_mul] at eq
    unfold d at eq
    have h : 2*k+1=2*j := by exact_mod_cast (show (2:ℝ)*k+1=2*j by linarith)
    omega
  ext k
  simp only [suffix,Finset.mem_filter,he,lt_div_iff₀ pd,one_mul]
  have iff : d < 2*k ↔ j ≤ k := by
    unfold d
    rw [sub_lt_iff_lt_add]
    have h : (2*(j:ℝ) < 2*k+1) ↔ 2*j < 2*k+1 := by exact_mod_cast Iff.rfl
    rw [h]; omega
  rw [iff]

theorem fan_lattice (S T : Finset ℕ) (large : ∀ j ∈ S, 10 ≤ j) :
    (∃ x y : ℤ, FanCell S T x y) ↔ T = ∅ ∨ T = S := by
  constructor
  · rintro ⟨x,y,_,_,hy,hy',_,rfl⟩
    have ypos : (1:ℝ) ≤ y := by
      have : (0:ℤ) < y := by exact_mod_cast hy
      exact_mod_cast (show 1 ≤ y by omega)
    by_cases e : x < 3
    · have hx : (x:ℝ) ≤ 2 := by exact_mod_cast (show x ≤ 2 by omega)
      right; ext i
      rw [Finset.mem_filter]
      exact and_iff_left_of_imp (fun h => by
        have : (10:ℝ) ≤ i := by exact_mod_cast large i h
        nlinarith)
    have hx : (3:ℝ) ≤ x := by exact_mod_cast le_of_not_gt e
    left
    ext i
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false,not_and,not_lt]
    intro
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) hy.le
  rintro (rfl|rfl)
  · refine ⟨3,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    ext; norm_num
  refine ⟨2,1,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · intro i hi
    have h : (10:ℝ) ≤ i := by exact_mod_cast large _ hi
    push_cast; linarith
  ext i
  rw [Finset.mem_filter]
  exact (and_iff_left_of_imp (fun h => by
    have : (10:ℝ) ≤ i := by exact_mod_cast large i h
    push_cast; linarith)).symm

theorem fan_count (S : Finset ℕ) (ne : S.Nonempty) (large : ∀ j ∈ S, 10 ≤ j) :
    ∃ cells grid : Finset (Finset ℕ),
      (∀ T, T ∈ cells ↔ ∃ x y : ℝ, FanCell S T x y) ∧
      (∀ T, T ∈ grid ↔ ∃ x y : ℤ, FanCell S T x y) ∧
      cells.card = S.card+1 ∧ grid.card = 2 ∧ (cells \ grid).card = S.card-1 := by
  let C := insert (∅ : Finset ℕ) (S.image (suffix S))
  let G : Finset (Finset ℕ) := {∅,S}
  have allC : ∀ T, T ∈ C ↔ ∃ x y : ℝ, FanCell S T x y := by
    intro T
    rw [Finset.mem_insert,Finset.mem_image]
    constructor
    · rintro (rfl|⟨j,hj,rfl⟩)
      · obtain ⟨x,y,h⟩ := (fan_lattice S ∅ large).mpr (.inl rfl)
        exact ⟨x,y,h⟩
      exact strict_suffix S j (large _ hj)
    rintro ⟨x,y,_,_,hy,_,_,rfl⟩
    let T := S.filter (fun j : ℕ => y < (j:ℝ)*(3-x))
    by_cases e : T = ∅
    · exact .inl e
    have h := Finset.ne_empty_iff_nonempty.mp e
    let j := T.min' h
    obtain ⟨hj,hx⟩ := Finset.mem_filter.mp (T.min'_mem h)
    have pos : 0 ≤ 3-x := by
      by_contra! hn
      exact (not_le.mpr (hy.trans hx)) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le)
    right
    refine ⟨j,hj,?_⟩
    ext i
    rw [suffix,Finset.mem_filter]
    constructor
    · rintro ⟨hi,hji⟩
      exact Finset.mem_filter.mpr ⟨hi,hx.trans_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hji) pos)⟩
    intro hi
    exact ⟨(Finset.mem_filter.mp hi).1,T.min'_le _ hi⟩
  have allG : ∀ T, T ∈ G ↔ ∃ x y : ℤ, FanCell S T x y :=
    fun T => by simp [G,fan_lattice S T large]
  have card : C.card = S.card+1 := by
    have self : ∀ i ∈ S, i ∈ suffix S i := fun i hi => by simp [suffix,hi]
    have inj : Set.InjOn (suffix S) ↑S := by
      intro i hi j hj e
      have u := self i hi
      have v := self j hj
      rw [e] at u
      rw [←e] at v
      exact le_antisymm (Finset.mem_filter.mp v).2 (Finset.mem_filter.mp u).2
    have no : ∅ ∉ S.image (suffix S) := by
      intro hn
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hn
      have := self i hi
      simp [e] at this
    exact (Finset.card_insert_of_notMem no).trans (congrArg (·+1) (Finset.card_image_of_injOn inj))
  have gcard : G.card = 2 := Finset.card_pair (Finset.ne_empty_iff_nonempty.mpr ne).symm
  have sub : G ⊆ C := by
    intro T ht
    obtain ⟨x,y,h⟩ := (allG T).mp ht
    exact (allC T).mpr ⟨x,y,h⟩
  exact ⟨C,G,allC,allG,card,gcard,by rw [Finset.card_sdiff_of_subset sub,card,gcard]; omega⟩
end GridSampling
