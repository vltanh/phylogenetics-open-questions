import HolderMAP.Optimization

/-! Literal mutation histories and the three observed DNA words. -/

namespace HolderMAP

open Finset

noncomputable section

/-- One step changes one coordinate to a different DNA letter. -/
inductive JCReach {n : ℕ} : ℕ → Word n → Word n → Prop
  | nil (x : Word n) : JCReach 0 x x
  | cons {k : ℕ} {x z y : Word n} :
      hammingDist x z = 1 → JCReach k z y → JCReach (k+1) x y

theorem reach_distance_le {n k : ℕ} {x y : Word n} (h : JCReach k x y) :
    hammingDist x y ≤ k := by
  induction h with
  | nil x => simp
  | @cons k x z y hadj hpath ih =>
      have ht := hammingDist_triangle x z y
      omega

@[simp] theorem reach_zero_iff {n : ℕ} {x y : Word n} : JCReach 0 x y ↔ x=y := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact JCReach.nil _

@[simp] theorem reach_one_iff {n : ℕ} {x y : Word n} :
    JCReach 1 x y ↔ hammingDist x y = 1 := by
  constructor
  · intro h
    cases h with
    | cons hadj hpath =>
        cases hpath
        exact hadj
  · intro h
    exact JCReach.cons h (JCReach.nil _)

/-- Two informative positions followed by common zero letters. -/
def dataWord (n : ℕ) (a : Fin 4) : Word n :=
  fun i => if i.val < 2 then a else 0

def Realizable (n a b c : ℕ) : Prop :=
  ∃ z : Word n,
    JCReach a z (dataWord n 0) ∧ JCReach b z (dataWord n 1) ∧
      JCReach c z (dataWord n 2)

theorem dataWord_distance {n : ℕ} (hn : 2 ≤ n) (a b : Fin 4) (hab : a ≠ b) :
    hammingDist (dataWord n a) (dataWord n b) = 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0,i1,Fin.ext_iff]
  have hm : ∀ i : Fin n, dataWord n a i ≠ dataWord n b i ↔ i.val < 2 := by
    intro i
    by_cases hi : i.val < 2 <;> simp [dataWord,hi,hab]
  have hset : (univ.filter fun i : Fin n => i.val < 2) = {i0,i1} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    simp only [i0,i1,Fin.ext_iff]
    omega
  simp only [hammingDist, hm]
  rw [hset]
  simp [h01]

theorem short_to_dataWord {n : ℕ} (hn : 2 ≤ n) (z : Word n) (a : Fin 4)
    (h : hammingDist z (dataWord n a) ≤ 1) :
    z ⟨0, by omega⟩ = a ∨ z ⟨1, by omega⟩ = a := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0,i1,Fin.ext_iff]
  by_contra hh
  push_neg at hh
  have hz0 : z i0 ≠ a := hh.1
  have hz1 : z i1 ≠ a := hh.2
  have hsub : ({i0,i1} : Finset (Fin n)) ⊆
      univ.filter (fun i => z i ≠ dataWord n a i) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp [dataWord,i0,hz0]
    · simp [dataWord,i1,hz1]
  have hc := Finset.card_le_card hsub
  have hcard : ({i0,i1} : Finset (Fin n)).card = 2 := by simp [h01]
  rw [hcard] at hc
  change 2 ≤ hammingDist z (dataWord n a) at hc
  omega

theorem no_common_radius_one {n : ℕ} (hn : 2 ≤ n) (z : Word n) :
    ¬ (hammingDist z (dataWord n 0) ≤ 1 ∧
       hammingDist z (dataWord n 1) ≤ 1 ∧
       hammingDist z (dataWord n 2) ≤ 1) := by
  rintro ⟨h0,h1,h2⟩
  have h0' := short_to_dataWord hn z 0 h0
  have h1' := short_to_dataWord hn z 1 h1
  have h2' := short_to_dataWord hn z 2 h2
  rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;>
    rcases h2' with h2' | h2' <;> omega

theorem impossible_middle {n : ℕ} (hn : 2 ≤ n) : ¬ Realizable n 1 1 1 := by
  rintro ⟨z,h0,h1,h2⟩
  exact no_common_radius_one hn z
    ⟨reach_distance_le h0,reach_distance_le h1,reach_distance_le h2⟩

theorem single_update_distance {n : ℕ} (x : Word n) (i : Fin n) (a : Fin 4)
    (ha : a ≠ x i) : hammingDist x (Function.update x i a) = 1 := by
  have hset : (univ.filter fun j : Fin n => x j ≠ Function.update x i a j) = {i} := by
    ext j
    by_cases hji : j=i
    · subst j
      simp [ha,Ne.symm ha]
    · simp [hji,Function.update_of_ne hji]
  rw [hammingDist,hset]
  simp

theorem dataWord_two_steps {n : ℕ} (hn : 2 ≤ n) (a b : Fin 4) (hab : a ≠ b) :
    JCReach 2 (dataWord n a) (dataWord n b) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0,i1,Fin.ext_iff]
  let z := Function.update (dataWord n a) i0 b
  have hz : z i1 = a := by
    simp [z,Function.update_of_ne (Ne.symm h01),dataWord,i1]
  have hfirst : hammingDist (dataWord n a) z = 1 := by
    apply single_update_distance
    simpa [dataWord,i0] using Ne.symm hab
  have hlast : Function.update z i1 b = dataWord n b := by
    funext i
    by_cases hi0 : i=i0
    · subst i
      simp [z,Function.update_of_ne h01,dataWord,i0]
    by_cases hi1 : i=i1
    · subst i
      simp [dataWord,i1]
    have hi : ¬ i.val < 2 := by
      simp only [i0,i1,Fin.ext_iff] at hi0 hi1
      omega
    simp [z,Function.update_of_ne hi0,Function.update_of_ne hi1,dataWord,hi]
  have hsecond : hammingDist z (dataWord n b) = 1 := by
    rw [← hlast]
    exact single_update_distance z i1 b (by simpa [hz] using Ne.symm hab)
  exact JCReach.cons hfirst (JCReach.cons hsecond (JCReach.nil _))

theorem corners_realizable {n a b c : ℕ} (hn : 2 ≤ n) (h : IsCorner a b c) :
    Realizable n a b c := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨dataWord n 0,JCReach.nil _,
      dataWord_two_steps hn 0 1 (by decide),dataWord_two_steps hn 0 2 (by decide)⟩
  · exact ⟨dataWord n 1,dataWord_two_steps hn 1 0 (by decide),
      JCReach.nil _,dataWord_two_steps hn 1 2 (by decide)⟩
  · exact ⟨dataWord n 2,dataWord_two_steps hn 2 0 (by decide),
      dataWord_two_steps hn 2 1 (by decide),JCReach.nil _⟩

theorem corner_realizable {n : ℕ} (hn : 2 ≤ n) : Realizable n 0 2 2 :=
  corners_realizable hn (Or.inl ⟨rfl,rfl,rfl⟩)

theorem exact_realizable_optimum (n : ℕ) (hn : 4 ≤ n) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (a b c : ℕ) (hreal : Realizable n a b c) :
    starScore n t a b c ≤ starScore n t 0 2 2 ∧
      (starScore n t a b c = starScore n t 0 2 2 ↔ IsCorner a b c) := by
  apply exact_runner_up n hn t ht0 ht1 a b c
  rintro ⟨rfl,rfl,rfl⟩
  exact impossible_middle (by omega) hreal

/-- The radial factors used by `starScore` are exactly the full-word factors. -/
theorem score_uses_literal_words (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (a b c : ℕ) :
    starScore n t a b c =
      countWeight t a * countWeight t b * countWeight t c *
      wordProb n (a+b) (dataWord n 0) (dataWord n 1) *
      wordProb n (a+c) (dataWord n 0) (dataWord n 2) *
      wordProb n (b+c) (dataWord n 1) (dataWord n 2) := by
  simp only [wordProb_eq_pairProb (by omega : 0<n),
    dataWord_distance hn 0 1 (by decide),dataWord_distance hn 0 2 (by decide),
    dataWord_distance hn 1 2 (by decide)]
  rfl

end

end HolderMAP
