module
public import GridSampling.Pieces

/-! Optimal local choices concatenate across intact delimiters. -/
@[expose] public noncomputable section
namespace GridSampling
open Letter

theorem pam_witness (j : ℕ) (hj : 0<j) (x y : ℝ) :
    ∃ z, valid z (pamWord j true) (pamWord j false) ∧
      net true x y z false false = peak true x y j := by
  rcases le_total (44*(j:ℝ)) (50*j-2*j*x-2*y) with hb|hb
  · let w := List.replicate (5*j) A
    let z : Alignment := List.replicate j (none,some B) ++ diag w ++ List.replicate j (some B,none)
    have nw : w ≠ [] := by simp [w]; omega
    refine ⟨z,?_,?_⟩
    · obtain ⟨l,r,h⟩ := diag_rows w
      simp [valid,z,l,r,h,pamWord,w] at *
    have r : raw true z = 50*j := by
      simp [z,raw,w,diag,reward,pamPair,pam]
      omega
    have fee : gapScore x y .aligned z = 2*j*x + 2*y := by
      unfold z
      rw [List.append_assoc,gap_join _ _ _ nw]
      have fr : ∀ c : Col, kind c ≠ .aligned → gapScore x y .aligned (List.replicate j c) = j*x+y := by
        intro c hc
        simpa [gapScore] using gap_run x y c j hj hc []
      rw [fr _ (by simp [kind]),fr _ (by simp [kind])]
      ring
    change (raw true z:ℝ) - gapScore x y .aligned z = _
    rw [r,fee]
    simp [peak,max_eq_right hb]
    ring
  let z := List.replicate j (pair A B) ++ List.replicate (4*j) (pair A A) ++
    List.replicate j (pair B A)
  have good : valid z (pamWord j true) (pamWord j false) := by
    simp [valid,z,pamWord,pair,-List.append_assoc]
    simp [List.append_assoc,show j+4*j=5*j by omega,show 4*j+j=5*j by omega]
  have r : raw true z = 44*j := by
    simp [z,raw,pair,reward,pamPair,pam]
    omega
  have fee : gapScore x y .aligned z = 0 := by
    have aux : ∀ (n : ℕ) (a b : Letter) (p : Alignment),
        gapScore x y .aligned (List.replicate n (pair a b) ++ p) = gapScore x y .aligned p := by
      intro n a b p
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ,List.cons_append]
        simpa [gapScore,kind] using ih
    rw [show z = z ++ [] by simp]
    unfold z
    rw [List.append_assoc,List.append_assoc,aux,aux,aux]
    rfl
  refine ⟨z,good,?_⟩
  change (raw true z:ℝ) - gapScore x y .aligned z = _
  rw [r,fee]
  simp [peak,max_eq_left hb]

theorem local_witness (m : Bool) (j : ℕ) (hj : 0<j) (x y : ℝ) :
    ∃ z, valid z (letters m j true) (letters m j false) ∧
      net m x y z false false = peak m x y j := by
  cases m
  · exact alternating_witness j hj x y
  exact pam_witness j hj x y

theorem aft_witness (m : Bool) (js : List ℕ) (pos : ∀ j ∈ js, 0 < j)
    (g : List Letter) (hg : Guard g) (ne : g ≠ []) (x y : ℝ) :
    ∃ z, valid z (aft m g js true) (aft m g js false) ∧
      net m x y z false false = total m g js x y ∧ ∃ q, diag g ++ z = q ++ diag g := by
  induction js with
  | nil => exact ⟨[],by simp [valid,aft],by simp [net,raw,trim,gapScore,total],[],by simp⟩
  | cons j js ih =>
    obtain ⟨w,⟨l,r,h⟩,hw,q,hq⟩ := ih (by intro i hi; exact pos i (by simp [hi]))
    obtain ⟨p,⟨l',r',h'⟩,hp⟩ := local_witness m j (pos j (by simp)) x y
    obtain ⟨gl,gr,gh⟩ := diag_rows g
    refine ⟨p ++ (diag g ++ w), ?_, ?_, diag g ++ p ++ q, ?_⟩
    · simp [valid,l,r,h,l',r',h',gl,gr,gh]
    · change (raw m (p ++ (diag g ++ w)):ℝ) - gapScore x y .aligned (p ++ (diag g ++ w)) = _
      rw [raw_app,raw_app,diag_score m hg,gap_join x y g ne,total_cons]
      simp only [net,trim,Bool.false_eq_true,ite_false] at hp hw
      push_cast
      linarith
    rw [hq]; simp

theorem full_witness (m b : Bool) (U : ℕ) (js : List ℕ) (pos : ∀ j ∈ js, 0 < j) (x y : ℝ) :
    ∃ z, valid z (delimiter U ++ aft m (delimiter U) js true)
      (delimiter U ++ aft m (delimiter U) js false) ∧
      net m x y z b b = base m (delimiter U) + total m (delimiter U) js x y := by
  let g := delimiter U
  have eq : g = List.replicate U C ++ D::chunk U U := chunk_succ U U
  have ne : g ≠ [] := by simp [eq]
  have hg : Guard g := by
    intro c hc
    simp [g,delimiter,List.mem_flatten] at hc
    grind
  obtain ⟨w,⟨l,r,h⟩,hw,q,hq⟩ := aft_witness m js pos g hg ne x y
  obtain ⟨gl,gr,gh⟩ := diag_rows g
  refine ⟨diag g ++ w, ?_, ?_⟩
  · change valid _ (g ++ aft m g js true) (g ++ aft m g js false)
    simp [valid,l,r,h,gl,gr,gh]
  have tt : trim (diag g ++ w) b b = diag g ++ w := by
    cases b
    · rfl
    have drop : ∀ a : List Letter, a ≠ [] → ∀ p : Alignment,
        (diag a ++ p).dropWhile skipGap = diag a ++ p := by
      rintro (_|⟨c,t⟩) hh p
      · contradiction
      simp [diag,skipGap,kind]
    have rev : (diag g).reverse = diag g.reverse := by simp [diag]
    simp only [trim,ite_true,drop g ne]
    rw [hq,List.reverse_append,rev,
      drop g.reverse (by simpa using ne),←rev,←List.reverse_append,List.reverse_reverse]
  rw [net,tt,raw_app,diag_score m hg,gap_diag,Nat.cast_add]
  change (raw m w:ℝ) - gapScore x y .aligned w = _ at hw
  change (base m g:ℝ) + _ - _ = (base m g:ℝ) + total m g js x y
  linarith
end GridSampling
