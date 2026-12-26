import BroomToric.FullModel

/-! State interchange and the 2m distinct obstructed multidegrees. -/
namespace BroomToric

private theorem flip_index_bound (m : ℕ) (x : Atom) : index (flipAtom m x) ≤ m := by
  cases x <;> simp [flipAtom, index, Nat.sub_le]

private theorem flip_atom_twice (m : ℕ) (x : Atom) (hx : index x ≤ m) :
    flipAtom m (flipAtom m x) = x := by
  cases x <;> simp only [index, flipAtom] at * <;>
    congr 1 <;> omega

theorem allowed_flip (m : ℕ) (M : Monomial) : Allowed m (flipMonomial m M) := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
  exact flip_index_bound m y

theorem flip_twice (m : ℕ) (M : Monomial) (hM : Allowed m M) :
    flipMonomial m (flipMonomial m M) = M := by
  unfold flipMonomial
  rw [Multiset.map_map]
  calc
    M.map (flipAtom m ∘ flipAtom m) = M.map id :=
      Multiset.map_congr rfl (fun x hx => flip_atom_twice m x (hM x hx))
    _ = M := Multiset.map_id M

private theorem weight00_flip (m : ℕ) (x : Atom) (hx : index x ≤ m) :
    w00 m (flipAtom m x) = w11 x := by
  cases x <;> simp only [index, flipAtom, w00, w11] at * <;> omega

private theorem weight01_flip (m : ℕ) (x : Atom) (hx : index x ≤ m) :
    w01 (flipAtom m x) = w10 m x := by
  cases x <;> simp only [index, flipAtom, w01, w10] at * <;> omega

private theorem weight10_flip (m : ℕ) (x : Atom) (hx : index x ≤ m) :
    w10 m (flipAtom m x) = w01 x := by
  cases x <;> simp only [index, flipAtom, w01, w10] at * <;> omega

private theorem weight11_flip (m : ℕ) (x : Atom) (hx : index x ≤ m) :
    w11 (flipAtom m x) = w00 m x := by
  cases x <;> simp only [index, flipAtom, w00, w11] at * <;> omega

private theorem score_flip_of_eq (m : ℕ) (M : Monomial) (f g : Atom → ℕ)
    (h : ∀ x ∈ M, f (flipAtom m x) = g x) :
    score f (flipMonomial m M) = score g M := by
  unfold score flipMonomial
  rw [Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl h)

theorem grade_flip (m : ℕ) (M : Monomial) (hM : Allowed m M) :
    grade m (flipMonomial m M) = flipGrade (grade m M) := by
  have h00 := score_flip_of_eq m M (w00 m) w11
    (fun x hx => weight00_flip m x (hM x hx))
  have h01 := score_flip_of_eq m M w01 (w10 m)
    (fun x hx => weight01_flip m x (hM x hx))
  have h10 := score_flip_of_eq m M (w10 m) w01
    (fun x hx => weight10_flip m x (hM x hx))
  have h11 := score_flip_of_eq m M w11 (w00 m)
    (fun x hx => weight11_flip m x (hM x hx))
  simp only [grade, flipGrade, h00, h01, h10, h11]
  simp [flipMonomial]

theorem flip_small_step (m : ℕ) {X Y : Monomial} (h : SmallStep m X Y) :
    SmallStep m (flipMonomial m X) (flipMonomial m Y) := by
  rcases h with ⟨W, U, V, hX, hY, hAX, hAY, hUV, hsmall⟩
  have hU : Allowed m U := by
    intro x hx
    apply hAX x
    rw [hX]
    exact Multiset.mem_add.mpr (.inr hx)
  have hV : Allowed m V := by
    intro x hx
    apply hAY x
    rw [hY]
    exact Multiset.mem_add.mpr (.inr hx)
  refine ⟨flipMonomial m W, flipMonomial m U, flipMonomial m V,
    ?_, ?_, allowed_flip m X, allowed_flip m Y, ?_, ?_⟩
  · simp [flipMonomial, hX]
  · simp [flipMonomial, hY]
  · rw [grade_flip m U hU, grade_flip m V hV, hUV]
  · simpa [flipMonomial] using hsmall

theorem flip_small_chain (m : ℕ) {X Y : Monomial} (h : SmallChain m X Y) :
    SmallChain m (flipMonomial m X) (flipMonomial m Y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (flip_small_step m hstep)

/-- Paper Theorem 4(a): every obstruction has a second one by state interchange. -/
theorem no_flipped_small_chain (m q i j : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hij : i + j + 1 = q) :
    ¬SmallChain m (flipMonomial m (rightMonomial m q))
      (flipMonomial m (leftMonomial m i j)) := by
  intro h
  have hh := flip_small_chain m h
  have hr := (right_in_fiber m q hqm).1
  have hl := (left_in_fiber m q i j hqm hij).1
  rw [flip_twice m _ hr, flip_twice m _ hl] at hh
  exact no_small_chain m q i j hq1 hqm hij hh

@[simp] theorem flip_grade_twice (g : Grade) : flipGrade (flipGrade g) = g := rfl

private theorem flip_grade_injective : Function.Injective flipGrade := by
  intro g h he
  simpa using congrArg flipGrade he

/-- Paper Theorem 4(b): the construction gives exactly 2m distinct multidegrees. -/
theorem obstruction_grades_card (m : ℕ) : (obstructionGrades m).card = 2 * m := by
  have hf : Function.Injective (fun r : ℕ => target m (r + 1)) := by
    intro r s h
    have hh := target_injective m h
    omega
  have hg : Function.Injective (fun r : ℕ => flipGrade (target m (r + 1))) :=
    flip_grade_injective.comp hf
  have hd : Disjoint ((Finset.range m).image (fun r => target m (r + 1)))
      ((Finset.range m).image (fun r => flipGrade (target m (r + 1)))) := by
    apply Finset.disjoint_left.mpr
    intro g hx hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hy
    have hrm : r + 1 ≤ m := by
      have hlt := Finset.mem_range.mp hr
      omega
    exact target_ne_flipped m (q + 1) (r + 1) hrm he.symm
  rw [obstructionGrades, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hg]
  simp [two_mul]

end BroomToric
