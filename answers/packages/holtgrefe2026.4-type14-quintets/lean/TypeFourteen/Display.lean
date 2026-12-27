module

public import TypeFourteen.Masks
public import TypeFourteen.Main

@[expose] public noncomputable section
namespace TypeFourteenProof
open TypeFourteen

lemma switch_trichotomy (s : Switch) :
    s = allLeft ∨ s = allRight ∨ mixed s := by
  unfold mixed
  exact (show ∀ s : Switch, s = allLeft ∨ s = allRight ∨
    ((∃ i, s i = true) ∧ ∃ j, s j = false) by decide +kernel) s

lemma flip_mass (p : Inheritance) (s : Switch) :
    switchMass p (flipped s) = switchMass (complement p) s := by
  refine Finset.prod_congr rfl fun i _ => ?_
  cases h : s i <;> simp [flipped, h, complement]

lemma atom (code : Switch → Finset ℕ) (h : Function.Injective code)
    (p : Inheritance) (s : Switch) :
    law code p (code s) = switchMass p s := by
  simp [law, h.eq_iff]

lemma absent (code : Switch → Finset ℕ) (p : Inheritance)
    (t : Finset ℕ) (h : ∀ s, code s ≠ t) : law code p t = 0 := by
  simp [law, h]

lemma left_atom (p : Inheritance) : switchMass p allLeft = leftMass p := by
  simp [switchMass, allLeft, leftMass]

lemma right_atom (p : Inheritance) : switchMass p allRight = rightMass p := by
  simp [switchMass, allRight, rightMass]

lemma five_left : five true allLeft = five false allLeft := by decide +kernel

lemma five_right : five true allRight = five false allRight := by decide +kernel

lemma rev_atom (p : Inheritance) (s : Switch) (h : mixed s) :
    law (five true) p (five false s) = switchMass (complement p) s := by
  rw [← five_mixed s h, atom _ (five_injective _), flip_mass]

lemma five_converse_support (s : Switch) : ∃ t, five false t = five true s := by
  rcases switch_trichotomy s with rfl|rfl|hm
  · exact ⟨_,five_left.symm⟩
  · exact ⟨_,five_right.symm⟩
  · refine ⟨flipped s, ?_⟩
    have h : mixed (flipped s) := by
      obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hm
      exact ⟨⟨j,by simp [flipped,hj]⟩,⟨i,by simp [flipped,hi]⟩⟩
    have hf : flipped (flipped s) = s := by funext i; simp [flipped]
    rw [← five_mixed _ h, hf]

/-- Theorem 1. Equality of the laws on unrooted split sets. -/
theorem five_laws (p q : Inheritance) (hp : positive p) (hq : positive q) :
    law (five false) p = law (five true) q ↔
      q = complement p ∧ leftMass p = rightMass p := by
  rw [← quintet_reversal_balance p q hp hq]
  constructor
  · intro e
    refine ⟨?_,?_,?_⟩
    · intro s hs
      rw [← atom _ (five_injective false), e, rev_atom q s hs]
    · rw [← left_atom p, ← left_atom q, ← atom _ (five_injective false) p, e,
        ← five_left, atom _ (five_injective true)]
    · rw [← right_atom p, ← right_atom q, ← atom _ (five_injective false) p, e,
        ← five_right, atom _ (five_injective true)]
  · rintro ⟨hm,hl,hr⟩
    funext t
    by_cases h : ∃ s, five false s = t
    · obtain ⟨s,rfl⟩ := h
      rw [atom _ (five_injective _)]
      rcases switch_trichotomy s with rfl|rfl|hs
      · rw [← five_left, atom _ (five_injective true), left_atom, left_atom, hl]
      · rw [← five_right, atom _ (five_injective true), right_atom, right_atom, hr]
      · rw [rev_atom q s hs, hm s hs]
    · push Not at h
      rw [absent _ _ _ h, absent]
      intro s
      obtain ⟨r,hr'⟩ := five_converse_support s
      rw [← hr']
      exact h r

/-- Theorem 1. The total variation gap at complementary inheritance. -/
theorem five_variation (p : Inheritance) :
    fiveTV p (complement p) = |leftMass p - rightMass p| := by
  let d := |leftMass p - rightMass p|
  have h (s : Switch) :
      |law (five false) p (five false s) - law (five true) (complement p) (five false s)| =
        (if s = allLeft then d else 0) + (if s = allRight then d else 0) := by
    rw [atom _ (five_injective false)]
    have hne : allLeft ≠ allRight := by decide +kernel
    rcases switch_trichotomy s with rfl|rfl|hs
    · rw [← five_left, atom _ (five_injective true), left_atom, left_atom,
        ite_eq_left rfl, ite_eq_right hne, add_zero]
      rfl
    · rw [← five_right, atom _ (five_injective true), right_atom, right_atom,
        ite_eq_left rfl, ite_eq_right (Ne.symm hne), zero_add, abs_sub_comm]
      change |leftMass (complement (complement p)) - rightMass p| = d
      rw [complement_twice]
    · have hl : s ≠ allLeft := by rintro rfl; simp [mixed,allLeft] at hs
      have hr : s ≠ allRight := by rintro rfl; simp [mixed,allRight] at hs
      rw [rev_atom _ _ hs, complement_twice, ite_eq_right hl, ite_eq_right hr]
      simp
  unfold fiveTV
  simp_rw [h]
  simp [Finset.sum_add_distrib, d]

/-- Theorem 3. Exact probabilities of each orientation's two extreme splits. -/
theorem sextet_laws (p : Inheritance) (rev : Bool) :
    witnessMass rev (law (six rev) p) = leftMass p + rightMass p ∧
    witnessMass rev (law (six (!rev)) p) = 0 := by
  unfold witnessMass
  rw [atom _ (six_injective _), atom _ (six_injective _), left_atom, right_atom,
    absent _ _ _ (fun s => (six_extreme rev s).1),
    absent _ _ _ (fun s => (six_extreme rev s).2), add_zero]
  exact ⟨rfl,rfl⟩

lemma bottom_balance (p : Inheritance) :
    oneTop p = oneTop (complement p) ↔ leftMass p = rightMass p := by
  have hl : leftMass (complement p) = rightMass p := rfl
  have hr : rightMass (complement p) = leftMass p :=
    congrArg leftMass (complement_twice p)
  have he (i : Fin 3) :
      switchMass p (isolated i) + switchMass p (flipped (isolated i)) =
        switchMass (complement p) (isolated i) +
        switchMass (complement p) (flipped (isolated i)) := by
    rw [flip_mass, flip_mass, complement_twice, add_comm]
  constructor
  · intro h
    have h0 := congrFun h 0
    unfold oneTop at h0
    rw [he, hl, hr] at h0
    simpa using h0
  · intro h
    funext i
    unfold oneTop
    rw [he, hl, hr, h]

/-- Theorem 2. Classification for two top leaves or at least three. -/
theorem quartet_classification (p q : Inheritance) (hp : positive p) (hq : positive q)
    (large : Bool) :
    quartetAcross large p q ↔ (q = complement p ∧ leftMass p = rightMass p) ∨
      (large = false ∧ (∀ i j, p i = p j) ∧ q = p) := by
  constructor
  · rintro ⟨hm,h1,h3⟩
    have base (h : complement q = p) :
        q = complement p ∧ leftMass p = rightMass p := by
      have h' : q = complement p := by rw [← h, complement_twice]
      rw [h'] at h1
      exact ⟨h',(bottom_balance _).mp h1⟩
    cases large
    · rcases quartet_mixed_identification p _ hp (positive_complement _ hq) hm with h|⟨e,h⟩
      · exact Or.inl (base h)
      · right
        refine ⟨rfl,e,?_⟩
        simpa only [complement_twice] using congrArg complement h
    · exact Or.inl (base (h3 rfl).symm)
  · rintro (⟨rfl,h⟩|⟨rfl,e,rfl⟩)
    · refine ⟨?_,(bottom_balance _).mpr h,fun _ => (complement_twice _).symm⟩
      rw [complement_twice]
      exact fun _ _ _ => rfl
    · refine ⟨?_,rfl,by simp⟩
      intro i j _
      simp [complement, e i j, mul_comm]

end TypeFourteenProof
