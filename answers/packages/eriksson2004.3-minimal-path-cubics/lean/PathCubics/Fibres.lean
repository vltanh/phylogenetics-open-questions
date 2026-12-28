import PathCubics.Pairs

namespace PathCubics

@[simp] theorem weight_single (L : ℕ) (i : Fin L) (a : ℕ) :
    weight L (Finsupp.single i a) = a * i.val := by
  classical
  simp [weight, Finsupp.single_apply]

/-- A degree-two monomial is an unordered pair, with repetitions allowed. -/
theorem degree_two_pair {L : ℕ} (u : Fin L →₀ ℕ) (hu : u.degree = 2) :
    ∃ i j : Fin L, i ≤ j ∧ u = Finsupp.single i 1 + Finsupp.single j 1 := by
  classical
  have hc : u.toMultiset.card = 2 := by
    rw [Finsupp.card_toMultiset]
    exact hu
  obtain ⟨i,j,hij⟩ := Multiset.card_eq_two.mp hc
  have he : u = Finsupp.single i 1 + Finsupp.single j 1 := by
    ext k
    have h := congrArg (Multiset.count k) hij
    simpa [Multiset.count_cons, Multiset.count_singleton, Finsupp.single_apply, eq_comm, add_comm] using h.symm
  by_cases h : i ≤ j
  · exact ⟨i,j,h,he⟩
  · exact ⟨j,i,le_of_not_ge h, by simpa [add_comm] using he⟩

/-- Sorting removes all ambiguity, including repeated entries. -/
theorem sorted_pair_unique {L : ℕ} (i j k l : Fin L) (hij : i ≤ j) (hkl : k ≤ l)
    (h : Finsupp.single i (1 : ℕ) + Finsupp.single j 1 =
      Finsupp.single k 1 + Finsupp.single l 1) : i = k ∧ j = l := by
  classical
  have hi : i = k ∨ i = l := by
    by_contra hnot
    push_neg at hnot
    have hv := congrArg (fun u : Fin L →₀ ℕ => u i) h
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hv
    split_ifs at hv <;> omega
  rcases hi with hik | hil
  · subst k
    have hjl : j = l := Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0)
      (add_left_cancel h)
    exact ⟨rfl,hjl⟩
  · subst l
    have hjk : j = k := Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0)
      (add_left_cancel (by simpa only [add_comm (Finsupp.single k 1) (Finsupp.single i 1)] using h))
    have hik : i = k := le_antisymm (hjk ▸ hij) hkl
    exact ⟨hik, hjk.trans hik.symm⟩

@[simp] theorem left_in_fibre {L s : ℕ} (p : Pair L s) : InFibre L s (leftMono p) := by
  have hp := p.2.2
  simp [InFibre, monoDegree, zeroLoops, leftMono, map_add, hp]

@[simp] theorem right_in_fibre {L s : ℕ} (p : Pair L (L+s)) : InFibre L s (rightMono p) := by
  have hp := p.2.2
  simp [InFibre, monoDegree, zeroLoops, rightMono, map_add, hp]

/-- Complete normalization of every monomial in a cubic no-reverse-transition
fibre. The splitting is derived from its transition counts, not stipulated. -/
theorem fibre_normal_form {L s : ℕ} (u : Mono L) (hu : InFibre L s u) :
    (∃ p : Pair L s, u = leftMono p) ∨
    (∃ p : Pair L (L+s), u = rightMono p) := by
  obtain ⟨hd,ht,hz⟩ := hu
  obtain ⟨i,j,hij,hsteps⟩ := degree_two_pair u.steps ht
  have hw : weight L u.steps = i.val + j.val := by rw [hsteps, map_add, weight_single, weight_single, one_mul, one_mul]
  have hc : u.flat0 + u.flat1 = 1 := by
    unfold monoDegree at hd
    omega
  rcases (show (u.flat0 = 1 ∧ u.flat1 = 0) ∨
      (u.flat0 = 0 ∧ u.flat1 = 1) by omega) with h | h
  · have hs : i.val + j.val = s := by
      unfold zeroLoops at hz
      rw [h.1,hw] at hz
      omega
    left
    refine ⟨⟨(i,j),hij,hs⟩,?_⟩
    exact Prod.ext h.1 (Prod.ext h.2 hsteps)
  · have hs : i.val + j.val = L+s := by
      unfold zeroLoops at hz
      rw [h.1,hw] at hz
      omega
    right
    refine ⟨⟨(i,j),hij,hs⟩,?_⟩
    exact Prod.ext h.1 (Prod.ext h.2 hsteps)

theorem asMono_injective {L s : ℕ} : Function.Injective (@asMono L s) := by
  intro u v h
  cases u with
  | inl p =>
    cases v with
    | inl q =>
      have hh := congrArg Mono.steps h
      have hp := sorted_pair_unique p.1.1 p.1.2 q.1.1 q.1.2 p.2.1 q.2.1 hh
      congr 1
      apply Subtype.ext
      exact Prod.ext hp.1 hp.2
    | inr q =>
      have := congrArg Mono.flat0 h
      simp [asMono,leftMono,rightMono] at this
  | inr p =>
    cases v with
    | inl q =>
      have := congrArg Mono.flat0 h
      simp [asMono,leftMono,rightMono] at this
    | inr q =>
      have hh := congrArg Mono.steps h
      have hp := sorted_pair_unique p.1.1 p.1.2 q.1.1 q.1.2 p.2.1 q.2.1 hh
      congr 1
      apply Subtype.ext
      exact Prod.ext hp.1 hp.2

noncomputable def fibreEquiv (L s : ℕ) : Vertex L s ≃ {u : Mono L // InFibre L s u} :=
  Equiv.ofBijective (fun v => ⟨asMono v, by cases v <;> simp [asMono]⟩) <| by
    constructor
    · intro u v h
      exact asMono_injective (congrArg Subtype.val h)
    · intro u
      rcases fibre_normal_form u.1 u.2 with ⟨p,hp⟩ | ⟨p,hp⟩
      · exact ⟨.inl p, Subtype.ext hp.symm⟩
      · exact ⟨.inr p, Subtype.ext hp.symm⟩

theorem step_positive_iff {L : ℕ} (i j k : Fin L) :
    0 < (Finsupp.single i 1 + Finsupp.single j 1 : Fin L →₀ ℕ) k ↔ k = i ∨ k = j := by
  classical
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp [Finsupp.single_apply,hi,hj,eq_comm]

/-- Every quadratic edge stays on one flat-state side, and each side is a clique. -/
theorem quadraticStep_iff {L s : ℕ} (u v : Vertex L s) :
    QuadraticStep u v ↔ side u = side v := by
  cases u with
  | inl p =>
    cases v with
    | inl q => simp [QuadraticStep,SharesVariable,asMono,leftMono,side]
    | inr q =>
      simp only [QuadraticStep, SharesVariable, asMono, leftMono, rightMono, side,
        Mono.flat0, Mono.flat1, Mono.steps]
      constructor
      · rintro (h | h | ⟨i,hi,hj⟩)
        · omega
        · omega
        · rw [step_positive_iff] at hi hj
          have hp := low_entries_le p
          have hq := high_entries_gt q
          rcases hi with hi | hi <;> rcases hj with hj | hj <;>
            have hv := congrArg Fin.val (hi.symm.trans hj) <;> omega
      · simp
  | inr p =>
    cases v with
    | inr q => simp [QuadraticStep,SharesVariable,asMono,rightMono,side]
    | inl q =>
      simp only [QuadraticStep, SharesVariable, asMono, leftMono, rightMono, side,
        Mono.flat0, Mono.flat1, Mono.steps]
      constructor
      · rintro (h | h | ⟨i,hi,hj⟩)
        · omega
        · omega
        · rw [step_positive_iff] at hi hj
          have hp := high_entries_gt p
          have hq := low_entries_le q
          rcases hi with hi | hi <;> rcases hj with hj | hj <;>
            have hv := congrArg Fin.val (hi.symm.trans hj) <;> omega
      · simp

theorem quadraticConnected_iff {L s : ℕ} (u v : Vertex L s) :
    QuadraticConnected u v ↔ side u = side v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail h hstep ih => exact ih.trans ((quadraticStep_iff _ _).mp hstep)
  · intro h
    exact Relation.ReflTransGen.single ((quadraticStep_iff u v).mpr h)

/-- Neither a single quadratic move nor any chain of them can change the
constant word. This remains true when a component contains many monomials. -/
theorem no_quadratic_crossing {L s : ℕ} (p : Pair L s) (q : Pair L (L+s)) :
    ¬ QuadraticConnected (.inl p) (.inr q) := by
  simp [quadraticConnected_iff, side]

end PathCubics
