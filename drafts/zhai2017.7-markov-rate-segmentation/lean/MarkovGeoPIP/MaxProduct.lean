import MarkovGeoPIP.Moments

namespace MarkovGeoPIP

open scoped BigOperators

theorem listValue_nonneg {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hv : ∀ i, 0 ≤ v i) (i : ι) (xs : List ι) :
    0 ≤ listValue K v i xs := by
  induction xs generalizing i with
  | nil => exact hv i
  | cons j xs ih => exact mul_nonneg (hK i j) (ih j)

theorem listValue_le_one {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1) (i : ι) (xs : List ι) :
    listValue K v i xs ≤ 1 := by
  induction xs generalizing i with
  | nil => exact hv1 i
  | cons j xs ih =>
      exact (mul_le_mul (hK1 i j) (ih j) (listValue_nonneg K v hK0 hv0 j xs)
        (by norm_num)).trans_eq (by norm_num)

theorem listValue_prefix_factor {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (i j : ι) (pre post : List ι) :
    listValue K v i (pre ++ j :: post) =
      listValue K (fun a => K a j) i pre * listValue K v j post := by
  induction pre generalizing i with
  | nil => rfl
  | cons a pre ih => simp [listValue, ih, mul_assoc]

theorem listValue_end {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (i : ι) (xs : List ι) :
    listValue K v i xs = listValue K (fun _ => 1) i xs * v (endState i xs) := by
  induction xs generalizing i with
  | nil => simp [listValue, endState]
  | cons j xs ih => simp [listValue, endState, ih, mul_assoc]

theorem remove_initial_cycle {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) (pre post : List ι) :
    listValue K v i (pre ++ i :: post) ≤ listValue K v i post := by
  rw [listValue_prefix_factor]
  have hc := listValue_le_one K (fun a => K a i) hK0 hK1
    (fun a => hK0 a i) (fun a => hK1 a i) i pre
  simpa using mul_le_mul_of_nonneg_right hc (listValue_nonneg K v hK0 hv i post)

theorem member_split {ι : Type*} (a : ι) (xs : List ι) (ha : a ∈ xs) :
    ∃ pre post : List ι, xs = pre ++ a :: post := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
      rcases List.mem_cons.mp ha with h | h
      · subst b
        exact ⟨[], xs, rfl⟩
      · obtain ⟨pre, post, hp⟩ := ih h
        exact ⟨b :: pre, post, by simp [hp]⟩

/-- Every finite path has a no-worse simple representative with the same start.
Terminal values are nonnegative; edge weights lie in [0,1]. -/
theorem simple_path_dominates {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) (xs : List ι) :
    ∃ ys : List ι, (i :: ys).Nodup ∧ ys.length ≤ xs.length ∧
      (∀ a ∈ ys, a ∈ xs) ∧ listValue K v i xs ≤ listValue K v i ys := by
  classical
  suffices h : ∀ r : ℕ, ∀ (i : ι) (xs : List ι), xs.length = r →
      ∃ ys : List ι, (i :: ys).Nodup ∧ ys.length ≤ xs.length ∧
        (∀ a ∈ ys, a ∈ xs) ∧ listValue K v i xs ≤ listValue K v i ys by
    exact h xs.length i xs rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
      intro i xs hr
      by_cases hi : i ∈ xs
      · obtain ⟨pre, post, hp⟩ := member_split i xs hi
        have hlen : post.length < r := by simp [hp] at hr; omega
        obtain ⟨ys, hn, hl, hm, hw⟩ := ih post.length hlen i post rfl
        refine ⟨ys, hn, ?_, ?_, ?_⟩
        · simp [hp]; omega
        · intro a ha
          rw [hp]
          exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem i (hm a ha)))
        · rw [hp]
          exact (remove_initial_cycle K v hK0 hK1 hv i pre post).trans hw
      · cases xs with
        | nil => exact ⟨[], by simp, le_rfl, by simp, le_rfl⟩
        | cons j tail =>
            have hlen : tail.length < r := by simp at hr; omega
            obtain ⟨ys, hn, hl, hm, hw⟩ := ih tail.length hlen j tail rfl
            have hin : i ∉ j :: ys := by
              intro hmem
              rcases List.mem_cons.mp hmem with h | h
              · exact hi (List.mem_cons.mpr (Or.inl h))
              · exact hi (List.mem_cons_of_mem j (hm i h))
            refine ⟨j :: ys, List.nodup_cons.mpr ⟨hin, hn⟩, ?_, ?_, ?_⟩
            · simpa using Nat.add_le_add_right hl 1
            · intro a ha
              rcases List.mem_cons.mp ha with h | h
              · exact List.mem_cons.mpr (Or.inl h)
              · exact List.mem_cons_of_mem j (hm a h)
            · exact mul_le_mul_of_nonneg_left hw (hK0 i j)

theorem bounded_word_le_maximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (v : ι → ℝ) (i : ι) (w : BoundedWord ι) :
    wordValue K v w.1.val i w.2 ≤ pathMaximum K v i := by
  classical
  let weights (w : BoundedWord ι) := wordValue K v w.1.val i w.2
  exact Finset.le_max' (Finset.univ.image weights) _
    (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)

theorem pathMaximum_attained {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (v : ι → ℝ) (i : ι) :
    ∃ xs : List ι, xs.length < Fintype.card ι ∧ listValue K v i xs = pathMaximum K v i := by
  classical
  let weights (w : BoundedWord ι) := wordValue K v w.1.val i w.2
  have hm := Finset.max'_mem (Finset.univ.image weights)
    (Finset.univ_nonempty.image weights)
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm
  refine ⟨wordList w.1.val w.2, ?_, ?_⟩
  · rw [wordList_length]
    exact w.1.isLt
  · rw [← word_list_value]
    exact hw

theorem all_paths_le_maximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) (xs : List ι) :
    listValue K v i xs ≤ pathMaximum K v i := by
  obtain ⟨ys, hn, _, _, hw⟩ := simple_path_dominates K v hK0 hK1 hv i xs
  have hlen : ys.length < Fintype.card ι := by
    have h := hn.length_le_card
    exact Nat.lt_iff_add_one_le.mpr (by simpa only [List.length_cons] using h)
  obtain ⟨w, hword⟩ := wordList_surjective ys
  let bw : BoundedWord ι := ⟨⟨ys.length, hlen⟩, w⟩
  calc
    listValue K v i xs ≤ listValue K v i ys := hw
    _ = wordValue K v ys.length i w := by rw [word_list_value, hword]
    _ ≤ pathMaximum K v i := bounded_word_le_maximum K v i bw

theorem max_closure_exact {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) :
    IsGreatest {z : ℝ | ∃ xs : List ι, z = listValue K v i xs} (pathMaximum K v i) := by
  constructor
  · obtain ⟨xs, _, hx⟩ := pathMaximum_attained K v i
    exact ⟨xs, hx.symm⟩
  · intro z hz
    obtain ⟨xs, rfl⟩ := hz
    exact all_paths_le_maximum K v hK0 hK1 hv i xs

theorem finiteMaximum_le_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (b : ℝ) : finiteMaximum v ≤ b ↔ ∀ i, v i ≤ b := by
  classical
  constructor
  · intro h i
    exact (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).trans h
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
      (Finset.max'_mem (Finset.univ.image v) (Finset.univ_nonempty.image _))
    change (Finset.univ.image v).max' (Finset.univ_nonempty.image v) ≤ b
    rw [← hi]
    exact h i

theorem le_finiteMaximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (i : ι) : v i ≤ finiteMaximum v :=
  (finiteMaximum_le_iff v (finiteMaximum v)).mp le_rfl i

theorem finiteMaximum_attained {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) : ∃ i, finiteMaximum v = v i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
    (Finset.max'_mem (Finset.univ.image v) (Finset.univ_nonempty.image _))
  exact ⟨i, hi.symm⟩

theorem finiteMaximum_mul_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    finiteMaximum (fun i => c * v i) = c * finiteMaximum v := by
  apply le_antisymm
  · apply (finiteMaximum_le_iff _ _).mpr
    intro i
    exact mul_le_mul_of_nonneg_left (le_finiteMaximum v i) hc
  · obtain ⟨i, hi⟩ := finiteMaximum_attained v
    rw [hi]
    exact le_finiteMaximum _ i

theorem max_closure_matrix_apply {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) :
    pathMaximum K v i = finiteMaximum (fun b =>
      pathMaximum K (fun a => if a = b then 1 else 0) i * v b) := by
  classical
  have hdelta : ∀ b a : ι, 0 ≤ (if a = b then (1 : ℝ) else 0) := by
    intro b a
    split_ifs <;> norm_num
  apply le_antisymm
  · obtain ⟨xs, _, hw⟩ := pathMaximum_attained K v i
    let b := endState i xs
    have hb := all_paths_le_maximum K (fun a => if a = b then 1 else 0)
      hK0 hK1 (hdelta b) i xs
    rw [listValue_end] at hb
    simp only [b, if_true, mul_one] at hb
    rw [← hw, listValue_end]
    exact (mul_le_mul_of_nonneg_right hb (hv b)).trans (le_finiteMaximum _ b)
  · obtain ⟨b, hb⟩ := finiteMaximum_attained (fun b =>
      pathMaximum K (fun a => if a = b then 1 else 0) i * v b)
    rw [hb]
    obtain ⟨xs, _, hw⟩ := pathMaximum_attained K (fun a => if a = b then 1 else 0) i
    by_cases hend : endState i xs = b
    · have hprod : listValue K (fun _ => 1) i xs =
          pathMaximum K (fun a => if a = b then 1 else 0) i := by
        rw [listValue_end K (fun a => if a = b then 1 else 0) i xs] at hw
        simpa only [hend, ite_true, mul_one] using hw
      have h := all_paths_le_maximum K v hK0 hK1 hv i xs
      rw [listValue_end K v i xs, hend, hprod] at h
      exact h
    · have hz : pathMaximum K (fun a => if a = b then 1 else 0) i = 0 := by
        rw [listValue_end K (fun a => if a = b then 1 else 0) i xs] at hw
        simpa only [if_neg hend, mul_zero] using hw.symm
      rw [hz, zero_mul]
      exact (hv i).trans (all_paths_le_maximum K v hK0 hK1 hv i [])

theorem pathMaximum_equation {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) : MaxEquation K v (pathMaximum K v) := by
  intro i
  have hsource : v i ≤ pathMaximum K v i :=
    all_paths_le_maximum K v hK0 hK1 hv i []
  have hedge : ∀ j, K i j * pathMaximum K v j ≤ pathMaximum K v i := by
    intro j
    obtain ⟨xs, _, hw⟩ := pathMaximum_attained K v j
    simpa only [listValue, hw] using all_paths_le_maximum K v hK0 hK1 hv i (j :: xs)
  refine ⟨hsource, hedge, ?_⟩
  obtain ⟨xs, _, hw⟩ := pathMaximum_attained K v i
  cases xs with
  | nil => exact Or.inl hw.symm
  | cons j tail =>
      apply Or.inr
      refine ⟨j, le_antisymm ?_ (hedge j)⟩
      rw [← hw]
      exact mul_le_mul_of_nonneg_left
        (all_paths_le_maximum K v hK0 hK1 hv j tail) (hK0 i j)

theorem max_solution_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (q : ℝ) (v f g : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hKq : ∀ i j, K i j ≤ q) (hq : q < 1)
    (hf : MaxEquation K v f) (hg0 : ∀ i, v i ≤ g i)
    (hgstep : ∀ i j, K i j * g j ≤ g i) : ∀ i, f i ≤ g i := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => f i - g i) Finset.univ_nonempty
  have hd : f j - g j ≤ 0 := by
    by_contra h
    have hpos : 0 < f j - g j := lt_of_not_ge h
    rcases (hf j).2.2 with hs | ⟨k, hk⟩
    · linarith [hg0 j]
    · have hdiff : f j - g j ≤ K j k * (f k - g k) := by
        have hlow := hgstep j k
        nlinarith
      have hb := mul_le_mul_of_nonneg_left (hj k (Finset.mem_univ k)) (hK0 j k)
      have hc := mul_le_mul_of_nonneg_right (hKq j k) hpos.le
      have hcontract := mul_lt_mul_of_pos_right hq hpos
      nlinarith [hcontract]
  intro i
  have h := hj i (Finset.mem_univ i)
  linarith

theorem max_equation_unique {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (q : ℝ) (v f g : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hKq : ∀ i j, K i j ≤ q) (hq : q < 1)
    (hf : MaxEquation K v f) (hg : MaxEquation K v g) : f = g := by
  funext i
  exact le_antisymm
    (max_solution_le K q v f g hK0 hKq hq hf (fun a => (hg a).1)
      (fun a b => (hg a).2.1 b) i)
    (max_solution_le K q v g f hK0 hKq hq hg (fun a => (hf a).1)
      (fun a b => (hf a).2.1 b) i)

theorem substochastic_entry_le_one {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq : q ≤ 1) (i j : ι) : K i j ≤ 1 := by
  exact (Finset.single_le_sum (fun a _ => hK.1 i a) (Finset.mem_univ j)).trans
    ((hK.2 i).trans hq)

theorem Model.visibleBest_nonneg {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ) (i : Position n) (a : C) :
    0 ≤ M.visibleBest f i a := by
  have h := le_finiteMaximum
    (fun option : Option (State C n) => match option with
      | none => M.terminal (i, a)
      | some y => if i < y.1 then M.kernel (i, a) y * f y else 0) none
  exact (mul_nonneg M.rho_pos.le (M.block_nonneg a i (Fin.last n))).trans h

theorem Model.max_local_equation {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ)
    (hf : MaxEquation M.kernel M.terminal f) (i : Position n) :
    MaxEquation M.emptyKernel (M.visibleBest f i) (fun a => f (i, a)) := by
  intro a
  have hnonneg : 0 ≤ f (i, a) :=
    (mul_nonneg M.rho_pos.le (M.block_nonneg a i (Fin.last n))).trans (hf (i, a)).1
  have hbest : M.visibleBest f i a ≤ f (i, a) := by
    apply (finiteMaximum_le_iff _ _).mpr
    intro option
    cases option with
    | none => exact (hf (i, a)).1
    | some y =>
        by_cases h : i < y.1
        · simpa [h] using (hf (i, a)).2.1 y
        · simpa [h] using hnonneg
  have hempty : ∀ b, M.emptyKernel a b * f (i, b) ≤ f (i, a) := by
    intro b
    simpa [Model.kernel, Model.emptyKernel, M.block_diag] using (hf (i, a)).2.1 (i, b)
  refine ⟨hbest, hempty, ?_⟩
  change f (i, a) = M.visibleBest f i a ∨
    ∃ b, f (i, a) = M.emptyKernel a b * f (i, b)
  rcases (hf (i, a)).2.2 with hs | ⟨⟨j, b⟩, hj⟩
  · apply Or.inl
    apply le_antisymm _ hbest
    rw [hs]
    exact le_finiteMaximum _ none
  · rcases lt_trichotomy j i with hji | rfl | hij
    · have hz : f (i, a) = 0 := by simpa [Model.kernel, M.block_lower a i j hji] using hj
      exact Or.inl (le_antisymm (by rw [hz]; exact M.visibleBest_nonneg f i a) hbest)
    · exact Or.inr ⟨b, by simpa [Model.kernel, Model.emptyKernel, M.block_diag] using hj⟩
    · apply Or.inl
      apply le_antisymm _ hbest
      rw [hj]
      have h := le_finiteMaximum
        (fun option : Option (State C n) => match option with
          | none => M.terminal (i, a)
          | some y => if i < y.1 then M.kernel (i, a) y * f y else 0) (some (j, b))
      change (if i < j then M.kernel (i, a) (j, b) * f (j, b) else 0) ≤
        M.visibleBest f i a at h
      rw [if_pos hij] at h
      exact h

theorem Model.map_recurrence {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    (M : Model C n) (i : Position n) :
    (fun a => pathMaximum M.kernel M.terminal (i, a)) =
      pathMaximum M.emptyKernel (M.visibleBest (pathMaximum M.kernel M.terminal) i) := by
  let f := pathMaximum M.kernel M.terminal
  have hfull : MaxEquation M.kernel M.terminal f :=
    pathMaximum_equation M.kernel M.terminal M.kernel_contracts.1
      (substochastic_entry_le_one M.kernel M.q M.kernel_contracts M.q_lt_one.le)
      (fun x => mul_nonneg M.rho_pos.le (M.block_nonneg _ _ _))
  have hlocal := M.max_local_equation f hfull i
  have hclosed := pathMaximum_equation M.emptyKernel (M.visibleBest f i)
    M.emptyKernel_contracts.1
    (substochastic_entry_le_one M.emptyKernel M.q M.emptyKernel_contracts M.q_lt_one.le)
    (M.visibleBest_nonneg f i)
  apply max_equation_unique M.emptyKernel M.q (M.visibleBest f i) _ _
    M.emptyKernel_contracts.1 _ M.q_lt_one hlocal hclosed
  intro a b
  exact (Finset.single_le_sum (fun c _ => M.emptyKernel_contracts.1 a c)
    (Finset.mem_univ b)).trans (M.emptyKernel_contracts.2 a)

theorem Model.map_recurrence_unique {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ)
    (hf : ∀ i : Position n, (fun a => f (i, a)) =
      pathMaximum M.emptyKernel (M.visibleBest f i)) :
    f = pathMaximum M.kernel M.terminal := by
  have h : ∀ r : ℕ, ∀ i : Position n, n - i.val = r →
      ∀ a, f (i, a) = pathMaximum M.kernel M.terminal (i, a) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
        intro i hi a
        have hrhs : M.visibleBest f i =
            M.visibleBest (pathMaximum M.kernel M.terminal) i := by
          funext b
          apply congrArg finiteMaximum
          funext option
          cases option with
          | none => rfl
          | some y =>
              by_cases hy : i < y.1
              · have hsmaller : n - y.1.val < r := by
                  have hyn : y.1.val ≤ n := by omega
                  have hiv : i.val < y.1.val := hy
                  omega
                simp only [if_pos hy]
                rw [ih (n - y.1.val) hsmaller y.1 rfl y.2]
              · simp only [if_neg hy]
        calc
          f (i, a) = pathMaximum M.emptyKernel (M.visibleBest f i) a := congrFun (hf i) a
          _ = pathMaximum M.emptyKernel
              (M.visibleBest (pathMaximum M.kernel M.terminal) i) a := by rw [hrhs]
          _ = pathMaximum M.kernel M.terminal (i, a) := (congrFun (M.map_recurrence i) a).symm
  funext x
  exact h (n - x.1.val) x.1 rfl x.2

theorem Model.map_history_attained {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    (M : Model C n) (x : State C n)
    (hpos : 0 < pathMaximum M.kernel M.terminal x) :
    ∃ blocks : List (C × ℕ),
      blocks.length ≤ (n + 1) * Fintype.card C ∧
      (blocks.map Prod.snd).sum = n - x.1.val ∧
      rawWeight M.rho M.transition (endpointBlock M) x.1.val blocks =
        pathMaximum M.kernel M.terminal x := by
  obtain ⟨xs, hlen, hw⟩ := pathMaximum_attained M.kernel M.terminal x
  have hv : validTrace x xs := by
    by_contra h
    have hz := invalid_trace_weight_zero M x xs h
    rw [hw] at hz
    linarith
  refine ⟨traceBlocks x xs, ?_, traceBlocks_sum x xs hv, ?_⟩
  · rw [traceBlocks_length]
    have hc : Fintype.card (State C n) = (n + 1) * Fintype.card C := by
      simp [State, Position, Fintype.card_prod]
    rw [hc] at hlen
    omega
  · rw [rawWeight_trace M x xs hv, hw]

theorem Model.raw_history_le_map {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    (M : Model C n) (x : State C n) (blocks : List (C × ℕ))
    (hne : blocks ≠ []) (hhead : (blocks.map Prod.fst).head? = some x.2)
    (hsum : (blocks.map Prod.snd).sum = n - x.1.val) :
    rawWeight M.rho M.transition (endpointBlock M) x.1.val blocks ≤
      pathMaximum M.kernel M.terminal x := by
  obtain ⟨xs, hv, hb⟩ := raw_history_has_trace x blocks hne hhead hsum
  rw [← hb, rawWeight_trace M x xs hv]
  exact all_paths_le_maximum M.kernel M.terminal M.kernel_contracts.1
    (substochastic_entry_le_one M.kernel M.q M.kernel_contracts M.q_lt_one.le)
    (fun y => mul_nonneg M.rho_pos.le (M.block_nonneg _ _ _)) x xs

end MarkovGeoPIP
