import BranchProfiles.Defs

namespace BranchProfiles

open scoped BigOperators
noncomputable section

theorem path_prefix_suffix_rejoin {I V : Type*} [Fintype I] [DecidableEq V]
    (paths : I → List V) (cut : I → ℕ) (i : I) :
    (prefixKey paths cut i).val ++ (suffixKey paths cut i).val = paths i := by
  exact List.take_append_drop (cut i) (paths i)

theorem empirical_row {I P S : Type*} [Fintype I] [Fintype S]
    [DecidableEq P] [DecidableEq S] (weight : I → ℚ) («prefix» : I → P) (suffix : I → S)
    (p : P) :
    rowMass (empiricalTable weight «prefix» suffix) p =
      ∑ i, if «prefix» i = p then weight i else 0 := by
  classical
  unfold rowMass empiricalTable
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : «prefix» i = p <;> simp [h]

theorem empirical_total {I P S : Type*} [Fintype I] [Fintype P] [Fintype S]
    [DecidableEq P] [DecidableEq S] (weight : I → ℚ) («prefix» : I → P) (suffix : I → S) :
    totalMass (empiricalTable weight «prefix» suffix) = ∑ i, weight i := by
  classical
  unfold totalMass
  simp_rw [empirical_row]
  rw [Finset.sum_comm]
  simp

theorem original_path_total {I V : Type*} [Fintype I] [DecidableEq V]
    (weight : I → ℚ) (paths : I → List V) (cut : I → ℕ) :
    totalMass (pathTable weight paths cut) = ∑ i, weight i := by
  exact empirical_total weight (prefixKey paths cut) (suffixKey paths cut)

theorem fusion_exact_iff_minors {P S : Type*} [Fintype P] [Fintype S]
    (w : P → S → ℚ) (hM : totalMass w ≠ 0) :
    (∀ p s, w p s = fusedTable w p s) ↔ MinorZero w := by
  constructor
  · intro h p q s t
    rw [h p s, h q t, h p t, h q s]
    unfold fusedTable
    ring
  · intro h p s
    apply (eq_div_iff hM).2
    change w p s * totalMass w = rowMass w p * colMass w s
    calc
      w p s * totalMass w = ∑ q, ∑ t, w p s * w q t := by
        simp [totalMass, rowMass, Finset.mul_sum]
      _ = ∑ q, ∑ t, w p t * w q s := by
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro t _
        exact h p q s t
      _ = rowMass w p * colMass w s := by
        simp [rowMass, colMass, Finset.mul_sum, Finset.sum_mul]

theorem score_separates_tables {P S : Type*} [Fintype P] [Fintype S]
    (w z : P → S → ℚ) :
    (∀ feature, score w feature = score z feature) ↔ w = z := by
  classical
  constructor
  · intro h
    funext p s
    have hp := h (fun q t => if q = p then (if t = s then 1 else 0) else 0)
    simpa [score, mul_ite] using hp
  · rintro rfl feature
    rfl

theorem normalized_row_sum {P S : Type*} [Fintype S] (w : P → S → ℚ)
    (p : P) (hp : rowMass w p ≠ 0) : ∑ s, rowLaw w p s = 1 := by
  unfold rowLaw
  rw [← Finset.sum_div]
  change rowMass w p / rowMass w p = 1
  exact div_self hp

theorem normalized_row_nonnegative {P S : Type*} [Fintype S] (w : P → S → ℚ)
    (hw : ∀ p s, 0 ≤ w p s) (p : P) (s : S) : 0 ≤ rowLaw w p s := by
  apply div_nonneg (hw p s)
  exact Finset.sum_nonneg (fun t _ => hw p t)

theorem exact_split_iff {P S C : Type*} [Fintype S] (w : P → S → ℚ)
    (hrow : ∀ p, rowMass w p ≠ 0) (state : P → C) :
    ExactSplit w state ↔ ∀ p q, state p = state q → rowLaw w p = rowLaw w q := by
  classical
  constructor
  · rintro ⟨future, hfuture⟩ p q hpq
    funext s
    simp only [rowLaw, hfuture, hpq]
    field_simp [hrow p, hrow q]
  · intro h
    let future : C → S → ℚ := fun c =>
      if hc : ∃ p, state p = c then rowLaw w (Classical.choose hc) else fun _ => 0
    refine ⟨future, ?_⟩
    intro p s
    have hp : ∃ q, state q = state p := ⟨p, rfl⟩
    have heq := h (Classical.choose hp) p (Classical.choose_spec hp)
    dsimp only [future]
    rw [dif_pos hp, heq]
    unfold rowLaw
    field_simp [hrow p]

theorem canonical_split_exact {P S : Type*} [Fintype S] (w : P → S → ℚ)
    (hrow : ∀ p, rowMass w p ≠ 0) : ExactSplit w (rowLaw w) := by
  exact (exact_split_iff w hrow (rowLaw w)).2 (fun _ _ h => h)

theorem minimum_deterministic_states {P S C : Type*} [Fintype P] [Fintype S] [DecidableEq C]
    (w : P → S → ℚ) (hrow : ∀ p, rowMass w p ≠ 0) (state : P → C)
    (hexact : ExactSplit w state) :
    (Finset.univ.image (rowLaw w)).card ≤ (Finset.univ.image state).card := by
  classical
  obtain ⟨future, hf⟩ := hexact
  have hnorm : rowLaw w = future ∘ state := by
    funext p s
    dsimp [Function.comp_def, rowLaw]
    rw [hf]
    field_simp [hrow p]
  rw [hnorm, ← Finset.image_image]
  exact Finset.card_image_le

theorem canonical_state_bound {P S : Type*} [Fintype P] [Fintype S]
    (w : P → S → ℚ) : (Finset.univ.image (rowLaw w)).card ≤ Fintype.card P := by
  classical
  simpa using (Finset.card_image_le (s := (Finset.univ : Finset P)) (f := rowLaw w))

theorem finite_factor_card {P C K : Type*} [Fintype P] [DecidableEq C] [DecidableEq K]
    (state : P → C) (key : P → K)
    (h : ∀ p q, state p = state q → key p = key q) :
    (Finset.univ.image key).card ≤ (Finset.univ.image state).card := by
  classical
  by_cases hP : Nonempty P
  · letI := hP
    let chooseKey : C → K := fun c =>
      if hc : ∃ p, state p = c then key (Classical.choose hc)
      else key (Classical.choice hP)
    have heq : key = chooseKey ∘ state := by
      funext p
      have hp : ∃ q, state q = state p := ⟨p, rfl⟩
      dsimp only [Function.comp_def, chooseKey]
      rw [dif_pos hp]
      exact (h (Classical.choose hp) p (Classical.choose_spec hp)).symm
    rw [heq, ← Finset.image_image]
    exact Finset.card_image_le
  · haveI : IsEmpty P := not_nonempty_iff.mp hP
    simp

theorem tagged_canonical_exact {P S V : Type*} [Fintype S]
    (w : P → S → ℚ) (hrow : ∀ p, rowMass w p ≠ 0) (vertex : P → V) :
    ExactSplit w (fun p => (vertex p, rowLaw w p)) := by
  apply (exact_split_iff w hrow _).2
  intro p q h
  exact congrArg Prod.snd h

theorem minimum_vertex_respecting_states {P S V C : Type*} [Fintype P] [Fintype S]
    [DecidableEq V] [DecidableEq C] (w : P → S → ℚ)
    (hrow : ∀ p, rowMass w p ≠ 0) (vertex : P → V) (state : P → C)
    (hexact : ExactSplit w state)
    (hvertex : ∀ p q, state p = state q → vertex p = vertex q) :
    (Finset.univ.image (fun p => (vertex p, rowLaw w p))).card ≤
      (Finset.univ.image state).card := by
  apply finite_factor_card state (fun p => (vertex p, rowLaw w p))
  intro p q h
  exact Prod.ext (hvertex p q h) ((exact_split_iff w hrow state).1 hexact p q h)

theorem mixture_nonnegative {P X : Type*} [Fintype P]
    (prior : P → ℚ) (kernel : P → X → ℚ)
    (hp : ∀ p, 0 ≤ prior p) (hk : ∀ p x, 0 ≤ kernel p x) (x : X) :
    0 ≤ mixture prior kernel x := by
  exact Finset.sum_nonneg (fun p _ => mul_nonneg (hp p) (hk p x))

theorem mixture_mass_bound {P X : Type*} [Fintype P] [Fintype X]
    (prior : P → ℚ) (kernel : P → X → ℚ)
    (hp : ∀ p, 0 ≤ prior p) (hpsum : ∑ p, prior p = 1)
    (hk : ∀ p, ∑ x, kernel p x ≤ 1) :
    ∑ x, mixture prior kernel x ≤ 1 := by
  unfold mixture
  rw [Finset.sum_comm]
  calc
    ∑ p, ∑ x, prior p * kernel p x ≤ ∑ p, prior p := by
      apply Finset.sum_le_sum
      intro p _
      rw [← Finset.mul_sum]
      simpa using mul_le_mul_of_nonneg_left (hk p) (hp p)
    _ = 1 := hpsum

theorem likelihood_ratio_expectation {P X : Type*} [Fintype P] [Fintype X]
    (prior : P → ℚ) (kernel : P → X → ℚ) (null : X → ℚ)
    (hq : ∀ x, null x ≠ 0) :
    ∑ x, null x * ratio prior kernel null x = ∑ x, mixture prior kernel x := by
  apply Finset.sum_congr rfl
  intro x _
  unfold ratio
  field_simp [hq x]

theorem calibrated_false_hit_bound {P X : Type*} [Fintype P] [Fintype X]
    (prior : P → ℚ) (kernel : P → X → ℚ) (null : X → ℚ) (threshold : ℚ)
    (hp : ∀ p, 0 ≤ prior p) (hpsum : ∑ p, prior p = 1)
    (hk0 : ∀ p x, 0 ≤ kernel p x) (hk1 : ∀ p, ∑ x, kernel p x ≤ 1)
    (hq : ∀ x, 0 < null x) (_hqsum : ∑ x, null x = 1) (ht : 0 < threshold) :
    hitMass null (ratio prior kernel null) threshold ≤ 1 / threshold := by
  apply (le_div_iff₀ ht).2
  rw [hitMass, Finset.sum_mul]
  calc
    ∑ x, (if threshold ≤ ratio prior kernel null x then null x else 0) * threshold
        ≤ ∑ x, null x * ratio prior kernel null x := by
      apply Finset.sum_le_sum
      intro x _
      by_cases h : threshold ≤ ratio prior kernel null x
      · simp only [if_pos h]
        exact mul_le_mul_of_nonneg_left h (le_of_lt (hq x))
      · simp only [if_neg h, zero_mul]
        exact mul_nonneg (le_of_lt (hq x))
          (div_nonneg (mixture_nonnegative prior kernel hp hk0 x) (le_of_lt (hq x)))
    _ = ∑ x, mixture prior kernel x :=
      likelihood_ratio_expectation prior kernel null (fun x => ne_of_gt (hq x))
    _ ≤ 1 := mixture_mass_bound prior kernel hp hpsum hk1

theorem mutation_outcome_total {B : Type*} [Fintype B]
    (deletion : ℚ) (emission : B → ℚ) (he : ∑ b, emission b = 1) :
    ∑ o : Option B, mutationOutcome deletion emission o = 1 := by
  simp only [Fintype.sum_option, mutationOutcome, ← Finset.mul_sum, he]
  ring

theorem mutation_outcome_nonnegative {B : Type*}
    (deletion : ℚ) (hd0 : 0 ≤ deletion) (hd1 : deletion ≤ 1)
    (emission : B → ℚ) (he : ∀ b, 0 ≤ emission b) (o : Option B) :
    0 ≤ mutationOutcome deletion emission o := by
  cases o with
  | none => exact hd0
  | some b => exact mul_nonneg (sub_nonneg.mpr hd1) (he b)

theorem mutation_histories_total {B : Type*} [Fintype B]
    (n : ℕ) (deletion : ℚ) (emission : Fin n → B → ℚ)
    (he : ∀ i, ∑ b, emission i b = 1) :
    ∑ h : Fin n → Option B, mutationHistory n deletion emission h = 1 := by
  classical
  unfold mutationHistory
  rw [← Fintype.prod_sum]
  simp_rw [mutation_outcome_total deletion _ (he _)]
  simp

theorem mutation_histories_nonnegative {B : Type*}
    (n : ℕ) (deletion : ℚ) (hd0 : 0 ≤ deletion) (hd1 : deletion ≤ 1)
    (emission : Fin n → B → ℚ) (he : ∀ i b, 0 ≤ emission i b)
    (h : Fin n → Option B) : 0 ≤ mutationHistory n deletion emission h := by
  exact Finset.prod_nonneg (fun i _ =>
    mutation_outcome_nonnegative deletion hd0 hd1 (emission i) (he i) (h i))

theorem observed_kernel_total {P H X : Type*} [Fintype H] [Fintype X] [DecidableEq X]
    (history : P → H → ℚ) (observe : H → X) (p : P) :
    ∑ x, observedKernel history observe p x = ∑ h, history p h := by
  unfold observedKernel
  rw [Finset.sum_comm]
  simp

theorem observed_kernel_nonnegative {P H X : Type*} [Fintype H] [DecidableEq X]
    (history : P → H → ℚ) (observe : H → X) (hh : ∀ p h, 0 ≤ history p h) (p : P) (x : X) :
    0 ≤ observedKernel history observe p x := by
  apply Finset.sum_nonneg
  intro h _
  split_ifs
  · exact hh p h
  · exact le_rfl

theorem mem_bounded_words {A : Type*} [Fintype A] [DecidableEq A]
    (bound : ℕ) (word : List A) : word ∈ boundedWords A bound ↔ word.length ≤ bound := by
  induction bound generalizing word with
  | zero => simp [boundedWords]
  | succ bound ih =>
      cases word with
      | nil => simp [boundedWords]
      | cons a word => simp [boundedWords, ih]

theorem finite_path_law_nonnegative {I A : Type*} [Fintype I] [DecidableEq A]
    (weight : I → ℚ) (paths : I → List A) (hw : ∀ i, 0 ≤ weight i) (word : List A) :
    0 ≤ finitePathLaw weight paths word := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hw i
  · exact le_rfl

theorem finite_path_law_supported {I A : Type*} [Fintype I] [DecidableEq A]
    (weight : I → ℚ) (paths : I → List A) (bound : ℕ)
    (hb : ∀ i, (paths i).length ≤ bound) : Supported bound (finitePathLaw weight paths) := by
  intro word hword
  by_contra hlength
  apply hword
  apply Finset.sum_eq_zero
  intro i _
  have hi : paths i ≠ word := by
    intro heq
    exact hlength (heq ▸ hb i)
  simp [hi]

theorem finite_path_law_total {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (weight : I → ℚ) (paths : I → List A) (bound : ℕ)
    (hb : ∀ i, (paths i).length ≤ bound) :
    languageMass bound (finitePathLaw weight paths) = ∑ i, weight i := by
  unfold languageMass finitePathLaw
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hi := (mem_bounded_words bound (paths i)).2 (hb i)
  simp [hi]

theorem language_mass_nonnegative {A : Type*} [Fintype A] [DecidableEq A]
    (bound : ℕ) (law : List A → ℚ) (hw : ∀ word, 0 ≤ law word) :
    0 ≤ languageMass bound law := by
  exact Finset.sum_nonneg (fun word _ => hw word)

theorem zero_language_mass {A : Type*} [Fintype A] [DecidableEq A]
    (bound : ℕ) (law : List A → ℚ) (hw : ∀ word, 0 ≤ law word)
    (hs : Supported bound law) (hz : languageMass bound law = 0) (word : List A) :
    law word = 0 := by
  by_contra hword
  have hmem := (mem_bounded_words bound word).2 (hs word hword)
  have hle : law word ≤ languageMass bound law :=
    Finset.single_le_sum (fun w _ => hw w) hmem
  have : law word = 0 := by linarith [hw word]
  exact hword this

theorem derivative_supported {A : Type*} (bound : ℕ) (law : List A → ℚ)
    (hs : Supported bound law) (a : A) : Supported bound (derivative law a) := by
  intro word hword
  have h := hs (a :: word) hword
  simp only [List.length_cons] at h
  omega

theorem normalized_supported {A : Type*} [Fintype A] [DecidableEq A]
    (bound : ℕ) (law : List A → ℚ) (hs : Supported bound law) :
    Supported bound (normalizeLaw bound law) := by
  intro word hword
  apply hs word
  intro hz
  exact hword (by simp [normalizeLaw, hz])

theorem normalized_language_mass {A : Type*} [Fintype A] [DecidableEq A]
    (bound : ℕ) (law : List A → ℚ) (hm : languageMass bound law ≠ 0) :
    languageMass bound (normalizeLaw bound law) = 1 := by
  unfold languageMass normalizeLaw
  rw [← Finset.sum_div]
  exact div_self hm

theorem canonical_generator_exact {A : Type*} [Fintype A] [DecidableEq A]
    (bound : ℕ) (law : List A → ℚ) (hw : ∀ word, 0 ≤ law word)
    (hs : Supported bound law) (word : List A) :
    canonicalGenerate bound law word = normalizeLaw bound law word := by
  induction word generalizing law with
  | nil => rfl
  | cons a word ih =>
      have hc0 : ∀ w, 0 ≤ derivative law a w := fun w => hw (a :: w)
      have hcs := derivative_supported bound law hs a
      have hn0 : ∀ w, 0 ≤ normalizeLaw bound (derivative law a) w := by
        intro w
        exact div_nonneg (hc0 w) (language_mass_nonnegative bound _ hc0)
      have hns := normalized_supported bound (derivative law a) hcs
      rw [canonicalGenerate, ih _ hn0 hns]
      by_cases hz : languageMass bound (derivative law a) = 0
      · have hv := zero_language_mass bound (derivative law a) hc0 hcs hz word
        change law (a :: word) = 0 at hv
        simp [normalizeLaw, hz, hv]
      · rw [normalizeLaw, normalized_language_mass bound _ hz, div_one]
        change languageMass bound (derivative law a) / languageMass bound law *
            (law (a :: word) / languageMass bound (derivative law a)) =
          law (a :: word) / languageMass bound law
        simp only [div_eq_mul_inv]
        calc
          languageMass bound (derivative law a) * (languageMass bound law)⁻¹ *
              (law (a :: word) * (languageMass bound (derivative law a))⁻¹) =
            (languageMass bound (derivative law a) *
              (languageMass bound (derivative law a))⁻¹) *
              (law (a :: word) * (languageMass bound law)⁻¹) := by ring
          _ = law (a :: word) * (languageMass bound law)⁻¹ := by simp [hz]

theorem canonical_generator_same_state {A : Type*} [Fintype A] [DecidableEq A]
    (bound : ℕ) (law other : List A → ℚ)
    (hl : ∀ word, 0 ≤ law word) (ho : ∀ word, 0 ≤ other word)
    (hls : Supported bound law) (hos : Supported bound other)
    (heq : normalizeLaw bound law = normalizeLaw bound other) (word : List A) :
    canonicalGenerate bound law word = canonicalGenerate bound other word := by
  rw [canonical_generator_exact bound law hl hls,
    canonical_generator_exact bound other ho hos, heq]

theorem canonical_empirical_exact {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (weight : I → ℚ) (paths : I → List A) (bound : ℕ)
    (hw : ∀ i, 0 ≤ weight i) (hb : ∀ i, (paths i).length ≤ bound) (word : List A) :
    canonicalGenerate bound (finitePathLaw weight paths) word =
      finitePathLaw weight paths word / (∑ i, weight i) := by
  rw [canonical_generator_exact bound _ (finite_path_law_nonnegative weight paths hw)
    (finite_path_law_supported weight paths bound hb)]
  unfold normalizeLaw
  rw [finite_path_law_total weight paths bound hb]

theorem normalized_derivative_congruence {A B : Type*} [Fintype B]
    (w z : A → B → ℚ) (M N : ℚ) (hM : M ≠ 0) (hN : N ≠ 0)
    (h : ∀ a b, w a b / M = z a b / N) (a : A)
    (hw : rowMass w a ≠ 0) (hz : rowMass z a ≠ 0) :
    rowLaw w a = rowLaw z a := by
  have hm : rowMass w a / M = rowMass z a / N := by
    simp only [rowMass, Finset.sum_div]
    exact Finset.sum_congr rfl (fun b _ => h a b)
  funext b
  have hb := h a b
  have hb' : w a b * N = z a b * M := (div_eq_div_iff hM hN).1 hb
  have hm' : rowMass w a * N = rowMass z a * M :=
    (div_eq_div_iff hM hN).1 hm
  apply (div_eq_div_iff hw hz).2
  apply (mul_right_cancel₀ hN)
  calc
    w a b * rowMass z a * N = w a b * (rowMass z a * N) := by ring
    _ = rowMass z a * (w a b * N) := by ring
    _ = rowMass z a * (z a b * M) := by rw [hb']
    _ = z a b * (rowMass z a * M) := by ring
    _ = z a b * (rowMass w a * N) := by rw [← hm']
    _ = z a b * rowMass w a * N := by ring

theorem canonical_transition_congruence {A : Type*} [Fintype A] [DecidableEq A]
    (bound : ℕ) (law other : List A → ℚ)
    (heq : normalizeLaw bound law = normalizeLaw bound other) (a : A) :
    languageMass bound (derivative law a) / languageMass bound law =
      languageMass bound (derivative other a) / languageMass bound other := by
  simp only [languageMass, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro word _
  exact congrFun heq (a :: word)

theorem normalized_law_derivative_congruence {A : Type*} [Fintype A] [DecidableEq A]
    (bound : ℕ) (law other : List A → ℚ)
    (hM : languageMass bound law ≠ 0) (hN : languageMass bound other ≠ 0)
    (heq : normalizeLaw bound law = normalizeLaw bound other) (a : A)
    (hd : languageMass bound (derivative law a) ≠ 0)
    (he : languageMass bound (derivative other a) ≠ 0) :
    normalizeLaw bound (derivative law a) = normalizeLaw bound (derivative other a) := by
  have hm := canonical_transition_congruence bound law other heq a
  have hm' := (div_eq_div_iff hM hN).1 hm
  funext word
  have hb : law (a :: word) / languageMass bound law =
      other (a :: word) / languageMass bound other := congrFun heq (a :: word)
  have hb' := (div_eq_div_iff hM hN).1 hb
  change law (a :: word) / languageMass bound (derivative law a) =
    other (a :: word) / languageMass bound (derivative other a)
  apply (div_eq_div_iff hd he).2
  apply (mul_right_cancel₀ hN)
  calc
    law (a :: word) * languageMass bound (derivative other a) * languageMass bound other =
        languageMass bound (derivative other a) * (law (a :: word) * languageMass bound other) := by ring
    _ = languageMass bound (derivative other a) * (other (a :: word) * languageMass bound law) := by rw [hb']
    _ = other (a :: word) * (languageMass bound (derivative other a) * languageMass bound law) := by ring
    _ = other (a :: word) * (languageMass bound (derivative law a) * languageMass bound other) := by rw [← hm']
    _ = other (a :: word) * languageMass bound (derivative law a) * languageMass bound other := by ring

theorem flip_ne {n : ℕ} (hn : 0 < n) (b : BitPath n) : flip b ≠ b := by
  intro h
  have hi := congrFun h ⟨0, hn⟩
  simp only [flip] at hi
  cases b ⟨0, hn⟩ <;> simp_all

theorem paired_total {n : ℕ} (b : BitPath n) : ∑ x : BitPath n, paired b x = 1 := by
  classical
  norm_num [paired, Finset.sum_add_distrib]

theorem paired_at_self {n : ℕ} (hn : 0 < n) (b : BitPath n) : paired b b = 1 / 2 := by
  simp [paired, Ne.symm (flip_ne hn b)]

theorem paired_off_support {n : ℕ} (b x : BitPath n) (hb : x ≠ b) (hf : x ≠ flip b) :
    paired b x = 0 := by
  simp [paired, hb, hf]

theorem paired_nonnegative {n : ℕ} (b x : BitPath n) : 0 ≤ paired b x := by
  unfold paired
  split_ifs <;> norm_num

theorem all_local_marginals_half {n : ℕ} (b : BitPath n) (i : Fin n) (a : Bool) :
    choiceMass b i a = 1 / 2 := by
  classical
  unfold choiceMass paired
  have hsplit : ∀ x : BitPath n,
      (if x i = a then
        ((if x = b then (1 / 2 : ℚ) else 0) +
          (if x = flip b then (1 / 2 : ℚ) else 0)) else 0) =
      (if x i = a then (if x = b then (1 / 2 : ℚ) else 0) else 0) +
        (if x i = a then (if x = flip b then (1 / 2 : ℚ) else 0) else 0) := by
    intro x
    by_cases h : x i = a <;> simp [h]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ x : BitPath n, if x i = a then (if x = b then (1 / 2 : ℚ) else 0) else 0) =
      if b i = a then (1 / 2 : ℚ) else 0 := by
    have he : ∀ x : BitPath n,
        (if x i = a then (if x = b then (1 / 2 : ℚ) else 0) else 0) =
        if x = b then (if b i = a then (1 / 2 : ℚ) else 0) else 0 := by
      intro x
      by_cases h : x = b <;> simp [h]
    simp_rw [he]
    simp
  have h2 : (∑ x : BitPath n, if x i = a then (if x = flip b then (1 / 2 : ℚ) else 0) else 0) =
      if flip b i = a then (1 / 2 : ℚ) else 0 := by
    have he : ∀ x : BitPath n,
        (if x i = a then (if x = flip b then (1 / 2 : ℚ) else 0) else 0) =
        if x = flip b then (if flip b i = a then (1 / 2 : ℚ) else 0) else 0 := by
      intro x
      by_cases h : x = flip b <;> simp [h]
    simp_rw [he]
    simp
  rw [h1, h2]
  simp only [flip]
  have hbval : b i = true ∨ b i = false := by cases b i <;> simp
  rcases hbval with hh | hh <;> cases a <;> norm_num [hh]

theorem same_diamond_edge_statistics {n : ℕ} (b c : BitPath n)
    (edge : Fin n × Bool × Bool) : diamondEdgeMass b edge = diamondEdgeMass c edge := by
  simp [diamondEdgeMass, all_local_marginals_half]

theorem number_of_diamond_paths (n : ℕ) : Fintype.card (BitPath n) = 2 ^ n := by
  simp [BitPath]

theorem local_model_normalized (n : ℕ) : ∑ _ : BitPath n, localPathMass n = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    number_of_diamond_paths, localPathMass]
  push_cast
  rw [← mul_pow]
  norm_num

theorem retained_mass_exact {n : ℕ} (hn : 0 < n) (b : BitPath n) :
    retainedMass b = 2 * localPathMass n := by
  classical
  have hb : b ≠ flip b := Ne.symm (flip_ne hn b)
  have he : ∀ x : BitPath n,
      (if x = b ∨ x = flip b then localPathMass n else 0) =
      (if x = b then localPathMass n else 0) +
        (if x = flip b then localPathMass n else 0) := by
    intro x
    by_cases h : x = b
    · subst x
      simp [hb]
    · simp [h]
  unfold retainedMass
  simp_rw [he]
  simp [Finset.sum_add_distrib, two_mul]

theorem unsupported_mass_exact {n : ℕ} (hn : 0 < n) (b : BitPath n) :
    unsupportedMass b = 1 - 2 * (1 / 2 : ℚ) ^ n := by
  classical
  have hsum : retainedMass b + unsupportedMass b = 1 := by
    unfold retainedMass unsupportedMass
    rw [← Finset.sum_add_distrib]
    calc
      (∑ x : BitPath n,
        ((if x = b ∨ x = flip b then localPathMass n else 0) +
        (if ¬(x = b ∨ x = flip b) then localPathMass n else 0))) =
          ∑ _ : BitPath n, localPathMass n := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x = b ∨ x = flip b <;> simp [hx]
      _ = 1 := local_model_normalized n
  rw [retained_mass_exact hn b] at hsum
  unfold localPathMass at hsum
  linarith

theorem unsupported_query_inflation {n : ℕ} (epsilon : ℚ) (he : epsilon ≠ 0)
    (b x : BitPath n) (hxb : x ≠ b) (hxf : x ≠ flip b) :
    localPathMass n / smoothed epsilon b x = 1 / epsilon := by
  have hu : localPathMass n ≠ 0 := pow_ne_zero _ (by norm_num : (1 / 2 : ℚ) ≠ 0)
  simp only [smoothed, paired, if_neg hxb, if_neg hxf, add_zero, mul_zero, zero_add]
  field_simp [he, hu]

theorem smoothed_total {n : ℕ} (epsilon : ℚ) (b : BitPath n) :
    ∑ x : BitPath n, smoothed epsilon b x = 1 := by
  unfold smoothed
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    paired_total, local_model_normalized]
  ring

theorem smoothed_nonnegative {n : ℕ} (epsilon : ℚ) (he0 : 0 ≤ epsilon) (he1 : epsilon ≤ 1)
    (b x : BitPath n) : 0 ≤ smoothed epsilon b x := by
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr he1) (paired_nonnegative b x))
    (mul_nonneg he0 (pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2) n))

end
end BranchProfiles
