import WeightedAMA.Metric

open Finset

namespace WeightedAMA

variable {n m : ℕ}

private theorem diff_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (a b : ι → Prop) (s : Finset ι) (h : ∀ i, ¬ (a i ↔ b i) ↔ i ∈ s) :
    (∑ i, w i * bitDiff (a i) (b i)) = ∑ i ∈ s, w i := by
  classical
  have per (i : ι) : w i * bitDiff (a i) (b i) = if i ∈ s then w i else 0 := by
    by_cases agrees : a i ↔ b i
    · have notmem : i ∉ s := fun hi => (h i).mpr hi agrees
      simp [bitDiff,agrees,notmem]
    · simp [bitDiff,agrees,(h i).mp agrees]
  simp_rw [per, sum_ite_mem, univ_inter]

private theorem empty_leftGap (i : Fin n) : leftGap (∅ : Matching n m) i := by simp [leftGap]
private theorem empty_rightGap (j : Fin m) : rightGap (∅ : Matching n m) j := by simp [rightGap]

/-- The distance from an empty alignment to a single match uses its edge and both endpoints. -/
theorem distance_empty_single (W : Weights n m) (i : Fin n) (j : Fin m) :
    distance W ∅ {(i,j)} = (W.matchWeight (i,j) + W.left i + W.right j) / 2 := by
  classical
  unfold distance
  rw [diff_support _ _ _ {(i,j)}, diff_support _ _ _ {i}, diff_support _ _ _ {j}]
  · simp
  · intro k; simp [empty_rightGap]
  · intro k; simp [empty_leftGap]
  · intro e; simp

private theorem distance_left_single_pair (W : Weights n m) (i : Fin n) (j k : Fin m)
    (h : j ≠ k) : distance W {(i,j)} {(i,k)} =
      (W.matchWeight (i,j) + W.right j + (W.matchWeight (i,k) + W.right k)) / 2 := by
  classical
  unfold distance
  have neq : (i,j) ≠ (i,k) := fun eq => h (congrArg Prod.snd eq)
  rw [diff_support _ _ _ {(i,j),(i,k)}, diff_support _ _ _ ∅, diff_support _ _ _ {j,k}]
  · simp [sum_insert, h, neq]; ring
  · intro a
    simp only [rightGap_single, mem_insert, mem_singleton]
    by_cases aj : a = j <;> by_cases ak : a = k <;> simp_all
  · simp
  · intro e
    simp only [mem_insert, mem_singleton]
    by_cases ej : e = (i,j) <;> by_cases ek : e = (i,k) <;> simp_all

private theorem distance_right_single_pair (W : Weights n m) (j : Fin m) (i k : Fin n)
    (h : i ≠ k) : distance W {(i,j)} {(k,j)} =
      (W.matchWeight (i,j) + W.left i + (W.matchWeight (k,j) + W.left k)) / 2 := by
  classical
  unfold distance
  have neq : (i,j) ≠ (k,j) := fun eq => h (congrArg Prod.fst eq)
  rw [diff_support _ _ _ {(i,j),(k,j)}, diff_support _ _ _ {i,k}, diff_support _ _ _ ∅]
  · simp [sum_insert, h, neq]; ring
  · simp
  · intro a
    simp only [leftGap_single, mem_insert, mem_singleton]
    by_cases ai : a = i <;> by_cases ak : a = k <;> simp_all
  · intro e
    simp only [mem_insert, mem_singleton]
    by_cases ei : e = (i,j) <;> by_cases ek : e = (k,j) <;> simp_all

private theorem diagonal (W : Weights n m) (A : Matching n m) : distance W A A = 0 := by
  simp [distance,bitDiff]

private theorem symmetric (W : Weights n m) (A B : Matching n m) : distance W A B = distance W B A := by
  classical
  have comm (a b : Prop) : bitDiff a b = bitDiff b a := by
    by_cases ha : a <;> by_cases hb : b <;> simp [bitDiff,ha,hb]
  have eq {ι : Type} [Fintype ι] (w : ι → ℝ) (a b : ι → Prop) :
      (∑ i, w i * bitDiff (a i) (b i)) = ∑ i, w i * bitDiff (b i) (a i) :=
    sum_congr rfl (fun i _ => by rw [comm])
  unfold distance
  rw [eq (ι := Edge n m) W.matchWeight (· ∈ A) (· ∈ B), eq W.left (leftGap A) (leftGap B),
    eq W.right (rightGap A) (rightGap B)]

private theorem one_of_same_fst {A : Matching 1 m} (valid : Valid A) (e : Edge 1 m) (mem : e ∈ A) : A = {e} := by
  ext f
  simp only [mem_singleton]
  constructor
  · intro hf
    by_contra h
    have eq : f.1 = e.1 := Subsingleton.elim _ _
    rcases valid f hf e mem h with lt | gt <;> simp_all
  · intro eq; rwa [eq]

private theorem one_of_same_snd {A : Matching n 1} (valid : Valid A) (e : Edge n 1) (mem : e ∈ A) : A = {e} := by
  ext f
  simp only [mem_singleton]
  constructor
  · intro hf
    by_contra h
    have eq : f.2 = e.2 := Subsingleton.elim _ _
    rcases valid f hf e mem h with lt | gt <;> simp_all
  · intro eq; rwa [eq]

private theorem empty_or_single_left (A : Matching 1 m) (valid : Valid A) :
    A = ∅ ∨ ∃ j, A = {(0,j)} := by
  classical
  by_cases empty : A = ∅
  · exact Or.inl empty
  · obtain ⟨⟨i,j⟩,h⟩ := ne_empty_iff_nonempty.mp empty
    exact Or.inr ⟨j, (Subsingleton.elim i (0 : Fin 1)) ▸ one_of_same_fst valid (i,j) h⟩

private theorem empty_or_single_right (A : Matching n 1) (valid : Valid A) :
    A = ∅ ∨ ∃ i, A = {(i,0)} := by
  classical
  by_cases empty : A = ∅
  · exact Or.inl empty
  · obtain ⟨⟨i,j⟩,h⟩ := ne_empty_iff_nonempty.mp empty
    exact Or.inr ⟨i, (Subsingleton.elim j (0 : Fin 1)) ▸ one_of_same_snd valid (i,j) h⟩

private def singleChoice {s : ℕ} (edge : Fin s → Edge n m) : Sum Unit (Fin s) → Matching n m
  | .inl _ => ∅
  | .inr k => {edge k}

private theorem singleChoice_valid {s : ℕ} (edge : Fin s → Edge n m) (x : Sum Unit (Fin s)) :
    Valid (singleChoice edge x) := by
  cases x <;> simp [singleChoice,Valid]

private theorem singleChoice_injective {s : ℕ} (edge : Fin s → Edge n m) (he : Function.Injective edge) :
    Function.Injective (singleChoice edge) := by
  intro a b eq
  cases a <;> cases b
  · simp
  · exact (singleton_ne_empty _ eq.symm).elim
  · exact (singleton_ne_empty _ eq).elim
  · simpa [singleChoice, he.eq_iff] using eq

private theorem extra_position {s : ℕ} (large : 2 ≤ s) (x : Fin s) : ∃ y : Fin s, x ≠ y := by
  let a : Fin s := ⟨0, by omega⟩
  let b : Fin s := ⟨1, by omega⟩
  by_cases he : x = a
  · exact ⟨b, by rw [he]; simp [a,b]⟩
  · exact ⟨a, he⟩

private theorem two_alternatives {s : ℕ} (large : 2 ≤ s) (x : Sum Unit (Fin s)) :
    ∃ a c : Sum Unit (Fin s), a ≠ x ∧ c ≠ x ∧ a ≠ c := by
  cases x with
  | inl x =>
    let a : Fin s := ⟨0, by omega⟩
    obtain ⟨b, ne⟩ := extra_position large a
    exact ⟨.inr a, .inr b, by simp, by simp, by simpa using ne⟩
  | inr x =>
    obtain ⟨b, ne⟩ := extra_position large x
    exact ⟨.inl (), .inr b, by simp, by simpa using ne.symm, by simp⟩

private theorem star_class {s : ℕ} (large : 2 ≤ s) (W : Weights n m)
    (edge : Fin s → Edge n m) (he : Function.Injective edge)
    (covers : ∀ A, Valid A → ∃ x, singleChoice edge x = A)
    (spokes : Sum Unit (Fin s) → ℝ)
    (cost : ∀ a b, a ≠ b →
      distance W (singleChoice edge a) (singleChoice edge b) = (spokes a + spokes b) / 2) :
    MetricOn W ↔ SpokeMetric spokes := by
  classical
  constructor
  · intro h
    refine ⟨fun x => ?_, fun a b ne => ?_⟩
    · obtain ⟨a,c,ax,cx,ac⟩ := two_alternatives large x
      have ht := h.1.2.2.2 _ _ _ (singleChoice_valid edge a) (singleChoice_valid edge x) (singleChoice_valid edge c)
      rw [cost a x ax, cost x c cx.symm, cost a c ac] at ht
      linarith
    · have hd := h.2 _ _ (singleChoice_valid edge a) (singleChoice_valid edge b)
          (fun eq => ne (singleChoice_injective edge he eq))
      rw [cost a b ne] at hd
      linarith
  · rintro ⟨spoke_nonneg,spoke_pos⟩
    have nn (A B : Matching n m) (ha : Valid A) (hb : Valid B) : 0 ≤ distance W A B := by
      obtain ⟨a,rfl⟩ := covers A ha
      obtain ⟨b,rfl⟩ := covers B hb
      by_cases d : a = b
      · subst b; rw [diagonal]
      · rw [cost a b d]; linarith [spoke_nonneg a,spoke_nonneg b]
    refine ⟨⟨fun A _ => diagonal W A, fun A B _ _ => symmetric W A B, nn, ?_⟩, ?_⟩
    · intro A B C ha hb hc
      obtain ⟨a,rfl⟩ := covers A ha
      obtain ⟨b,rfl⟩ := covers B hb
      obtain ⟨c,rfl⟩ := covers C hc
      by_cases ab : a = b
      · subst b; rw [diagonal,zero_add]
      by_cases bc : b = c
      · subst c; rw [diagonal,add_zero]
      by_cases ac : a = c
      · subst c
        rw [diagonal, cost a b ab, cost b a bc]
        linarith [spoke_nonneg a,spoke_nonneg b]
      · rw [cost a b ab, cost b c bc, cost a c ac]
        linarith [spoke_nonneg b]
    · intro A B ha hb diff
      obtain ⟨a,rfl⟩ := covers A ha
      obtain ⟨b,rfl⟩ := covers B hb
      have ne : a ≠ b := fun eq => diff (congrArg (singleChoice edge) eq)
      rw [cost a b ne]
      linarith [spoke_pos a b ne]

/-- With one left residue, alignment options form a star of weighted spokes. -/
theorem singleton_left_metric_iff {m : ℕ} (W : Weights 1 m) (rightSize : 2 ≤ m) :
    MetricOn W ↔ SpokeMetric (Sum.elim (fun _ : Unit => W.left 0)
      (fun j => W.matchWeight (0,j) + W.right j)) := by
  apply star_class rightSize W (fun j => (0,j)) (fun _ _ => congrArg Prod.snd)
  · intro A h
    rcases empty_or_single_left A h with eq | ⟨j,eq⟩
    · exact ⟨.inl (),eq.symm⟩
    · exact ⟨.inr j,eq.symm⟩
  · intro a b ne
    cases a with
    | inl u =>
      cases b with
      | inl v => exact (ne (congrArg Sum.inl (Subsingleton.elim u v))).elim
      | inr j => simp only [singleChoice,Sum.elim_inl,Sum.elim_inr,distance_empty_single]; ring
    | inr j =>
      cases b with
      | inl u => simp only [singleChoice,Sum.elim_inl,Sum.elim_inr]; rw [symmetric W, distance_empty_single]; ring
      | inr k => exact distance_left_single_pair W 0 j k (fun eq => ne (congrArg Sum.inr eq))

/-- With one right residue, alignment options form a star of weighted spokes. -/
theorem singleton_right_metric_iff {n : ℕ} (W : Weights n 1) (leftSize : 2 ≤ n) :
    MetricOn W ↔ SpokeMetric (Sum.elim (fun _ : Unit => W.right 0)
      (fun i => W.matchWeight (i,0) + W.left i)) := by
  apply star_class leftSize W (fun i => (i,0)) (fun _ _ => congrArg Prod.fst)
  · intro A h
    rcases empty_or_single_right A h with eq | ⟨i,eq⟩
    · exact ⟨.inl (),eq.symm⟩
    · exact ⟨.inr i,eq.symm⟩
  · intro a b ne
    cases a with
    | inl u =>
      cases b with
      | inl v => exact (ne (congrArg Sum.inl (Subsingleton.elim u v))).elim
      | inr i => simp only [singleChoice,Sum.elim_inl,Sum.elim_inr,distance_empty_single]; ring
    | inr i =>
      cases b with
      | inl u => simp only [singleChoice,Sum.elim_inl,Sum.elim_inr]; rw [symmetric W, distance_empty_single]
      | inr k => exact distance_right_single_pair W 0 i k (fun eq => ne (congrArg Sum.inr eq))

/-- The one-by-one alignment space is a pair of points with one possible distance. -/
theorem metric_one_one (W : Weights 1 1) :
    MetricOn W ↔ 0 < W.left 0 + W.right 0 + W.matchWeight (0,0) := by
  let single : Matching 1 1 := {(0,0)}
  have emptyValid : Valid (∅ : Matching 1 1) := by simp [Valid]
  have oneValid : Valid single := by simp [single,Valid]
  have different : (∅ : Matching 1 1) ≠ single := by simp [single]
  have case_split (A : Matching 1 1) (valid : Valid A) : A = ∅ ∨ A = single := by
    rcases empty_or_single_left A valid with h | ⟨j,h⟩
    · exact Or.inl h
    · have eq : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      exact Or.inr h
  have singleCost : distance W ∅ single = (W.left 0 + W.right 0 + W.matchWeight (0,0)) / 2 := by
    unfold single
    rw [distance_empty_single]
    ring
  constructor
  · intro h
    have cost := h.2 ∅ single emptyValid oneValid different
    rw [singleCost] at cost
    linarith
  · intro positive
    have unequal (A B : Matching 1 1) (a : Valid A) (b : Valid B) (ne : A ≠ B) :
        distance W A B = (W.left 0 + W.right 0 + W.matchWeight (0,0)) / 2 := by
      rcases case_split A a with rfl | rfl <;> rcases case_split B b with rfl | rfl
      · contradiction
      · exact singleCost
      · rw [symmetric W]; exact singleCost
      · contradiction
    have strict (A B : Matching 1 1) (a : Valid A) (b : Valid B) (ne : A ≠ B) : 0 < distance W A B := by
      rw [unequal A B a b ne]
      linarith
    have nn (A B : Matching 1 1) (a : Valid A) (b : Valid B) : 0 ≤ distance W A B := by
      by_cases d : A = B
      · subst B; rw [diagonal]
      · exact (strict A B a b d).le
    refine ⟨⟨fun A _ => diagonal W A, fun A B _ _ => symmetric W A B, nn, ?_⟩, strict⟩
    intro A B C a b c
    by_cases ac : A = C
    · subst C; rw [diagonal]; exact add_nonneg (nn A B a b) (nn B A b a)
    by_cases ab : A = B
    · subst B; rw [diagonal,zero_add]
    have hab := unequal A B a b ab
    have hac := unequal A C a c ac
    linarith [nn B C b c]

private theorem partner_cost {ι : Type} [Fintype ι] (w : ι → ℝ) (wn : ∀ i, 0 ≤ w i)
    (side : Edge n m → ι) (gap : Matching n m → ι → Prop)
    (gap_iff : ∀ A i, gap A i ↔ ∀ e ∈ A, side e ≠ i)
    (A B : Matching n m) (unique : ∀ e ∈ A, ∀ f ∈ A, side e = side f → e = f)
    (e : Edge n m) (inA : e ∈ A) (notB : e ∉ B) :
    2 * w (side e) ≤ (∑ f, w (side f) * bitDiff (f ∈ A) (f ∈ B)) +
        ∑ i, w i * bitDiff (gap A i) (gap B i) := by
  classical
  let E := fun f : Edge n m => w (side f) * bitDiff (f ∈ A) (f ∈ B)
  let G := fun i => w i * bitDiff (gap A i) (gap B i)
  have en (f : Edge n m) : 0 ≤ E f := by
    by_cases h : (f ∈ A) ↔ f ∈ B <;> simp [E,bitDiff,h,wn]
  have gn (i : ι) : 0 ≤ G i := by
    by_cases h : gap A i ↔ gap B i <;> simp [G,bitDiff,h,wn]
  have eCost : E e = w (side e) := by simp [E,bitDiff,inA,notB]
  by_cases bGap : gap B (side e)
  · have aGap : ¬ gap A (side e) := fun h => (gap_iff A _).mp h _ inA rfl
    have gCost : G (side e) = w (side e) := by simp [G,bitDiff,aGap,bGap]
    have eBound := single_le_sum (f := E) (fun f _ => en f) (mem_univ e)
    have gBound := single_le_sum (f := G) (fun i _ => gn i) (mem_univ (side e))
    rw [eCost] at eBound
    rw [gCost] at gBound
    linarith
  · rw [gap_iff] at bGap
    push_neg at bGap
    obtain ⟨f,inB,eq⟩ := bGap
    have ne : e ≠ f := fun h => notB (h ▸ inB)
    have notA : f ∉ A := fun h => ne (unique e inA f h eq.symm)
    have fCost : E f = w (side e) := by simp [E,bitDiff,notA,inB,eq]
    have pairBound : ∑ k ∈ ({e,f} : Finset (Edge n m)), E k ≤ ∑ k, E k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => en k)
    simp [ne,eCost,fCost] at pairBound
    linarith [sum_nonneg (fun k (_ : k ∈ (univ : Finset ι)) => gn k)]

private theorem additive_ordered_lower (W : Weights n m) (weights : Nonnegative W)
    (additive : EndpointAdditive W) (A B : Matching n m) (av : Valid A)
    (e : Edge n m) (ea : e ∈ A) (eb : e ∉ B) :
    W.left e.1 + W.right e.2 ≤ distance W A B := by
  have left_spec (P : Matching n m) (i : Fin n) : leftGap P i ↔ ∀ f ∈ P, f.1 ≠ i := by
    constructor
    · rintro h ⟨k,j⟩ mem eq; exact h j (eq ▸ mem)
    · exact fun h j mem => h (i,j) mem rfl
  have right_spec (P : Matching n m) (j : Fin m) : rightGap P j ↔ ∀ f ∈ P, f.2 ≠ j := by
    constructor
    · rintro h ⟨i,k⟩ mem eq; exact h i (eq ▸ mem)
    · exact fun h i mem => h (i,j) mem rfl
  have left_uniq (x : Edge n m) (hx : x ∈ A) (y : Edge n m) (hy : y ∈ A) (eq : x.1 = y.1) : x = y := by
    by_contra diff
    rcases av x hx y hy diff with h | h <;> simp_all
  have right_uniq (x : Edge n m) (hx : x ∈ A) (y : Edge n m) (hy : y ∈ A) (eq : x.2 = y.2) : x = y := by
    by_contra diff
    rcases av x hx y hy diff with h | h <;> simp_all
  have left_bound := partner_cost W.left weights.1 Prod.fst leftGap left_spec A B left_uniq e ea eb
  have right_bound := partner_cost W.right weights.2.1 Prod.snd rightGap right_spec A B right_uniq e ea eb
  unfold distance EndpointAdditive at *
  simp only [additive,add_mul,sum_add_distrib]
  linarith

/-- The smallest additive separation is attained by the empty alignment and a least-weight match. -/
theorem additive_separation (W : Weights n m) (weights : Nonnegative W)
    (additive : EndpointAdditive W) (i₀ : Fin n) (j₀ : Fin m)
    (leftLeast : ∀ i, W.left i₀ ≤ W.left i)
    (rightLeast : ∀ j, W.right j₀ ≤ W.right j) :
    (∀ A B, Valid A → Valid B → A ≠ B → W.left i₀ + W.right j₀ ≤ distance W A B) ∧
    distance W ∅ {(i₀,j₀)} = W.left i₀ + W.right j₀ := by
  classical
  constructor
  · intro A B av bv diff
    by_cases subset : A ⊆ B
    · have notSub : ¬ B ⊆ A := fun h => diff (Subset.antisymm subset h)
      obtain ⟨e, eB, eA⟩ := not_subset.mp notSub
      rw [symmetric W]
      exact (add_le_add (leftLeast e.1) (rightLeast e.2)).trans (additive_ordered_lower W weights additive B A bv e eB eA)
    · obtain ⟨e, eA, eB⟩ := not_subset.mp subset
      exact (add_le_add (leftLeast e.1) (rightLeast e.2)).trans (additive_ordered_lower W weights additive A B av e eA eB)
  · rw [distance_empty_single, additive]
    ring

end WeightedAMA
