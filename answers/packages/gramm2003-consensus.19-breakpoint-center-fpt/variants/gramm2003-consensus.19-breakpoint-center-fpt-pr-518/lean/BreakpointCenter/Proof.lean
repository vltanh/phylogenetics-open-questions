import BreakpointCenter.Defs

namespace BreakpointCenter
variable {α : Type*} [DecidableEq α]

private theorem split_card (U V : Finset α) :
    (U \ V).card + (U ∩ V).card = U.card := by
  have hd : Disjoint (U \ V) (U ∩ V) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).2
  have hu : (U \ V) ∪ (U ∩ V) = U := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [← Finset.card_union_of_disjoint hd, hu]

/-- Equation (1) of the paper, with no equal-cardinality assumption. -/
theorem counting (R I C : Finset α) :
    dist I C + ((R \ I) ∩ (R \ C)).card +
      ((I \ R) ∩ (C \ R)).card =
    (I \ R).card + (R \ C).card := by
  have hs : I \ C = ((I \ R) \ (C \ R)) ∪ ((R \ C) \ (R \ I)) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hd : Disjoint ((I \ R) \ (C \ R)) ((R \ C) \ (R \ I)) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1
  have h1 := split_card (I \ R) (C \ R)
  have h2 := split_card (R \ C) (R \ I)
  rw [Finset.inter_comm (R \ C) (R \ I)] at h2
  unfold dist
  rw [hs, Finset.card_union_of_disjoint hd]
  omega

theorem balance (R C : Finset α) (h : R.card = C.card) :
    (R \ C).card = (C \ R).card := by
  have h1 := split_card R C
  have h2 := split_card C R
  rw [Finset.inter_comm C R] at h2
  omega

/-- Lemma (Progress): at least one branch preserves a true target. -/
theorem progress (R I C T : Finset α) (d : ℕ)
    (hm : (R \ C).card ≤ (R \ T).card)
    (ht : dist I T ≤ d) (hc : d < dist I C) :
    (∃ e ∈ (R \ I) \ (R \ C), e ∈ R \ T) ∨
    (∃ e ∈ (I \ R) \ (C \ R), e ∈ T \ R) := by
  by_contra hn
  have hF : (R \ I) ∩ (R \ T) ⊆ (R \ I) ∩ (R \ C) := by
    intro e he
    obtain ⟨hf,ht'⟩ := Finset.mem_inter.mp he
    by_cases hx : e ∈ R \ C
    · exact Finset.mem_inter.mpr ⟨hf,hx⟩
    · exact False.elim (hn (Or.inl ⟨e,Finset.mem_sdiff.mpr ⟨hf,hx⟩,ht'⟩))
  have hB : (I \ R) ∩ (T \ R) ⊆ (I \ R) ∩ (C \ R) := by
    intro e he
    obtain ⟨hf,ht'⟩ := Finset.mem_inter.mp he
    by_cases hx : e ∈ C \ R
    · exact Finset.mem_inter.mpr ⟨hf,hx⟩
    · exact False.elim (hn (Or.inr ⟨e,Finset.mem_sdiff.mpr ⟨hf,hx⟩,ht'⟩))
  have hf := Finset.card_le_card hF
  have hb := Finset.card_le_card hB
  have h1 := counting R I C
  have h2 := counting R I T
  omega

theorem branch_bound (R I C : Finset α) (d : ℕ)
    (heq : R.card = I.card) (h : (R \ I).card ≤ 2*d) :
    ((R \ I) \ (R \ C)).card + ((I \ R) \ (C \ R)).card ≤ 4*d := by
  have h1 : (R \ I) \ (R \ C) ⊆ R \ I := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have h2 : (I \ R) \ (C \ R) ⊆ I \ R := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have h3 := Finset.card_le_card h1
  have h4 := Finset.card_le_card h2
  have h5 := balance R I heq
  omega

theorem search_sound {R : Finset α} {d : ℕ} {legal : Finset α → Prop}
    {inputs : Finset (Finset α)} {O : Oracle R d legal}
    {V : Violator inputs d} {fuel : ℕ} {D A : Finset α}
    (h : Accepted R d legal inputs O V fuel D A) :
    ∃ C, legal C ∧ IsCenter inputs d C := by
  induction h with
  | done hp hb => exact ⟨_, (O.sound hp).valid, V.good hb⟩
  | cut _ _ _ _ ih => exact ih
  | add _ _ _ _ ih => exact ih

private theorem extend_cut {R : Finset α} {d : ℕ} {legal : Finset α → Prop}
    {D A C T I : Finset α} {e : α}
    (hc : Local R d legal D A C) (ht : Local R d legal D A T)
    (he : e ∈ (R \ I) \ (R \ C)) (het : e ∈ R \ T) :
    Local R d legal (insert e D) A T ∧ (insert e D).card = D.card+1 := by
  have hn : e ∉ D := fun h => (Finset.mem_sdiff.mp he).2 (hc.cutForced h)
  have hs : insert e D ⊆ R \ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact het
    · exact ht.cutForced hx
  exact ⟨⟨ht.valid,ht.cutBound,ht.addBound,hs,ht.addForced⟩,
    Finset.card_insert_of_notMem hn⟩

private theorem extend_add {R : Finset α} {d : ℕ} {legal : Finset α → Prop}
    {D A C T I : Finset α} {e : α}
    (hc : Local R d legal D A C) (ht : Local R d legal D A T)
    (he : e ∈ (I \ R) \ (C \ R)) (het : e ∈ T \ R) :
    Local R d legal D (insert e A) T ∧ (insert e A).card = A.card+1 := by
  have hn : e ∉ A := fun h => (Finset.mem_sdiff.mp he).2 (hc.addForced h)
  have hs : insert e A ⊆ T \ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact het
    · exact ht.addForced hx
  exact ⟨⟨ht.valid,ht.cutBound,ht.addBound,ht.cutForced,hs⟩,
    Finset.card_insert_of_notMem hn⟩

/-- A feasible target yields a successful branch before the edit budget is exhausted. -/
theorem search_complete {R : Finset α} {d : ℕ} {legal : Finset α → Prop}
    {inputs : Finset (Finset α)} (O : Oracle R d legal) (V : Violator inputs d)
    {T : Finset α} (hcenter : IsCenter inputs d T) (fuel : ℕ)
    {D A : Finset α} (ht : Local R d legal D A T)
    (hbudget : 2*d ≤ fuel + D.card + A.card) :
    Accepted R d legal inputs O V fuel D A := by
  induction fuel generalizing D A with
  | zero =>
    obtain ⟨C,hp,hm⟩ := O.minimum ht
    have hc := O.sound hp
    cases hb : V.pick C with
    | none => exact Accepted.done hp hb
    | some I =>
      obtain ⟨hi,hv⟩ := V.bad hb
      rcases progress R I C T d hm (hcenter I hi) hv with
        ⟨e,he,het⟩ | ⟨e,he,het⟩
      · obtain ⟨ht',hinc⟩ := extend_cut hc ht he het
        have hD := (Finset.card_le_card ht'.cutForced).trans ht'.cutBound
        have hA := (Finset.card_le_card ht.addForced).trans ht.addBound
        omega
      · obtain ⟨ht',hinc⟩ := extend_add hc ht he het
        have hD := (Finset.card_le_card ht.cutForced).trans ht.cutBound
        have hA := (Finset.card_le_card ht'.addForced).trans ht'.addBound
        omega
  | succ fuel ih =>
    obtain ⟨C,hp,hm⟩ := O.minimum ht
    have hc := O.sound hp
    cases hb : V.pick C with
    | none => exact Accepted.done hp hb
    | some I =>
      obtain ⟨hi,hv⟩ := V.bad hb
      rcases progress R I C T d hm (hcenter I hi) hv with
        ⟨e,he,het⟩ | ⟨e,he,het⟩
      · obtain ⟨ht',hinc⟩ := extend_cut hc ht he het
        exact Accepted.cut hp hb he (ih ht' (by omega))
      · obtain ⟨ht',hinc⟩ := extend_add hc ht he het
        exact Accepted.add hp hb he (ih ht' (by omega))

/-- Exactness of the paper's finite search, relative to an exact local oracle. -/
theorem search_correct {R : Finset α} {d : ℕ} {legal : Finset α → Prop}
    {inputs : Finset (Finset α)} (O : Oracle R d legal) (V : Violator inputs d)
    (hr : R ∈ inputs) (hcard : ∀ T, legal T → T.card = R.card) :
    Accepted R d legal inputs O V (2*d) ∅ ∅ ↔
      ∃ T, legal T ∧ IsCenter inputs d T := by
  constructor
  · exact search_sound
  · rintro ⟨T,hlegal,hcenter⟩
    have hcut : (R \ T).card ≤ d := hcenter R hr
    have hadd : (T \ R).card ≤ d := by
      rw [← balance R T (hcard T hlegal).symm]
      exact hcut
    have ht : Local R d legal ∅ ∅ T :=
      ⟨hlegal,hcut,hadd,Finset.empty_subset _,Finset.empty_subset _⟩
    exact search_complete O V hcenter (2*d) ht (by simp)

/- Rank-preserving compression, Section 3. -/
private theorem greedy_le (S : Finset ℕ) (f : ℕ → ℕ) (t : ℕ)
    (hm : ∀ i j, i < j → j < t → f i < f j) :
    ∀ i, i < t → greedy S f i ≤ f i := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [greedy]
    split_ifs <;> omega
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hstep := hm i (i+1) (by omega) hi
    simp only [greedy]
    split_ifs <;> omega

private theorem greedy_mark (S : Finset ℕ) (f : ℕ → ℕ) (i : ℕ)
    (h : f i ∈ S) : greedy S f i = f i := by
  cases i <;> simp [greedy,h]

private theorem greedy_near (S : Finset ℕ) (f : ℕ → ℕ) :
    ∀ i, ∃ a ∈ insert 0 S, ∃ b ≤ i, greedy S f i = a+b := by
  intro i
  induction i with
  | zero =>
    by_cases h : f 0 ∈ S
    · exact ⟨f 0, Finset.mem_insert_of_mem h,0,by omega,by simp [greedy,h]⟩
    · exact ⟨0, Finset.mem_insert_self _ _,0,by omega,by simp [greedy,h]⟩
  | succ i ih =>
    by_cases h : f (i+1) ∈ S
    · exact ⟨f (i+1),Finset.mem_insert_of_mem h,0,by omega,by simp [greedy,h]⟩
    · obtain ⟨a,ha,b,hb,he⟩ := ih
      refine ⟨a,ha,b+1,by omega,?_⟩
      simp only [greedy,if_neg h]
      omega

private theorem greedy_strict (S : Finset ℕ) (f : ℕ → ℕ) (t : ℕ)
    (hm : ∀ i j, i < j → j < t → f i < f j) :
    ∀ i j, i < j → j < t → greedy S f i < greedy S f j := by
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hij hj
    have hprev := greedy_le S f t hm j (by omega)
    have hstep := hm j (j+1) (by omega) hj
    have hs : greedy S f j < greedy S f (j+1) := by
      simp only [greedy]
      split_ifs <;> omega
    by_cases he : i=j
    · simpa [he] using hs
    · exact lt_trans (ih (by omega) (by omega)) hs

/-- Paper's signed rank compression (m is n+1). -/
theorem rank_compression (m d t : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (ht : t ≤ d) (hbound : ∀ i, i < t → f i < m)
    (hmono : ∀ i j, i < j → j < t → f i < f j) :
    ∃ g : ℕ → ℕ,
      (∀ i j, i < j → j < t → g i < g j) ∧
      (∀ i, i < t → g i < m ∧ Representative S d (g i)) ∧
      (∀ i, i < t → f i ∈ S → g i = f i) := by
  refine ⟨greedy S f, greedy_strict S f t hmono, ?_, ?_⟩
  · intro i hi
    have hle := greedy_le S f t hmono i hi
    obtain ⟨a,ha,b,hb,he⟩ := greedy_near S f i
    exact ⟨lt_of_le_of_lt hle (hbound i hi),⟨a,ha,b,by omega,he⟩⟩
  · intro i _ h
    exact greedy_mark S f i h

/-- Forced novel joins are unchanged under a rank map fixing their marked ports. -/
theorem preserve_forced_joins (t : ℕ) (S : Finset ℕ) (f g : ℕ → ℕ)
    (P : Pattern) (A : Finset Edge)
    (hrank : ∀ E ∈ P, ∀ p ∈ E, p.1 < t)
    (hmarked : ∀ E ∈ A, ∀ p ∈ E, p.1 ∈ S)
    (hfix : ∀ i, i < t → f i ∈ S → g i = f i)
    (ha : A ⊆ decode f P) : A ⊆ decode g P := by
  intro E he
  obtain ⟨Q,hQ,hEQ⟩ := Finset.mem_image.mp (ha he)
  have hp : ∀ p ∈ Q, mapPort g p = mapPort f p := by
    intro p hp
    have hm : mapPort f p ∈ E := by
      rw [← hEQ]
      exact Finset.mem_image.mpr ⟨p,hp,rfl⟩
    simp only [mapPort]
    rw [hfix p.1 (hrank Q hQ p hp) (hmarked E he (mapPort f p) hm)]
  have hE : Q.image (mapPort g) = Q.image (mapPort f) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp',hx'⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨p,hp',(hp p hp').symm.trans hx'⟩
    · intro hx
      obtain ⟨p,hp',hx'⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨p,hp',(hp p hp').trans hx'⟩
  exact Finset.mem_image.mpr ⟨Q,hQ,hE.trans hEQ⟩

end BreakpointCenter
