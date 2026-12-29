module

public import AnchoredCycle.SearchDefs

@[expose] public section

namespace AnchoredCycle.Search

variable {ι β γ : Type*} [DecidableEq β]

/-- `lem:choose` Enumeration fills exactly the free variables. -/
theorem chooseAny_spec (D : β → List γ) {s : List β} (h : s.Nodup) (x : β → γ)
    (k : (β → γ) → Bool) :
    chooseAny D s x k = true ↔
    ∃ y, (∀ p ∈ s, y p ∈ D p) ∧ (∀ p ∉ s, y p = x p) ∧ k y = true := by
  induction s generalizing x with
  | nil =>
    rw [chooseAny]
    refine ⟨fun hx => ⟨x, by simp, by simp, hx⟩, ?_⟩
    rintro ⟨y, _, hy, hk⟩
    rwa [← show y = x from funext fun p => hy p (by simp)]
  | cons p s ih =>
    rw [chooseAny, List.any_eq_true]
    obtain ⟨hp, hs⟩ := List.nodup_cons.mp h
    constructor
    · rintro ⟨a, ha, ht⟩
      obtain ⟨y, hy, he, hk⟩ := (ih hs _).mp ht
      refine ⟨y, ?_, ?_, hk⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · simpa [he u hp] using ha
        exact hy u hu
      · intro u hu
        have hn : u ≠ p ∧ u ∉ s := by simpa using hu
        rw [he u hn.2, Function.update_of_ne hn.1]
    · rintro ⟨y, hy, he, hk⟩
      refine ⟨y p, hy p (by simp), (ih hs _).mpr ⟨y, ?_, ?_, hk⟩⟩
      · exact fun u hu => hy u (by simp [hu])
      · intro u hu
        by_cases e : u = p
        · simp [e]
        · rw [Function.update_of_ne e, he u (by simp [e, hu])]

@[simp] theorem mem_free {p : β} {s : List β} {F : Finset β} :
    p ∈ freeVars s F ↔ p ∈ s ∧ p ∉ F := by simp [freeVars]

@[simp] theorem mem_shared {p : β} {s : ι → List β} {l r : Plan ι} {F : Finset β} :
    p ∈ shared s l r F ↔ p ∈ slots s l ∧ p ∈ slots s r ∧ p ∉ F := by
  simp [shared, and_assoc]

omit [DecidableEq β] in
@[simp] theorem mem_join {p : β} {s : ι → List β} {l r : Plan ι} :
    p ∈ slots s (.join l r) ↔ p ∈ slots s l ∨ p ∈ slots s r := by
  simp [slots, labels]

variable {s : ι → List β} {test : ι → (β → γ) → Bool} {D : β → List γ}
    {F : Finset β} {x y z : β → γ} {l r : Plan ι}

omit [DecidableEq β] in
theorem transfer (ht : Local s test) {t : Plan ι}
    (h : ∀ p ∈ slots s t, x p = y p) (hx : Meets test t x) : Meets test t y := by
  intro i hi
  rw [← ht i x y (fun p hp => h p (List.mem_flatMap.mpr ⟨i, hi, hp⟩))]
  exact hx i hi

theorem lift_allowed {a b : List β} (h : Allowed a D (b.toFinset ∪ F) z y)
    (hd : ∀ p ∈ b, z p ∈ D p) (he : ∀ p ∉ b, z p = x p)
    (hu : ∀ p ∈ b, p ∉ F) : Allowed a D F x y := by
  intro p hp
  specialize h p hp
  by_cases hb : p ∈ b
  · simp [hb] at h
    simpa [hu p hb, h] using hd p hb
  · simpa [hb, he p hb] using h

/-- `thm:join` Branching on shared variables gives exact simultaneous feasibility. -/
theorem solve_spec (ht : Local s test) (D : β → List γ) (t : Plan ι)
    (F : Finset β) (x : β → γ) :
    solve s test D t F x = true ↔
    ∃ y, Allowed (slots s t) D F x y ∧ Meets test t y := by
  induction t generalizing x F with
  | leaf i =>
    rw [solve, chooseAny_spec D (show (freeVars (s i) F).Nodup from List.nodup_dedup _)]
    simp only [slots, labels, List.flatMap_cons, List.flatMap_nil, List.append_nil, Meets,
      List.mem_singleton, forall_eq]
    constructor
    · rintro ⟨y, hd, he, hy⟩
      refine ⟨y, ?_, hy⟩
      intro p hp
      split
      · exact he p (by simp_all)
      · exact hd p (by simp_all)
    · rintro ⟨y, hd, hy⟩
      let z := fun p => if p ∈ s i then y p else x p
      refine ⟨z, ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨hp, hf⟩ := mem_free.mp hp
        simpa [z, hp, hf] using hd p hp
      · intro p hp
        by_cases h : p ∈ s i
        · have hf : p ∈ F := by simpa [h] using hp
          simpa [z, h, hf] using hd p h
        · simp [z, h]
      · rw [ht i z y (by intro p hp; simp [z, hp])]
        exact hy
  | join l r ihl ihr =>
    rw [solve, chooseAny_spec D (show (shared s l r F).Nodup from List.nodup_dedup _)]
    constructor
    · rintro ⟨z, hd, he, hz⟩
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hz
      obtain ⟨a, ha, hal⟩ := (ihl _ _).mp hl
      obtain ⟨b, hb, hbr⟩ := (ihr _ _).mp hr
      have hu : ∀ p ∈ shared s l r F, p ∉ F := fun _ h => (mem_shared.mp h).2.2
      have ha' := lift_allowed ha hd he hu
      have hb' := lift_allowed hb hd he hu
      let y := fun p => if p ∈ slots s l then a p else b p
      have yl : ∀ p ∈ slots s l, a p = y p := by intro p hp; simp [y, hp]
      have yr : ∀ p ∈ slots s r, b p = y p := by
        intro p hp
        by_cases h : p ∈ slots s l
        · have hm : p ∈ (shared s l r F).toFinset ∪ F := by
            by_cases hf : p ∈ F <;> simp [hp, h, hf]
          have aa := ha p h
          have bb := hb p hp
          rw [ite_eq_left hm] at aa bb
          simp [y, h, aa, bb]
        · simp [y, h]
      refine ⟨y, ?_, ?_⟩
      · intro p hp
        rcases mem_join.mp hp with h | h
        · rw [← yl p h]
          exact ha' p h
        · rw [← yr p h]
          exact hb' p h
      · intro i hi
        rcases List.mem_append.mp hi with h | h
        · exact transfer ht yl hal i h
        · exact transfer ht yr hbr i h
    · rintro ⟨y, hy, hm⟩
      let c := shared s l r F
      let z := fun p => if p ∈ c then y p else x p
      have hy' (a : List β) (h : ∀ p ∈ a, p ∈ slots s (.join l r)) :
          Allowed a D (c.toFinset ∪ F) z y := by
        intro p hp
        have hh := hy p (h p hp)
        by_cases hc : p ∈ c
        · simp [z, hc]
        · simpa [z, hc] using hh
      refine ⟨z, ?_, ?_, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
      · intro p hp
        have h := mem_shared.mp hp
        simpa [z, show p ∈ c from hp, h.2.2] using hy p (mem_join.mpr (Or.inl h.1))
      · intro p hp
        simp [z, show p ∉ c from hp]
      · exact (ihl _ _).mpr ⟨y, hy' _ (fun _ h => mem_join.mpr (.inl h)),
          fun i h => hm i (List.mem_append.mpr (.inl h))⟩
      · exact (ihr _ _).mpr ⟨y, hy' _ (fun _ h => mem_join.mpr (.inr h)),
          fun i h => hm i (List.mem_append.mpr (.inr h))⟩

/-- `thm:join` Only fixed values inside the subtree affect its result. -/
theorem cache_key (ht : Local s test) (D : β → List γ) (t : Plan ι)
    (F : Finset β) (x y : β → γ)
    (he : ∀ p ∈ slots s t, p ∈ F → x p = y p) :
    solve s test D t F x = solve s test D t F y := by
  apply Bool.eq_iff_iff.mpr
  rw [solve_spec ht, solve_spec ht]
  apply exists_congr
  intro a
  apply and_congr_left'
  unfold Allowed
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  by_cases hf : p ∈ F
  · simp [hf, he p hp hf]
  · simp [hf]

end AnchoredCycle.Search
