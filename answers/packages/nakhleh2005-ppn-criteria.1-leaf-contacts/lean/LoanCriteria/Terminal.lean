module

public import LoanCriteria.Defs

@[expose] public section

namespace LoanCriteria

open Relation

private def reaches {L : Type*} (R : L → L → Prop) (root : L → Prop) : ℕ → L → Prop
  | 0, x => root x
  | n + 1, x => ∃ y, R x y ∧ reaches R root n y

private theorem forest {L : Type*} (R : L → L → Prop) (root : L → Prop)
    (reach : ∀ x, ∃ y, root y ∧ ReflTransGen R x y) :
    ∃ f : L → Option L, (∀ x, f x = none ↔ root x) ∧
      (∀ x y, f x = some y → R x y) ∧
      ∀ x, ∃ y, f y = none ∧ ReflTransGen (fun a b => f a = some b) x y := by
  classical
  have paths (x : L) : ∃ n, reaches R root n x := by
    obtain ⟨y,ry,p⟩ := reach x
    induction p using ReflTransGen.head_induction_on with
    | refl => exact ⟨0,ry⟩
    | head e _ ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+1,_,e,h⟩
  let d := fun x => Nat.find (paths x)
  have step (x : L) (h : ¬ root x) : ∃ y, R x y ∧ d y < d x := by
    have a : reaches R root (d x) x := Nat.find_spec (paths x)
    cases he : d x with
    | zero => rw [he] at a; exact (h a).elim
    | succ n =>
      rw [he] at a
      obtain ⟨y,e,p⟩ := a
      exact ⟨y,e,Nat.lt_succ_of_le (Nat.find_min' (paths y) p)⟩
  let f := fun x => if h : root x then none else some (step x h).choose
  have zero (x) : f x = none ↔ root x := by simp [f]
  have good (x y) (h : f x = some y) : R x y ∧ d y < d x := by
    unfold f at h
    split at h
    · contradiction
    · rename_i hx
      have e := Option.some.inj h
      subst y
      exact (step x hx).choose_spec
  refine ⟨f,zero,fun x y e => (good x y e).1,?_⟩
  intro x
  induction x using (measure d).wf.induction with
  | h x ih =>
    cases e : f x with
    | none => exact ⟨x,e,.refl⟩
    | some y =>
      obtain ⟨z,hz,p⟩ := ih y (good _ _ e).2
      exact ⟨z,hz,.head e p⟩

private theorem root_count {L V S : Type*} [Fintype L] [Fintype S]
    (adj : V → V → Prop) (contacts : L → L → Prop)
    (parent : L → V) (tip : L → S) (observed : Function.Surjective tip)
    (color : V → S) (f : L → Option L) (hist : TerminalHistory adj contacts parent tip color f) :
    predictedLoans parent tip color ≤ loanCount f ∧
      ((∀ x, color (parent x) = tip x → f x = none) →
        loanCount f ≤ predictedLoans parent tip color) := by
  classical
  let M := Finset.univ.filter fun x => color (parent x) ≠ tip x
  let D := Finset.univ.filter fun s => ∀ v, color v ≠ s
  let A := M.filter fun x => f x = none
  let B := M.filter fun x => f x ≠ none
  let C := Finset.univ.filter fun x => (f x).isSome = true
  obtain ⟨_,_,_,matchRoot,unique⟩ := hist
  have absent (x) (hx : x ∈ A) : ∀ v, color v ≠ tip x := by
    obtain ⟨hm,hf⟩ := Finset.mem_filter.mp hx
    exact fun v e => (Finset.mem_filter.mp hm).2 (matchRoot x hf ⟨v,e⟩)
  have im : A.image tip = D := by
    ext s
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,absent x hx⟩
    · intro h
      have hs := (Finset.mem_filter.mp h).2
      obtain ⟨x,⟨e,hx⟩,_⟩ := unique s (observed s) hs
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun g => hs _ (g.trans e)⟩,hx⟩,e⟩
  have card : D.card = A.card := by
    rw [←im]
    apply Finset.card_image_of_injOn
    intro x hx y hy e
    exact (unique (tip x) (observed _) (absent x hx)).unique
      ⟨rfl,(Finset.mem_filter.mp hx).2⟩ ⟨e.symm,(Finset.mem_filter.mp hy).2⟩
  have sum : A.card + B.card = M.card :=
    Finset.card_filter_add_card_filter_not (fun x => f x = none)
  change M.card - D.card ≤ C.card ∧ (_ → C.card ≤ M.card - D.card)
  rw [card,←sum,Nat.add_sub_cancel_left]
  constructor
  · apply Finset.card_le_card
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    cases e : f x with
    | none => exact (h e).elim
    | some y => simp [C,e]
  · intro keep
    apply Finset.card_le_card
    intro x hx
    have h : f x ≠ none := by
      intro e
      simp [C,e] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun e => h (keep _ e)⟩,h⟩

theorem colored_history_minimum {L V S : Type*} [Fintype L] [Fintype S]
    (adj : V → V → Prop) (contacts : L → L → Prop)
    (symmetric : ∀ ⦃x y⦄, contacts x y → contacts y x) (parent : L → V) (tip : L → S)
    (observed : Function.Surjective tip) (color : V → S) (budget : ℕ) :
    (∃ loanParent, TerminalHistory adj contacts parent tip color loanParent ∧
      loanCount loanParent ≤ budget) ↔
    ComponentConditions adj contacts parent tip color ∧
      predictedLoans parent tip color ≤ budget := by
  classical
  let R := fun x y => contacts x y ∧ tip x = tip y
  constructor
  · rintro ⟨f,hist,len⟩
    have bound := root_count adj contacts parent tip observed color f hist
    obtain ⟨inside,valid,ends,matched,founder⟩ := hist
    have path (x) : ∃ y, f y = none ∧ tip x = tip y ∧ ReflTransGen R x y := by
      obtain ⟨y,hy,h⟩ := ends x
      refine ⟨y,hy,?_⟩
      clear hy
      induction h with
      | refl => exact ⟨rfl,.refl⟩
      | tail _ edge ih =>
        have e := valid _ _ edge
        exact ⟨ih.1.trans e.2,ih.2.tail e⟩
    refine ⟨⟨inside,?_,?_⟩,bound.1.trans len⟩
    · intro x active
      obtain ⟨y,hy,e,p⟩ := path x
      exact ⟨y,matched _ hy (e ▸ active),p⟩
    · intro x y eq off
      obtain ⟨a,ha,xa,p⟩ := path x
      obtain ⟨b,hb,yb,q⟩ := path y
      have ab := (founder (tip x) (observed _) off).unique
        (y₁ := a) (y₂ := b) ⟨xa.symm,ha⟩ ⟨(eq.trans yb).symm,hb⟩
      subst b
      apply p.trans
      clear p xa ha yb hb
      induction q with
      | refl => exact .refl
      | tail _ e ih => exact .head ⟨symmetric e.1,e.2.symm⟩ ih
  · rintro ⟨⟨inside,active,off⟩,len⟩
    choose rep hrep using (show Function.Surjective tip from observed)
    let root := fun x => color (parent x) = tip x ∨
      ((∀ v, color v ≠ tip x) ∧ rep (tip x) = x)
    have paths (x) : ∃ y, root y ∧ ReflTransGen R x y := by
      by_cases h : ∃ v, color v = tip x
      · obtain ⟨y,m,p⟩ := active x h
        exact ⟨y,.inl m,p⟩
      · push Not at h
        exact ⟨rep (tip x),.inr (by rw [hrep]; exact ⟨h,rfl⟩),
          off _ _ (hrep _).symm h⟩
    obtain ⟨f,zero,valid,ends⟩ := forest R root paths
    have hist : TerminalHistory adj contacts parent tip color f := by
      refine ⟨inside,valid,ends,?_,?_⟩
      · rintro x hx ⟨v,hv⟩
        exact (zero x |>.mp hx).resolve_right (fun h => h.1 v hv)
      · intro s _ absent
        refine ⟨rep s,⟨hrep s,(zero _).mpr (.inr (by rw [hrep];exact ⟨absent,rfl⟩))⟩,?_⟩
        rintro y ⟨e,h⟩
        have hh := (zero y).mp h
        unfold root at hh
        rw [e] at hh
        exact (hh.resolve_left (absent _)).2.symm
    exact ⟨f,hist,((root_count adj contacts parent tip observed color f hist).2
      (fun x e => (zero x).mpr (.inl e))).trans len⟩

private def interval {k : ℕ} (c : Fin k → Bool) : Prop :=
  ∀ i j l, i < j → j < l → c i = c l → c i = c j

private def small {n k : ℕ} (p : Fin n → Fin k) (t : Fin n → Bool)
    (c : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun x => c (p x) ≠ t x).card -
    (Finset.univ.filter fun s => ∀ v, c v ≠ s).card

private def possible {n k : ℕ} (p : Fin n → Fin k) (t : Fin n → Bool)
    (label : Fin n → ℕ) (c : Fin k → Bool) : Prop :=
  interval c ∧
    (∀ x, (∃ v, c v = t x) → ∃ y, c (p y) = t y ∧ t x = t y ∧ label x = label y) ∧
    (∀ x y, t x = t y → (∀ v, c v ≠ t x) → label x = label y)


private theorem path_interval {k : ℕ} (c : Fin k → Bool)
    (connected : InteriorConnected pathAdj c) : interval c := by
  intro i j l ij jl same
  by_contra bad
  have walks (x) (p : ReflTransGen (fun a b => pathAdj a b ∧ c a = c b) i x) :
      x < j ∧ c i = c x := by
    induction p with
    | refl => exact ⟨ij,rfl⟩
    | @tail a b _ e ih =>
      have h := ih.2.trans e.2
      have ne : b ≠ j := fun eq => bad (eq ▸ h)
      have step := e.1
      unfold pathAdj at step
      exact ⟨by omega,h⟩
  exact (not_lt.mpr jl.le) (walks l (connected _ _ same)).1

/-- If no contact crosses the indicated parts, every monochromatic
contact path preserves the part label. -/
private theorem certificate {n k : ℕ} (p : Fin n → Fin k) (t : Fin n → Bool)
    {A : Finset (Fin n × Fin n)} {c : Fin k → Bool} {f : Fin n → Option (Fin n)}
    (sorted : sortedEdges A) (seen : Function.Surjective t)
    (hist : TerminalHistory pathAdj (allowedBy A) p t c f)
    (label : Fin n → ℕ) (B : Finset (Fin n × Fin n)) (d : ℕ)
    (boundary : ∀ i j, i < j → t i = t j → label i ≠ label j → (i,j) ∈ B)
    (lower : ∀ u, possible p t label u → d ≤ small p t u) :
    (∃ e ∈ B, e ∈ A) ∨ d ≤ loanCount f := by
  classical
  by_cases found : ∃ e ∈ B, e ∈ A
  · exact .inl found
  right
  have symm : ∀ ⦃x y⦄, allowedBy A x y → allowedBy A y x := fun _ _ h => Or.symm h
  have C := ((colored_history_minimum pathAdj (allowedBy A) symm p t seen c
    (loanCount f)).mp ⟨f,hist,le_rfl⟩)
  have same (x y) (walk : ReflTransGen (fun a b => allowedBy A a b ∧ t a = t b) x y) :
      t x = t y ∧ label x = label y := by
    induction walk with
    | refl => exact ⟨rfl,rfl⟩
    | @tail a b _ e ih =>
      refine ⟨ih.1.trans e.2, ih.2.trans ?_⟩
      by_contra bad
      rcases e.1 with h|h
      · exact found ⟨_,boundary a b (sorted _ h) e.2 bad,h⟩
      · exact found ⟨_,boundary b a (sorted _ h) e.2.symm (Ne.symm bad),h⟩
  have count : small p t c = predictedLoans p t c := by
    unfold small predictedLoans
    congr 2 <;> ext x <;> simp
  rw [←count] at C
  refine le_trans (lower c ⟨path_interval c C.1.1,?_,?_⟩) C.2
  · intro x active
    obtain ⟨y,matchY,p⟩ := C.1.2.1 x active
    exact ⟨y,matchY,same _ _ p⟩
  · exact fun x y e off => (same x y (C.1.2.2 x y e off)).2

private theorem count_le {n : ℕ} (f : Fin n → Option (Fin n)) : loanCount f ≤ n := by
  unfold loanCount
  exact (Finset.card_filter_le _ _).trans (by simp)


private theorem five_necessary_0 {A : Finset (Fin 5 × Fin 5)} {c : Fin 3 → Bool}
    {f : Fin 5 → Option (Fin 5)} (sorted : sortedEdges A)
    (hist : TerminalHistory pathAdj (allowedBy A) fiveParents (fiveCharacters 0) c f) :
    (1 ≤ loanCount f) ∧
    ((1,3) ∈ A ∨ 2 ≤ loanCount f) ∧
    ((0,4) ∈ A ∨ (1,3) ∈ A ∨ (2,4) ∈ A) ∧
    ((0,2) ∈ A ∨ (1,3) ∈ A ∨ (2,4) ∈ A) ∧
    ((0,2) ∈ A ∨ (0,4) ∈ A ∨ (1,3) ∈ A) := by
  have seen : Function.Surjective (fiveCharacters 0) := by unfold Function.Surjective; decide +kernel
  have h1 : 1 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![0,1,0,1,0]
      ∅ 1 (by decide +kernel) (by unfold possible interval; decide +kernel)
    simpa using h
  have h2 : (1,3) ∈ A ∨ 2 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![0,1,0,3,0]
      {(1,3)} 2 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr h
  have h3 : (0,4) ∈ A ∨ (1,3) ∈ A ∨ (2,4) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,0,3,4]
      {(0,4),(1,3),(2,4)} 6 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h4 : (0,2) ∈ A ∨ (1,3) ∈ A ∨ (2,4) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,2,3,0]
      {(0,2),(1,3),(2,4)} 6 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h5 : (0,2) ∈ A ∨ (0,4) ∈ A ∨ (1,3) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,2,3,2]
      {(0,2),(0,4),(1,3)} 6 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  exact ⟨h1,h2,h3,h4,h5⟩

private theorem five_necessary_1 {A : Finset (Fin 5 × Fin 5)} {c : Fin 3 → Bool}
    {f : Fin 5 → Option (Fin 5)} (sorted : sortedEdges A)
    (hist : TerminalHistory pathAdj (allowedBy A) fiveParents (fiveCharacters 1) c f) :
    (1 ≤ loanCount f) ∧
    ((0,4) ∈ A ∨ 2 ≤ loanCount f) ∧
    ((0,4) ∈ A ∨ (1,3) ∈ A ∨ (2,3) ∈ A) ∧
    ((0,4) ∈ A ∨ (1,2) ∈ A ∨ (2,3) ∈ A) ∧
    ((0,4) ∈ A ∨ (1,2) ∈ A ∨ (1,3) ∈ A) := by
  have seen : Function.Surjective (fiveCharacters 1) := by unfold Function.Surjective; decide +kernel
  have h1 : 1 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![0,1,1,1,0]
      ∅ 1 (by decide +kernel) (by unfold possible interval; decide +kernel)
    simpa using h
  have h2 : (0,4) ∈ A ∨ 2 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![0,1,1,1,4]
      {(0,4)} 2 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr h
  have h3 : (0,4) ∈ A ∨ (1,3) ∈ A ∨ (2,3) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,1,3,4]
      {(0,4),(1,3),(2,3)} 6 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h4 : (0,4) ∈ A ∨ (1,2) ∈ A ∨ (2,3) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,2,1,4]
      {(0,4),(1,2),(2,3)} 6 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h5 : (0,4) ∈ A ∨ (1,2) ∈ A ∨ (1,3) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,2,2,4]
      {(0,4),(1,2),(1,3)} 6 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  exact ⟨h1,h2,h3,h4,h5⟩

private theorem five_necessary_2 {A : Finset (Fin 5 × Fin 5)} {c : Fin 3 → Bool}
    {f : Fin 5 → Option (Fin 5)} (sorted : sortedEdges A)
    (hist : TerminalHistory pathAdj (allowedBy A) fiveParents (fiveCharacters 2) c f) :
    (1 ≤ loanCount f) ∧
    ((1,4) ∈ A ∨ 2 ≤ loanCount f) ∧
    ((0,3) ∈ A ∨ (1,4) ∈ A ∨ (2,3) ∈ A) ∧
    ((0,2) ∈ A ∨ (1,4) ∈ A ∨ (2,3) ∈ A) ∧
    ((0,2) ∈ A ∨ (0,3) ∈ A ∨ (1,4) ∈ A) := by
  have seen : Function.Surjective (fiveCharacters 2) := by unfold Function.Surjective; decide +kernel
  have h1 : 1 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![0,1,0,0,1]
      ∅ 1 (by decide +kernel) (by unfold possible interval; decide +kernel)
    simpa using h
  have h2 : (1,4) ∈ A ∨ 2 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![0,1,0,0,4]
      {(1,4)} 2 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr h
  have h3 : (0,3) ∈ A ∨ (1,4) ∈ A ∨ (2,3) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,0,3,4]
      {(0,3),(1,4),(2,3)} 6 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h4 : (0,2) ∈ A ∨ (1,4) ∈ A ∨ (2,3) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,2,0,4]
      {(0,2),(1,4),(2,3)} 6 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h5 : (0,2) ∈ A ∨ (0,3) ∈ A ∨ (1,4) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,2,2,4]
      {(0,2),(0,3),(1,4)} 6 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  exact ⟨h1,h2,h3,h4,h5⟩

private theorem five_necessary_3 {A : Finset (Fin 5 × Fin 5)} {c : Fin 3 → Bool}
    {f : Fin 5 → Option (Fin 5)} (sorted : sortedEdges A)
    (hist : TerminalHistory pathAdj (allowedBy A) fiveParents (fiveCharacters 3) c f) :
    (1 ≤ loanCount f) ∧
    ((0,3) ∈ A ∨ 2 ≤ loanCount f) ∧
    ((0,3) ∈ A ∨ (1,4) ∈ A ∨ (2,4) ∈ A) ∧
    ((0,3) ∈ A ∨ (1,2) ∈ A ∨ (2,4) ∈ A) ∧
    ((0,3) ∈ A ∨ (1,2) ∈ A ∨ (1,4) ∈ A) := by
  have seen : Function.Surjective (fiveCharacters 3) := by unfold Function.Surjective; decide +kernel
  have h1 : 1 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![0,1,1,0,1]
      ∅ 1 (by decide +kernel) (by unfold possible interval; decide +kernel)
    simpa using h
  have h2 : (0,3) ∈ A ∨ 2 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![0,1,1,3,1]
      {(0,3)} 2 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr h
  have h3 : (0,3) ∈ A ∨ (1,4) ∈ A ∨ (2,4) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,1,3,4]
      {(0,3),(1,4),(2,4)} 6 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h4 : (0,3) ∈ A ∨ (1,2) ∈ A ∨ (2,4) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,2,3,1]
      {(0,3),(1,2),(2,4)} 6 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h5 : (0,3) ∈ A ∨ (1,2) ∈ A ∨ (1,4) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,2,3,2]
      {(0,3),(1,2),(1,4)} 6 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  exact ⟨h1,h2,h3,h4,h5⟩

private theorem six_necessary_0 {A : Finset (Fin 6 × Fin 6)} {c : Fin 4 → Bool}
    {f : Fin 6 → Option (Fin 6)} (sorted : sortedEdges A)
    (hist : TerminalHistory pathAdj (allowedBy A) sixParents (sixCharacters 0) c f) :
    (1 ≤ loanCount f) ∧
    ((0,4) ∈ A ∨ (0,5) ∈ A ∨ 2 ≤ loanCount f) ∧
    ((0,4) ∈ A ∨ (0,5) ∈ A ∨ (1,3) ∈ A ∨ (2,3) ∈ A) ∧
    ((0,4) ∈ A ∨ (0,5) ∈ A ∨ (1,2) ∈ A ∨ (2,3) ∈ A) ∧
    ((0,4) ∈ A ∨ (0,5) ∈ A ∨ (1,2) ∈ A ∨ (1,3) ∈ A) := by
  have seen : Function.Surjective (sixCharacters 0) := by unfold Function.Surjective; decide +kernel
  have h1 : 1 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![0,1,1,1,0,0]
      ∅ 1 (by decide +kernel) (by unfold possible interval; decide +kernel)
    simpa using h
  have h2 : (0,4) ∈ A ∨ (0,5) ∈ A ∨ 2 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![0,1,1,1,4,4]
      {(0,4),(0,5)} 2 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simp at h
      tauto
    · tauto
  have h3 : (0,4) ∈ A ∨ (0,5) ∈ A ∨ (1,3) ∈ A ∨ (2,3) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,1,3,4,4]
      {(0,4),(0,5),(1,3),(2,3)} 7 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h4 : (0,4) ∈ A ∨ (0,5) ∈ A ∨ (1,2) ∈ A ∨ (2,3) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,2,1,4,4]
      {(0,4),(0,5),(1,2),(2,3)} 7 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h5 : (0,4) ∈ A ∨ (0,5) ∈ A ∨ (1,2) ∈ A ∨ (1,3) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,2,2,4,4]
      {(0,4),(0,5),(1,2),(1,3)} 7 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  exact ⟨h1,h2,h3,h4,h5⟩

private theorem six_necessary_1 {A : Finset (Fin 6 × Fin 6)} {c : Fin 4 → Bool}
    {f : Fin 6 → Option (Fin 6)} (sorted : sortedEdges A)
    (hist : TerminalHistory pathAdj (allowedBy A) sixParents (sixCharacters 1) c f) :
    (1 ≤ loanCount f) ∧
    ((2,5) ∈ A ∨ 2 ≤ loanCount f) ∧
    ((0,3) ∈ A ∨ (0,4) ∈ A ∨ (1,3) ∈ A ∨ (1,4) ∈ A ∨ (2,5) ∈ A) ∧
    ((0,4) ∈ A ∨ (1,4) ∈ A ∨ (2,5) ∈ A ∨ (3,4) ∈ A) ∧
    ((0,3) ∈ A ∨ (1,3) ∈ A ∨ (2,5) ∈ A ∨ (3,4) ∈ A) := by
  have seen : Function.Surjective (sixCharacters 1) := by unfold Function.Surjective; decide +kernel
  have h1 : 1 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![3,3,2,3,3,2]
      ∅ 1 (by decide +kernel) (by unfold possible interval; decide +kernel)
    simpa using h
  have h2 : (2,5) ∈ A ∨ 2 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![3,3,2,3,3,5]
      {(2,5)} 2 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr h
  have h3 : (0,3) ∈ A ∨ (0,4) ∈ A ∨ (1,3) ∈ A ∨ (1,4) ∈ A ∨ (2,5) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,0,2,3,3,5]
      {(0,3),(0,4),(1,3),(1,4),(2,5)} 7 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h4 : (0,4) ∈ A ∨ (1,4) ∈ A ∨ (2,5) ∈ A ∨ (3,4) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,0,2,0,4,5]
      {(0,4),(1,4),(2,5),(3,4)} 7 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h5 : (0,3) ∈ A ∨ (1,3) ∈ A ∨ (2,5) ∈ A ∨ (3,4) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,0,2,3,0,5]
      {(0,3),(1,3),(2,5),(3,4)} 7 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  exact ⟨h1,h2,h3,h4,h5⟩

private theorem six_necessary_2 {A : Finset (Fin 6 × Fin 6)} {c : Fin 4 → Bool}
    {f : Fin 6 → Option (Fin 6)} (sorted : sortedEdges A)
    (hist : TerminalHistory pathAdj (allowedBy A) sixParents (sixCharacters 2) c f) :
    (1 ≤ loanCount f) ∧
    ((0,3) ∈ A ∨ 2 ≤ loanCount f) ∧
    ((0,3) ∈ A ∨ (1,4) ∈ A ∨ (1,5) ∈ A ∨ (2,4) ∈ A ∨ (2,5) ∈ A) ∧
    ((0,3) ∈ A ∨ (1,2) ∈ A ∨ (2,4) ∈ A ∨ (2,5) ∈ A) ∧
    ((0,3) ∈ A ∨ (1,2) ∈ A ∨ (1,4) ∈ A ∨ (1,5) ∈ A) := by
  have seen : Function.Surjective (sixCharacters 2) := by unfold Function.Surjective; decide +kernel
  have h1 : 1 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![0,1,1,0,1,1]
      ∅ 1 (by decide +kernel) (by unfold possible interval; decide +kernel)
    simpa using h
  have h2 : (0,3) ∈ A ∨ 2 ≤ loanCount f := by
    have h := certificate _ _ sorted seen hist ![0,1,1,3,1,1]
      {(0,3)} 2 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr h
  have h3 : (0,3) ∈ A ∨ (1,4) ∈ A ∨ (1,5) ∈ A ∨ (2,4) ∈ A ∨ (2,5) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,1,3,4,4]
      {(0,3),(1,4),(1,5),(2,4),(2,5)} 7 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h4 : (0,3) ∈ A ∨ (1,2) ∈ A ∨ (2,4) ∈ A ∨ (2,5) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,2,3,1,1]
      {(0,3),(1,2),(2,4),(2,5)} 7 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  have h5 : (0,3) ∈ A ∨ (1,2) ∈ A ∨ (1,4) ∈ A ∨ (1,5) ∈ A := by
    have h := certificate _ _ sorted seen hist ![0,1,2,3,2,2]
      {(0,3),(1,2),(1,4),(1,5)} 7 (by decide +kernel) (by unfold possible interval; decide +kernel)
    rcases h with h | h
    · simpa [Finset.exists_mem_insert] using h
    · have := count_le f
      omega
  exact ⟨h1,h2,h3,h4,h5⟩

private theorem five_lower (A : Finset (Fin 5 × Fin 5)) (sorted : sortedEdges A)
    (bound : A.card ≤ 3) (budget : ℕ) (fits : fitsUnder fiveParents fiveCharacters A budget) :
    A.card = 3 ∧ 6 ≤ budget := by
  obtain ⟨c,f,hist,total⟩ := fits
  obtain ⟨h01,h02,h03,h04,h05⟩ := five_necessary_0 sorted (hist 0)
  obtain ⟨h11,h12,h13,h14,h15⟩ := five_necessary_1 sorted (hist 1)
  obtain ⟨h21,h22,h23,h24,h25⟩ := five_necessary_2 sorted (hist 2)
  obtain ⟨h31,h32,h33,h34,h35⟩ := five_necessary_3 sorted (hist 3)
  have options : A = {(0,2),(0,3),(0,4)} ∨
      A = {(0,3),(1,3),(2,3)} ∨
      A = {(0,4),(1,4),(2,4)} ∨
      A = {(1,2),(1,3),(1,4)} := by
    rcases h03 with e0 | e0 | e0
    · rcases h04 with e1 | e1 | e1
      · rcases h23 with e2 | e2 | e2
        · have sub : {(0,4),(0,2),(0,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          decide +kernel
        · have sub : {(0,4),(0,2),(1,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h34
          decide +kernel
        · have sub : {(0,4),(0,2),(2,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h33
          decide +kernel
      · rcases h23 with e2 | e2 | e2
        · have sub : {(0,4),(1,3),(0,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h24
          decide +kernel
        · have sub : {(0,4),(1,3),(1,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h34
          decide +kernel
        · have sub : {(0,4),(1,3),(2,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h25
          decide +kernel
      · rcases h23 with e2 | e2 | e2
        · have sub : {(0,4),(2,4),(0,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h24
          decide +kernel
        · have sub : {(0,4),(2,4),(1,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          decide +kernel
        · have sub : {(0,4),(2,4),(2,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h25
          decide +kernel
    · rcases h14 with e1 | e1 | e1
      · rcases h23 with e2 | e2 | e2
        · have sub : {(1,3),(0,4),(0,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h24
          decide +kernel
        · have sub : {(1,3),(0,4),(1,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h34
          decide +kernel
        · have sub : {(1,3),(0,4),(2,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h25
          decide +kernel
      · rcases h23 with e2 | e2 | e2
        · have sub : {(1,3),(1,2),(0,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h24
          decide +kernel
        · have sub : {(1,3),(1,2),(1,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          decide +kernel
        · have sub : {(1,3),(1,2),(2,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h25
          decide +kernel
      · rcases h25 with e2 | e2 | e2
        · have sub : {(1,3),(2,3),(0,2)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h33
          decide +kernel
        · have sub : {(1,3),(2,3),(0,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          decide +kernel
        · have sub : {(1,3),(2,3),(1,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h34
          decide +kernel
    · rcases h05 with e1 | e1 | e1
      · rcases h13 with e2 | e2 | e2
        · have sub : {(2,4),(0,2),(0,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h23
          decide +kernel
        · have sub : {(2,4),(0,2),(1,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h14
          decide +kernel
        · have sub : {(2,4),(0,2),(2,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h15
          decide +kernel
      · rcases h23 with e2 | e2 | e2
        · have sub : {(2,4),(0,4),(0,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h24
          decide +kernel
        · have sub : {(2,4),(0,4),(1,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          decide +kernel
        · have sub : {(2,4),(0,4),(2,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h25
          decide +kernel
      · rcases h14 with e2 | e2 | e2
        · have sub : {(2,4),(1,3),(0,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h23
          decide +kernel
        · have sub : {(2,4),(1,3),(1,2)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h23
          decide +kernel
        · have sub : {(2,4),(1,3),(2,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1,e2]
          have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
          subst A
          revert h25
          decide +kernel
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at total
  change loanCount (f 0) + (loanCount (f 1) + (loanCount (f 2) + (loanCount (f 3) + 0))) ≤ budget at total
  rcases options with rfl | rfl | rfl | rfl
  · refine ⟨by decide,?_⟩
    have h02 := h02.resolve_left (by decide)
    have h22 := h22.resolve_left (by decide)
    omega
  · refine ⟨by decide,?_⟩
    have h12 := h12.resolve_left (by decide)
    have h22 := h22.resolve_left (by decide)
    omega
  · refine ⟨by decide,?_⟩
    have h02 := h02.resolve_left (by decide)
    have h32 := h32.resolve_left (by decide)
    omega
  · refine ⟨by decide,?_⟩
    have h12 := h12.resolve_left (by decide)
    have h32 := h32.resolve_left (by decide)
    omega

private theorem six_lower (A : Finset (Fin 6 × Fin 6)) (sorted : sortedEdges A)
    (bound : A.card ≤ 2) (budget : ℕ) (fits : fitsUnder sixParents sixCharacters A budget) :
    A = {(0,3),(0,4)} ∧ 4 ≤ budget := by
  obtain ⟨c,f,hist,total⟩ := fits
  obtain ⟨h01,h02,h03,h04,h05⟩ := six_necessary_0 sorted (hist 0)
  obtain ⟨h11,h12,h13,h14,h15⟩ := six_necessary_1 sorted (hist 1)
  obtain ⟨h21,h22,h23,h24,h25⟩ := six_necessary_2 sorted (hist 2)
  have options : A = {(0,3),(0,4)} := by
    rcases h03 with e0 | e0 | e0 | e0
    · rcases h15 with e1 | e1 | e1 | e1
      · have sub : {(0,4),(0,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        decide +kernel
      · have sub : {(0,4),(1,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h23
        decide +kernel
      · have sub : {(0,4),(2,5)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h25
        decide +kernel
      · have sub : {(0,4),(3,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h23
        decide +kernel
    · rcases h14 with e1 | e1 | e1 | e1
      · have sub : {(0,5),(0,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h15
        decide +kernel
      · have sub : {(0,5),(1,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h15
        decide +kernel
      · have sub : {(0,5),(2,5)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h25
        decide +kernel
      · have sub : {(0,5),(3,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h13
        decide +kernel
    · rcases h04 with e1 | e1 | e1 | e1
      · have sub : {(1,3),(0,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h23
        decide +kernel
      · have sub : {(1,3),(0,5)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h14
        decide +kernel
      · have sub : {(1,3),(1,2)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h14
        decide +kernel
      · have sub : {(1,3),(2,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h14
        decide +kernel
    · rcases h05 with e1 | e1 | e1 | e1
      · have sub : {(2,3),(0,4)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h15
        decide +kernel
      · have sub : {(2,3),(0,5)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h13
        decide +kernel
      · have sub : {(2,3),(1,2)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h13
        decide +kernel
      · have sub : {(2,3),(1,3)} ⊆ A := by simp [Finset.insert_subset_iff,e0,e1]
        have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (by decide))
        subst A
        revert h14
        decide +kernel
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at total
  change loanCount (f 0) + (loanCount (f 1) + (loanCount (f 2) + 0)) ≤ budget at total
  rcases options with rfl
  · refine ⟨by decide,?_⟩
    have h12 := h12.resolve_left (by decide)
    omega

private theorem short_history {n k : ℕ} (p : Fin n → Fin k) (t : Fin n → Bool)
    (A : Finset (Fin n × Fin n)) (c : Fin k → Bool) (f : Fin n → Option (Fin n))
    (paths : ∀ x y, c x = c y → ∃ i j, c x = c i ∧ c i = c j ∧
      (x = i ∨ pathAdj x i) ∧ (i = j ∨ pathAdj i j) ∧ (j = y ∨ pathAdj j y))
    (valid : ∀ x y, f x = some y → allowedBy A x y ∧ t x = t y)
    (depth : ∀ x, f x = none ∨ ∃ y, f x = some y ∧ f y = none)
    (keep : ∀ x, f x = none → (∃ v, c v = t x) → c (p x) = t x)
    (one : ∀ s, (∃ x, t x = s) → (∀ v, c v ≠ s) → ∃! x, t x = s ∧ f x = none) :
    TerminalHistory pathAdj (allowedBy A) p t c f := by
  refine ⟨?_,valid,?_,keep,one⟩
  · have step (x y) (eq : c x = c y) (h : x = y ∨ pathAdj x y) :
        ReflTransGen (fun a b => pathAdj a b ∧ c a = c b) x y := by
      rcases h with rfl | adj
      · exact .refl
      exact .single ⟨adj,eq⟩
    intro x y eq
    obtain ⟨i,j,e,g,o,u,v⟩ := paths x y eq
    exact (step _ _ e o).trans ((step _ _ g u).trans (step _ _ ((e.trans g).symm.trans eq) v))
  · intro x
    rcases depth x with h|⟨y,e,h⟩
    · exact ⟨x,h,.refl⟩
    · exact ⟨y,h,.single e⟩

private theorem five_witness_3 :
    fitsUnder fiveParents fiveCharacters {(0,2),(0,3),(0,4)} 6 := by
  refine ⟨![![true,true,true],![true,true,true],![true,true,true],![true,true,true]],
    ![![none,none,some 0,none,some 0],![none,none,none,none,some 0],![none,none,some 0,some 0,none],![none,none,none,some 0,none]],?_,by decide +kernel⟩
  intro q
  fin_cases q <;> apply short_history <;>
    simp only [pathAdj,allowedBy,ExistsUnique] <;> decide +kernel

private theorem five_witness_4 :
    fitsUnder fiveParents fiveCharacters {(0,3),(0,4),(1,3),(1,4)} 4 := by
  refine ⟨![![false,false,false],![true,true,true],![false,false,false],![true,true,true]],
    ![![none,none,none,some 1,none],![none,none,none,none,some 0],![none,none,none,none,some 1],![none,none,none,some 0,none]],?_,by decide +kernel⟩
  intro q
  fin_cases q <;> apply short_history <;>
    simp only [pathAdj,allowedBy,ExistsUnique] <;> decide +kernel

private theorem six_witness_2 :
    fitsUnder sixParents sixCharacters {(0,3),(0,4)} 4 := by
  refine ⟨![![true,true,true,false],![false,true,true,true],![true,true,true,true]],
    ![![some 4,none,none,none,none,none],![none,none,none,some 0,some 0,none],![none,none,none,some 0,none,none]],?_,by decide +kernel⟩
  intro q
  fin_cases q <;> apply short_history <;>
    simp only [pathAdj,allowedBy,ExistsUnique] <;> decide +kernel

private theorem six_witness_3 :
    fitsUnder sixParents sixCharacters {(0,3),(0,4),(2,5)} 3 := by
  refine ⟨![![true,true,true,false],![false,false,false,false],![true,true,true,true]],
    ![![some 4,none,none,none,none,none],![none,none,none,none,none,some 2],![none,none,none,some 0,none,none]],?_,by decide +kernel⟩
  intro q
  fin_cases q <;> apply short_history <;>
    simp only [pathAdj,allowedBy,ExistsUnique] <;> decide +kernel

theorem five_leaf_frontier :
    (∀ A : Finset (Fin 5 × Fin 5), sortedEdges A → A.card ≤ 2 →
      ∀ budget, ¬ fitsUnder fiveParents fiveCharacters A budget) ∧
    (∀ A : Finset (Fin 5 × Fin 5), sortedEdges A → A.card ≤ 3 →
      ¬ fitsUnder fiveParents fiveCharacters A 5) ∧
    (∃ A : Finset (Fin 5 × Fin 5), sortedEdges A ∧ A.card = 3 ∧
      fitsUnder fiveParents fiveCharacters A 6) ∧
    (∃ A : Finset (Fin 5 × Fin 5), sortedEdges A ∧ A.card = 4 ∧
      fitsUnder fiveParents fiveCharacters A 4) := by
  refine ⟨?_,?_,⟨{(0,2),(0,3),(0,4)},by unfold sortedEdges; decide,by decide,
    five_witness_3⟩,⟨{(0,3),(0,4),(1,3),(1,4)},by unfold sortedEdges; decide,
    by decide,five_witness_4⟩⟩
  · intro A sorted bound budget fits
    have := five_lower A sorted (by omega) budget fits
    omega
  · intro A sorted bound fits
    have := five_lower A sorted bound 5 fits
    omega

theorem six_leaf_unique_two (A : Finset (Fin 6 × Fin 6))
    (sorted : sortedEdges A) (bound : A.card ≤ 2) (budget : ℕ) :
    fitsUnder sixParents sixCharacters A budget ↔
      A = {(0, 3), (0, 4)} ∧ 4 ≤ budget := by
  refine ⟨six_lower A sorted bound budget,?_⟩
  rintro ⟨rfl,h⟩
  obtain ⟨c,f,v,s⟩ := six_witness_2
  exact ⟨c,f,v,s.trans h⟩

theorem six_leaf_three :
    (∀ A : Finset (Fin 6 × Fin 6), sortedEdges A →
      ¬ fitsUnder sixParents sixCharacters A 2) ∧
    fitsUnder sixParents sixCharacters {(0, 3), (0, 4), (2, 5)} 3 := by
  refine ⟨?_,six_witness_3⟩
  rintro A sorted ⟨c,f,v,s⟩
  have a := (six_necessary_0 sorted (v 0)).1
  have b := (six_necessary_1 sorted (v 1)).1
  have d := (six_necessary_2 sorted (v 2)).1
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at s
  change loanCount (f 0) + (loanCount (f 1) + (loanCount (f 2) + 0)) ≤ 2 at s
  omega

/-- Each of the five-leaf patterns requires a loan. -/
theorem five_floor (A : Finset (Fin 5 × Fin 5)) (sorted : sortedEdges A)
    (budget : ℕ) (fits : fitsUnder fiveParents fiveCharacters A budget) : 4 ≤ budget := by
  obtain ⟨c,f,v,s⟩ := fits
  have a := (five_necessary_0 sorted (v 0)).1
  have b := (five_necessary_1 sorted (v 1)).1
  have d := (five_necessary_2 sorted (v 2)).1
  have e := (five_necessary_3 sorted (v 3)).1
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at s
  change loanCount (f 0) + (loanCount (f 1) + (loanCount (f 2) + (loanCount (f 3) + 0))) ≤ budget at s
  omega

/-- Repeating the middle character separates the constrained and global optima. -/
theorem six_weighted_frontier (t : ℕ) (pos : 1 ≤ t) :
    (∀ A, sortedEdges A → ∀ b, weightedFits A t b →
      t + 2 ≤ b ∧ (A.card ≤ 2 → 2 * t + 2 ≤ b)) ∧
    weightedFits {(0,3),(0,4)} t (2 * t + 2) ∧
    weightedFits {(0,3),(0,4),(2,5)} t (t + 2) := by
  refine ⟨?_,?_,?_⟩
  · rintro A sorted b ⟨c,f,v,s⟩
    have a := (six_necessary_0 sorted (v 0)).1
    have m := (six_necessary_1 sorted (v 1)).1
    have z := (six_necessary_2 sorted (v 2)).1
    constructor
    · have := Nat.mul_le_mul_left t m
      omega
    · intro card
      have e := (six_lower A sorted card _ ⟨c,f,v,le_refl _⟩).1
      have d := (six_necessary_1 sorted (v 1)).2.1.resolve_left (by rw [e]; decide)
      have := Nat.mul_le_mul_left t d
      omega
  · obtain ⟨c,f,v,s⟩ := six_witness_2
    refine ⟨c,f,v,?_⟩
    have a := (six_necessary_0 (by unfold sortedEdges; decide) (v 0)).1
    have z := (six_necessary_2 (by unfold sortedEdges; decide) (v 2)).1
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at s
    change loanCount (f 0) + (loanCount (f 1) + (loanCount (f 2) + 0)) ≤ 4 at s
    have := Nat.mul_le_mul_right (t-1) (show loanCount (f 1) ≤ 2 by omega)
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at this
    rw [Nat.mul_comm t]
    omega
  · obtain ⟨c,f,v,s⟩ := six_witness_3
    refine ⟨c,f,v,?_⟩
    have a := (six_necessary_0 (by unfold sortedEdges; decide) (v 0)).1
    have z := (six_necessary_2 (by unfold sortedEdges; decide) (v 2)).1
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at s
    change loanCount (f 0) + (loanCount (f 1) + (loanCount (f 2) + 0)) ≤ 3 at s
    have m := (six_necessary_1 (by unfold sortedEdges; decide) (v 1)).1
    have := Nat.mul_le_mul_left t (show loanCount (f 1) ≤ 1 by omega)
    omega

end LoanCriteria
