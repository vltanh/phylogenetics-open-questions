module

public import SackinOrbits.Defs

public noncomputable section
namespace SackinOrbits

private theorem unordered_pair_recover (a b c d : ℕ)
    (hl : min a b = min c d) (hh : max a b = max c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hba <;>
    rcases le_total c d with hcd | hdc <;>
    simp_all [min_eq_left, min_eq_right, max_eq_left, max_eq_right]

theorem code_iff_iso (a b : Tree) : a.code = b.code ↔ Iso a b := by
  constructor
  · revert b
    induction a with
    | leaf =>
      intro t
      cases t with
      | leaf => exact fun _ => .leaf
      | fork c d => simp [Tree.code]; omega
    | fork a b ha hb =>
      intro t he
      cases t with
      | leaf => simp [Tree.code] at he
      | fork c d =>
        simp [Tree.code, Nat.pair_eq_pair] at he
        rcases unordered_pair_recover _ _ _ _ he.1 he.2 with h | h
        · exact .direct (ha _ h.1) (hb _ h.2)
        · exact .swap (ha _ h.1) (hb _ h.2)
  · intro h
    induction h with
    | leaf => rfl
    | direct h₁ h₂ ih₁ ih₂ => simp [Tree.code, ih₁, ih₂]
    | swap h₁ h₂ ih₁ ih₂ => simp [Tree.code, ih₁, ih₂, min_comm, max_comm]

private theorem leaf_bound (t : Tree) :
    t.leaves ≤ t.sackin + 1 ∧ (t.sackin + 1 = t.leaves ↔ t = .leaf) := by
  cases t <;> simp [Tree.leaves, Tree.sackin] <;> omega

/-- A supporting line for the minimum Sackin score at heights h and h+1. -/
theorem sackin_lower_bound (t : Tree) (h : ℕ) :
    (h+2)*t.leaves ≤ t.sackin + 2^(h+1) := by
  induction t generalizing h with
  | leaf =>
    simp only [Tree.leaves, Tree.sackin, mul_one, zero_add]
    have hbound (n : ℕ) : n+1 ≤ 2^n := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    exact hbound (h+1)
  | fork a b ha hb =>
    cases h with
    | zero =>
      have h₁ := (leaf_bound a).1
      have h₂ := (leaf_bound b).1
      simp [Tree.leaves, Tree.sackin]
      omega
    | succ h =>
      have h₁ := ha h
      have h₂ := hb h
      simp only [Tree.leaves, Tree.sackin, pow_succ _ (h+1), Nat.add_mul, Nat.mul_add] at *
      omega

theorem sackin_equality_iff (t : Tree) (h : ℕ) :
    t.sackin + 2^(h+1) = (h+2)*t.leaves ↔ AtLevels h t := by
  induction t generalizing h with
  | leaf =>
    cases h with
    | zero => simp [Tree.sackin, Tree.leaves, AtLevels]
    | succ h =>
      have hbound (n : ℕ) : n+3 < 2^(n+2) := by
        induction n with
        | zero => decide
        | succ n ih => rw [show n+1+2 = (n+2)+1 by omega, pow_succ]; omega
      simp [Tree.sackin, Tree.leaves, AtLevels, ne_of_gt (hbound h)]
  | fork a b ha hb =>
    cases h with
    | zero =>
      have hl := leaf_bound a
      have hr := leaf_bound b
      simp only [AtLevels, Tree.fork.injEq, reduceCtorEq, false_or]
      rw [← hl.2, ← hr.2]
      simp [Tree.leaves, Tree.sackin]
      omega
    | succ h =>
      have h₁ := sackin_lower_bound a h
      have h₂ := sackin_lower_bound b h
      simp only [AtLevels, ← ha h, ← hb h, Tree.leaves, Tree.sackin, pow_succ _ (h+1),
        Nat.add_mul, Nat.mul_add] at *
      omega

/-- Every leaf total in the interval from 2^h through 2^(h+1) attains equality. -/
theorem at_levels_exists (h k : ℕ) (hk : k ≤ 2^h) :
    ∃ t : Tree, t.leaves = 2^h + k ∧ AtLevels h t := by
  induction h generalizing k with
  | zero =>
    have hcases : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases hcases with rfl | rfl
    · exact ⟨.leaf, rfl, Or.inl rfl⟩
    · exact ⟨.fork .leaf .leaf, rfl, Or.inr rfl⟩
  | succ h ih =>
    let a := min k (2^h)
    let b := k - a
    have ha : a ≤ 2^h := min_le_right _ _
    have hab : a + b = k := Nat.add_sub_of_le (min_le_left _ _)
    have hb : b ≤ 2^h := by
      dsimp [a, b]
      rw [pow_succ] at hk
      omega
    obtain ⟨l, hl, hp⟩ := ih a ha
    obtain ⟨r, hr, hq⟩ := ih b hb
    refine ⟨.fork l r, ?_, ⟨hp,hq⟩⟩
    simp only [Tree.leaves, hl, hr, pow_succ]
    omega

theorem minimum_iff_at_levels (h : ℕ) (t : Tree)
    (lower : 2^h ≤ t.leaves) (upper : t.leaves ≤ 2^(h+1)) :
    (∀ u : Tree, u.leaves = t.leaves → t.sackin ≤ u.sackin) ↔ AtLevels h t := by
  rw [← sackin_equality_iff]
  refine ⟨?_, ?_⟩
  · intro hmin
    obtain ⟨u, hu, hlevels⟩ := at_levels_exists h (t.leaves - 2^h) (by
      rw [pow_succ] at upper
      omega)
    have hsame : u.leaves = t.leaves := hu.trans (Nat.add_sub_of_le lower)
    have heq := (sackin_equality_iff u h).mpr hlevels
    rw [hsame] at heq
    have hb := sackin_lower_bound t h
    have hm := hmin u hsame
    omega
  · intro heq u hu
    have hb := sackin_lower_bound u h
    rw [hu] at hb
    omega


/-- The extremal codes at n are precisely the codes with the two allowed leaf depths. -/
theorem minimum_codes_profile (n : ℕ) (hn : 0 < n) :
    minCodes n = {c | ∃ t : Tree, t.code = c ∧ t.leaves = n ∧ AtLevels n.log2 t} := by
  have hl : 2^n.log2 ≤ n := Nat.log2_self_le (by omega)
  have hu : n ≤ 2^(n.log2+1) := ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)).le
  ext c
  unfold minCodes
  simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨t, hc, he, hm⟩
    refine ⟨t, hc, he, (minimum_iff_at_levels n.log2 t (he ▸ hl) (he ▸ hu)).mp ?_⟩
    exact fun u h => hm u (h.trans he)
  · rintro ⟨t, hc, he, hp⟩
    refine ⟨t, hc, he, fun u h => ?_⟩
    exact (minimum_iff_at_levels n.log2 t (he ▸ hl) (he ▸ hu)).mpr hp u (h.trans he.symm)

private theorem map_compl {h : ℕ} (s : Finset (Word h)) (f : Equiv.Perm (Word h)) :
    sᶜ.map f.toEmbedding = (s.map f.toEmbedding)ᶜ := by
  classical
  ext x
  obtain ⟨y,rfl⟩ := f.surjective x
  simp

private def complementOrbit {h : ℕ} (o : Set (Finset (Word h))) : Set (Finset (Word h)) :=
  (fun t => tᶜ) '' o

private theorem complementOrbit_involutive {h : ℕ} :
    Function.Involutive (complementOrbit (h := h)) := by
  intro o
  simp [complementOrbit, Set.image_image]

private theorem complement_markOrbit {h : ℕ} (s : Finset (Word h)) :
    complementOrbit (markOrbit s) = markOrbit sᶜ := by
  classical
  ext t
  constructor
  · rintro ⟨u, ⟨f,hf,rfl⟩, rfl⟩
    exact ⟨f,hf,map_compl s f⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨s.map f.toEmbedding, ⟨f,hf,rfl⟩, (map_compl s f).symm⟩

private theorem complement_mem {h j : ℕ} {o : Set (Finset (Word h))}
    (ho : o ∈ markOrbits h j) : complementOrbit o ∈ markOrbits h (2^h-j) := by
  obtain ⟨s,hs,rfl⟩ := ho
  refine ⟨sᶜ, ?_, (complement_markOrbit s).symm⟩
  simp [Finset.card_compl, hs, Word]

theorem complement (h j : ℕ) (hj : j ≤ 2^h) :
    orbitCount h j = orbitCount h (2^h-j) := by
  apply Set.ncard_congr (fun o _ => complementOrbit o)
  · exact fun _ ho => complement_mem ho
  · exact fun _ _ _ _ he => complementOrbit_involutive.injective he
  · intro o ho
    have hc := complement_mem ho
    rw [Nat.sub_sub_self hj] at hc
    exact ⟨complementOrbit o, hc, complementOrbit_involutive o⟩


theorem orbit_empty (h : ℕ) : orbitCount h 0 = 1 := by
  classical
  have he : markOrbits h 0 = {markOrbit (∅ : Finset (Word h))} := by
    ext o
    change (∃ s, s.card = 0 ∧ markOrbit s = o) ↔ o = markOrbit ∅
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [Finset.card_eq_zero.mp hs]
    · rintro rfl
      exact ⟨∅, rfl, rfl⟩
  simp [orbitCount, he]

private theorem at_levels_lower {h : ℕ} {t : Tree} (ht : AtLevels h t) : 2^h ≤ t.leaves := by
  induction h generalizing t with
  | zero =>
    rcases ht with rfl | rfl <;> norm_num [Tree.leaves]
  | succ h ih =>
    cases t with
    | leaf => exact False.elim ht
    | fork l r =>
      have hl := ih ht.1
      have hr := ih ht.2
      simp only [pow_succ, Tree.leaves]
      omega

private theorem perfect_profile (h : ℕ) :
    AtLevels h (Tree.perfect h) ∧ (Tree.perfect h).leaves = 2^h := by
  induction h with
  | zero => exact ⟨Or.inl rfl, rfl⟩
  | succ h ih =>
    refine ⟨⟨ih.1, ih.1⟩, ?_⟩
    simp [Tree.perfect, Tree.leaves, ih.2, pow_succ, Nat.mul_two]

private theorem perfect_unique {h : ℕ} {t : Tree} (ht : AtLevels h t)
    (he : t.leaves = 2^h) : t = Tree.perfect h := by
  induction h generalizing t with
  | zero =>
    rcases ht with rfl | rfl
    · rfl
    · simp [Tree.leaves] at he
  | succ h ih =>
    cases t with
    | leaf => exact False.elim ht
    | fork l r =>
      have hl := at_levels_lower ht.1
      have hr := at_levels_lower ht.2
      simp only [Tree.leaves, pow_succ] at he
      rw [Tree.perfect, ih ht.1 (by omega), ih ht.2 (by omega)]

/-- At a power of two the unique minimizing code is that of the perfect tree. -/
theorem power_of_two_minimizer (h : ℕ) :
    minCodes (2^h) = {(Tree.perfect h).code} := by
  rw [minimum_codes_profile _ (by positivity), Nat.log2_two_pow]
  ext c
  change (∃ t : Tree, t.code = c ∧ t.leaves = 2^h ∧ AtLevels h t) ↔ c = (Tree.perfect h).code
  constructor
  · rintro ⟨t,hc,he,ht⟩
    simpa [perfect_unique ht he] using hc.symm
  · rintro rfl
    exact ⟨Tree.perfect h, rfl, (perfect_profile h).2, (perfect_profile h).1⟩

end SackinOrbits
