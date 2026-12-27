module
public import B1Count.Count

/- Binary codes and their finite enumeration are adapted from
I2Min.Defs and I2Min.Shapes (Apache-2.0). -/
@[expose] public noncomputable section
namespace B1Count

inductive Tree where | leaf | fork (left right : Tree)
deriving DecidableEq

def Tree.size : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.size+r.size

def Tree.code : Tree → List ℕ
  | .leaf => [1,0]
  | .fork l r =>
    let a := l.code
    let b := r.code
    1 :: ((if a ≤ b then a++b else b++a)++[0])

def allTrees : ℕ → Finset Tree
  | 0 => ∅
  | 1 => {.leaf}
  | n+2 => Finset.univ.biUnion fun i : Fin (n+1) =>
      ((allTrees (i.val+1)).product (allTrees (n+1-i.val))).image
        (fun p => Tree.fork p.1 p.2)
termination_by n => n
decreasing_by all_goals omega

def grammar : Tree → Prop
  | .leaf => True
  | .fork l r => min l.size r.size ∈ splits (l.size+r.size) ∧ grammar l ∧ grammar r

def grammarCount (n : ℕ) : ℕ := by
  classical
  exact (((allTrees n).filter grammar).image Tree.code).card

theorem Tree.size_pos (t : Tree) : 0 < t.size := by
  induction t with
  | leaf => decide
  | fork l r hl hr => change 0 < l.size + r.size; omega

theorem Tree.size_eq_one {t : Tree} (h : t.size = 1) : t = .leaf := by
  cases t with
  | leaf => rfl
  | fork l r =>
    have hl := l.size_pos
    have hr := r.size_pos
    simp only [Tree.size] at h
    omega

/-- Select the child orientation encoded by the balanced-parentheses word. -/
def Tree.canonical : Tree → Tree
  | .leaf => .leaf
  | .fork l r =>
    if l.code ≤ r.code then .fork l.canonical r.canonical else .fork r.canonical l.canonical

private def readSymbol (token : ℕ) (stack : List (Option Tree)) : List (Option Tree) :=
  match token, stack with
  | 0, stack => none :: stack
  | 1, none :: rest => some .leaf :: rest
  | 1, some l :: some r :: none :: rest => some (.fork l r) :: rest
  | _, _ => []

private theorem fold_code (t : Tree) (tail : List (Option Tree)) :
    t.code.foldr readSymbol tail = some t.canonical :: tail := by
  induction t generalizing tail with
  | leaf => rfl
  | fork l r hl hr =>
    by_cases h : l.code ≤ r.code
    · simp [Tree.code, Tree.canonical, h, List.foldr_append, hl, hr, readSymbol]
    · simp [Tree.code, Tree.canonical, h, List.foldr_append, hl, hr, readSymbol]

theorem Tree.canonical_size (t : Tree) : t.canonical.size = t.size := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    simp only [Tree.canonical, Tree.size]
    split <;> simp [Tree.size, hl, hr, Nat.add_comm]

theorem Tree.canonical_code (t : Tree) : t.canonical.code = t.code := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    by_cases h : l.code ≤ r.code
    · simp [Tree.canonical, Tree.code, h, hl, hr]
    · have h' : r.code ≤ l.code := le_of_not_ge h
      simp [Tree.canonical, Tree.code, h, h', hl, hr]

theorem Tree.code_fork_comm (l r : Tree) : (l.fork r).code = (r.fork l).code := by
  rcases lt_trichotomy l.code r.code with h | h | h
  · simp [Tree.code, h.le, not_le.mpr h]
  · simp [Tree.code, h]
  · simp [Tree.code, h.le, not_le.mpr h]

theorem Tree.code_eq_iff_canonical_eq (l r : Tree) :
    l.code = r.code ↔ l.canonical = r.canonical := by
  constructor
  · intro h
    have hf := congrArg (fun xs => xs.foldr readSymbol []) h
    simpa only [fold_code, List.cons.injEq, Option.some.injEq, and_true] using hf
  · intro h
    rw [← l.canonical_code, ← r.canonical_code, h]

theorem Tree.size_of_code_eq {l r : Tree} (h : l.code = r.code) : l.size = r.size := by
  rw [← l.canonical_size, ← r.canonical_size, (l.code_eq_iff_canonical_eq r).mp h]

/- Enumeration lemmas adapted from IMoments.Branching (Apache-2.0). -/
theorem size_of_mem_allTrees {n : ℕ} {t : Tree} (ht : t ∈ allTrees n) : t.size = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
      cases n with
      | zero => simp [allTrees] at ht
      | succ n =>
          cases n with
          | zero =>
              have he : t = Tree.leaf := by simpa [allTrees] using ht
              simp [he, Tree.size]
          | succ n =>
              rw [allTrees] at ht
              obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
              obtain ⟨⟨l,r⟩, hlr, rfl⟩ := Finset.mem_image.mp hi
              have hpair := Finset.mem_product.mp hlr
              have hib := i.isLt
              rw [Tree.size, ih (i.val+1) (by omega) hpair.1,
                ih (n+1-i.val) (by omega) hpair.2]
              omega

theorem Tree.mem_allTrees (t : Tree) : t ∈ allTrees t.size := by
  induction t with
  | leaf => simp [Tree.size, allTrees]
  | fork l r hl hr =>
      have hL := l.size_pos
      have hR := r.size_pos
      let n := l.size+r.size-2
      have hsum : l.size+r.size = n+2 := by omega
      let i : Fin (n+1) := ⟨l.size-1, by omega⟩
      have hiL : i.val+1 = l.size := by dsimp [i]; omega
      have hiR : n+1-i.val = r.size := by dsimp [i, n]; omega
      rw [Tree.size, hsum, allTrees]
      apply Finset.mem_biUnion.mpr
      refine ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨(l,r), ?_, rfl⟩⟩
      exact Finset.mem_product.mpr ⟨by simpa only [hiL] using hl, by simpa only [hiR] using hr⟩


private theorem Tree.canonical_grammar (t : Tree) : grammar t.canonical ↔ grammar t := by
  induction t with
  | leaf => rfl
  | fork l r il ir =>
    unfold Tree.canonical
    split
    · simp [grammar,Tree.canonical_size,il,ir]
    · simp [grammar,Tree.canonical_size,il,ir,min_comm r.size l.size,
        Nat.add_comm r.size l.size]
      tauto


/- Disjoint splits and symmetric-square fiber counts are adapted from
I2Min.Main (Apache-2.0). -/
private def best (n : ℕ) : Finset Tree := by
  classical
  exact ((allTrees n).filter grammar).image Tree.canonical

private theorem mem_best {n : ℕ} {t : Tree} :
    t ∈ best n ↔ t.canonical = t ∧ t.size = n ∧ grammar t := by
  classical
  constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨he, hm⟩ := Finset.mem_filter.mp hu
    have hc := u.canonical_code
    exact ⟨(u.canonical.code_eq_iff_canonical_eq u).mp hc,
      u.canonical_size.trans (size_of_mem_allTrees he), (Tree.canonical_grammar _).mpr hm⟩
  · rintro ⟨hc, hs, hm⟩
    have ht := t.mem_allTrees
    rw [hs] at ht
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht,hm⟩, hc⟩

private theorem best_card (n : ℕ) : (best n).card = grammarCount n := by
  classical
  have he : (best n).image Tree.code = ((allTrees n).filter grammar).image Tree.code := by
    unfold best
    rw [Finset.image_image]
    rw [show Tree.code ∘ Tree.canonical = Tree.code from funext Tree.canonical_code]
  unfold grammarCount
  rw [← he, Finset.card_image_of_injOn]
  intro t ht u hu h
  exact ((mem_best.mp ht).1.symm.trans ((t.code_eq_iff_canonical_eq u).mp h)).trans
    (mem_best.mp hu).1

private theorem fork_canonical_eq {l r l' r' : Tree}
    (hl : l.canonical=l) (hr : r.canonical=r) (hl' : l'.canonical=l') (hr' : r'.canonical=r')
    (h : (Tree.fork l r).canonical = (Tree.fork l' r').canonical) :
    (l=l' ∧ r=r') ∨ (l=r' ∧ r=l') := by
  simp only [Tree.canonical] at h
  split at h <;> split at h <;> simp only [hl,hr,hl',hr',Tree.fork.injEq] at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl ⟨h.2,h.1⟩

private def forkCodes (i j : ℕ) : Finset Tree :=
  ((best i).product (best j)).image fun p => (Tree.fork p.1 p.2).canonical

private theorem mem_forkCodes {i j : ℕ} {z : Tree} :
    z ∈ forkCodes i j ↔ ∃ l ∈ best i, ∃ r ∈ best j, (Tree.fork l r).canonical = z := by
  constructor
  · intro hz
    obtain ⟨⟨l,r⟩, hp, he⟩ := Finset.mem_image.mp hz
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hp
    exact ⟨l, hl, r, hr, he⟩
  · rintro ⟨l, hl, r, hr, he⟩
    exact Finset.mem_image.mpr ⟨(l,r), Finset.mem_product.mpr ⟨hl,hr⟩, he⟩

private def unorderedFork : Sym2 Tree → Tree :=
  Sym2.lift ⟨fun l r => (Tree.fork l r).canonical,
    fun l r => ((Tree.fork l r).code_eq_iff_canonical_eq _).mp
      (Tree.code_fork_comm l r)⟩

private theorem forkCodes_card {i j : ℕ} (hij : i ≤ j) :
    (forkCodes i j).card = if i=j then ((best i).card+1).choose 2 else
      (best i).card*(best j).card := by
  classical
  by_cases he : i=j
  · subst j
    have he' : forkCodes i i = (best i).sym2.image unorderedFork := by
      ext z
      rw [mem_forkCodes, Finset.mem_image]
      constructor
      · rintro ⟨l, hl, r, hr, hz⟩
        exact ⟨s(l,r), Finset.mk_mem_sym2_iff.mpr ⟨hl,hr⟩, hz⟩
      · rintro ⟨a, ha, hz⟩
        revert ha hz
        refine a.inductionOn ?_
        intro l r ha hz
        obtain ⟨hl,hr⟩ := Finset.mk_mem_sym2_iff.mp ha
        exact ⟨l, hl, r, hr, hz⟩
    rw [ite_eq_left rfl, he', Finset.card_image_of_injOn, Finset.card_sym2]
    intro a ha b hb hab
    revert ha hb hab
    refine a.inductionOn₂ b ?_
    intro l r l' r' ha hb hab
    obtain ⟨hl,hr⟩ := Finset.mk_mem_sym2_iff.mp ha
    obtain ⟨hl',hr'⟩ := Finset.mk_mem_sym2_iff.mp hb
    rcases fork_canonical_eq (mem_best.mp hl).1 (mem_best.mp hr).1
        (mem_best.mp hl').1 (mem_best.mp hr').1 hab with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂,Sym2.eq_swap]
  · rw [ite_eq_right he, forkCodes, Finset.card_image_of_injOn]
    · exact Finset.card_product _ _
    rintro ⟨l,r⟩ ha ⟨l',r'⟩ hb hab
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp ha
    obtain ⟨hl',hr'⟩ := Finset.mem_product.mp hb
    rcases fork_canonical_eq (mem_best.mp hl).1 (mem_best.mp hr).1
        (mem_best.mp hl').1 (mem_best.mp hr').1 hab with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    · exact (he ((mem_best.mp hl).2.1.symm.trans
        ((congrArg Tree.size h₁).trans (mem_best.mp hr').2.1))).elim

private theorem split_range {n i : ℕ} (hi : i ∈ splits n) :
    1 ≤ i ∧ i ≤ n-i :=
  have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  ⟨h.1, by omega⟩

private theorem best_split {n : ℕ} (h₂ : 2 ≤ n) :
    best n = (splits n).biUnion fun i => forkCodes i (n-i) := by
  classical
  ext z
  rw [Finset.mem_biUnion]
  constructor
  · intro hz
    obtain ⟨hc,hs,hm⟩ := mem_best.mp hz
    cases z with
    | leaf => simp [Tree.size] at hs; omega
    | fork l r =>
      change l.size+r.size=n at hs
      obtain ⟨hroot,hL,hR⟩ := hm
      have mem_child (u : Tree) (hg : grammar u) : u.canonical ∈ best u.size :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨u.mem_allTrees,hg⟩,rfl⟩
      have hmL := mem_child l hL
      have hmR := mem_child r hR
      have he : (Tree.fork l.canonical r.canonical).canonical = Tree.fork l r := by
        apply Eq.trans (((Tree.fork l.canonical r.canonical).code_eq_iff_canonical_eq _).mp _) hc
        simp [Tree.code, Tree.canonical_code]
      by_cases h : l.size ≤ r.size
      · have hj : n-l.size=r.size := by omega
        refine ⟨l.size, ?_, ?_⟩
        · simpa only [min_eq_left h, hs] using hroot
        · rw [hj]
          exact mem_forkCodes.mpr ⟨_, hmL, _, hmR, he⟩
      · have hj : n-r.size=l.size := by omega
        have hre : (Tree.fork r.canonical l.canonical).canonical =
            (Tree.fork l.canonical r.canonical).canonical :=
          ((Tree.fork r.canonical l.canonical).code_eq_iff_canonical_eq _).mp
            (Tree.code_fork_comm _ _)
        refine ⟨r.size, ?_, ?_⟩
        · simpa only [min_eq_right (by omega : r.size ≤ l.size), hs] using hroot
        · rw [hj]
          exact mem_forkCodes.mpr ⟨_, hmR, _, hmL, hre.trans he⟩
  · rintro ⟨i,hi,hz⟩
    obtain ⟨l,hl,r,hr,rfl⟩ := mem_forkCodes.mp hz
    obtain ⟨_,hsL,hmL⟩ := mem_best.mp hl
    obtain ⟨_,hsR,hmR⟩ := mem_best.mp hr
    have hRange := split_range hi
    have hs : (Tree.fork l r).size=n := by simp only [Tree.size,hsL,hsR]; omega
    have hg : grammar (Tree.fork l r) := by
      refine ⟨?_, hmL, hmR⟩
      change min l.size r.size ∈ splits (Tree.fork l r).size
      rw [hs,hsL,hsR,min_eq_left hRange.2]
      exact hi
    exact Finset.mem_image.mpr ⟨Tree.fork l r, Finset.mem_filter.mpr
      ⟨hs ▸ (Tree.fork l r).mem_allTrees, hg⟩, rfl⟩

private theorem forkCodes_disjoint {n : ℕ} :
    (splits n : Set ℕ).PairwiseDisjoint (fun i => forkCodes i (n-i)) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨l,hl,r,hr,he⟩ := mem_forkCodes.mp hz
  obtain ⟨l',hl',r',hr',he'⟩ := mem_forkCodes.mp hz'
  obtain ⟨hCL,hSL,_⟩ := mem_best.mp hl
  obtain ⟨hCR,hSR,_⟩ := mem_best.mp hr
  obtain ⟨hCL',hSL',_⟩ := mem_best.mp hl'
  obtain ⟨hCR',hSR',_⟩ := mem_best.mp hr'
  have hi' := (split_range hi).2
  have hj' := (split_range hj).2
  rcases fork_canonical_eq hCL hCR hCL' hCR' (he.trans he'.symm) with ⟨h, _⟩ | ⟨h,k⟩
  · exact hne (hSL.symm.trans ((congrArg Tree.size h).trans hSL'))
  · have hx := congrArg Tree.size h
    have hy := congrArg Tree.size k
    apply hne
    omega

theorem grammar_count (g : ℕ → ℕ) (hg : countTable g) (n : ℕ) (hn : 1≤n) :
    grammarCount n=g n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₁ : n=1
    · subst n
      rw [hg.1]
      have hm : grammar Tree.leaf := trivial
      unfold grammarCount
      rw [allTrees]
      simp [Finset.filter_singleton, hm]
    · have h₂ : 2 ≤ n := by omega
      rw [← best_card, best_split h₂,
        Finset.card_biUnion forkCodes_disjoint, hg.2 n h₂]
      apply Finset.sum_congr rfl
      intro i hi
      have hp := split_range hi
      have hi' : i < n := by omega
      have hj' : n-i < n := by omega
      rw [forkCodes_card hp.2, best_card, best_card, ih i hi' (by omega),
        ih (n-i) hj' (by omega)]
      congr 1
      exact propext (by omega)



theorem grammar_nine_count : grammarCount 9=5 := by
  rw [grammar_count counts counts_table 9 (by decide)]
  decide +kernel

end B1Count
