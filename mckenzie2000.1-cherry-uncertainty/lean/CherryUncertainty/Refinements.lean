module
public import CherryUncertainty.Defs
@[expose] public section

namespace CherryUncertainty

theorem macro_upper (m : Macro) : 2 * m.cherries ≤ m.singles := by
  induction m with
  | single => simp [Macro.cherries, Macro.singles]
  | block => simp [Macro.cherries, Macro.singles]
  | fork l r ihl ihr =>
      cases l <;> cases r <;>
        simp_all [Macro.cherries, Macro.singles, Macro.isSingle] <;> omega

theorem zero_macro (m : Macro) (hb : m.blocks = 0) (hc : m.cherries = 0) :
    m = .single := by
  revert hb hc
  induction m with
  | single => intro _ _; rfl
  | block => intro hb _; simp [Macro.blocks] at hb
  | fork l r ihl ihr =>
      intro hb hc
      simp only [Macro.blocks] at hb
      simp only [Macro.cherries] at hc
      have hbl : l.blocks = 0 := by omega
      have hbr : r.blocks = 0 := by omega
      have hcl : l.cherries = 0 := by omega
      have hcr : r.cherries = 0 := by omega
      have hl := ihl hbl hcl
      have hr := ihr hbr hcr
      subst l
      subst r
      simp [Macro.cherries, Macro.isSingle] at hc

theorem macro_admissible (m : Macro) (hm : 2 ≤ m.singles + m.blocks) :
    Admissible m.singles m.blocks m.cherries := by
  refine ⟨macro_upper m, ?_⟩
  intro hb
  by_contra hc
  have hz : m.cherries = 0 := by omega
  have h := zero_macro m hb hz
  subst m
  simp [Macro.singles, Macro.blocks] at hm

def pair : Macro := .fork .single .single

def addPairs : ℕ → Macro → Macro
  | 0, m => m
  | n + 1, m => .fork (addPairs n m) pair

def addBlocks : ℕ → Macro → Macro
  | 0, m => m
  | n + 1, m => .fork (addBlocks n m) .block

def addSingles : ℕ → Macro → Macro
  | 0, m => m
  | n + 1, m => .fork (addSingles n m) .single

@[simp] theorem pair_singles : pair.singles = 2 := rfl
@[simp] theorem pair_blocks : pair.blocks = 0 := rfl
@[simp] theorem pair_cherries : pair.cherries = 1 := rfl
@[simp] theorem pair_not_single : pair.isSingle = false := rfl

@[simp] theorem addPairs_singles (n : ℕ) (m : Macro) :
    (addPairs n m).singles = m.singles + 2 * n := by
  induction n with
  | zero => simp [addPairs]
  | succ n ih => simp only [addPairs, Macro.singles, ih, pair_singles]; omega

@[simp] theorem addPairs_blocks (n : ℕ) (m : Macro) :
    (addPairs n m).blocks = m.blocks := by
  induction n <;> simp_all [addPairs, Macro.blocks, pair]

@[simp] theorem addPairs_cherries (n : ℕ) (m : Macro) :
    (addPairs n m).cherries = m.cherries + n := by
  induction n <;> simp_all [addPairs, Macro.cherries, Macro.isSingle, pair] <;> omega

theorem addPairs_not_single (n : ℕ) (m : Macro) (hm : m.isSingle = false) :
    (addPairs n m).isSingle = false := by
  cases n <;> simp [addPairs, Macro.isSingle, hm]

@[simp] theorem addBlocks_singles (n : ℕ) (m : Macro) :
    (addBlocks n m).singles = m.singles := by
  induction n <;> simp_all [addBlocks, Macro.singles]

@[simp] theorem addBlocks_blocks (n : ℕ) (m : Macro) :
    (addBlocks n m).blocks = m.blocks + n := by
  induction n <;> simp_all [addBlocks, Macro.blocks] <;> omega

@[simp] theorem addBlocks_cherries (n : ℕ) (m : Macro) :
    (addBlocks n m).cherries = m.cherries := by
  induction n <;> simp_all [addBlocks, Macro.cherries, Macro.isSingle]

theorem addBlocks_not_single (n : ℕ) (m : Macro) (hm : m.isSingle = false) :
    (addBlocks n m).isSingle = false := by
  cases n <;> simp [addBlocks, Macro.isSingle, hm]

theorem addSingles_not_single (n : ℕ) (m : Macro) (hm : m.isSingle = false) :
    (addSingles n m).isSingle = false := by
  cases n <;> simp [addSingles, Macro.isSingle, hm]

@[simp] theorem addSingles_singles (n : ℕ) (m : Macro) :
    (addSingles n m).singles = m.singles + n := by
  induction n <;> simp_all [addSingles, Macro.singles] <;> omega

@[simp] theorem addSingles_blocks (n : ℕ) (m : Macro) :
    (addSingles n m).blocks = m.blocks := by
  induction n <;> simp_all [addSingles, Macro.blocks]

theorem addSingles_cherries (n : ℕ) (m : Macro) (hm : m.isSingle = false) :
    (addSingles n m).cherries = m.cherries := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [addSingles, Macro.cherries, Macro.isSingle,
        addSingles_not_single n m hm, ih]

/-- Pair `2a` singletons, combine these pairs and all blocks, then attach remaining
singletons one at a time to an already nonsingleton seed. -/
def realize (s t a : ℕ) : Macro :=
  if t = 0 then
    addSingles (s - 2 * a) (addPairs (a - 1) pair)
  else
    addSingles (s - 2 * a) (addBlocks (t - 1) (addPairs a .block))

theorem realize_stats (s t a : ℕ) (ha : Admissible s t a) :
    (realize s t a).singles = s ∧ (realize s t a).blocks = t ∧
      (realize s t a).cherries = a := by
  obtain ⟨hbound, hpositive⟩ := ha
  by_cases ht : t = 0
  · have ha1 : 1 ≤ a := hpositive ht
    have hn : (addPairs (a - 1) pair).isSingle = false :=
      addPairs_not_single _ _ pair_not_single
    simp only [realize, if_pos ht, addSingles_singles, addPairs_singles,
      pair_singles, addSingles_blocks, addPairs_blocks, pair_blocks,
      addSingles_cherries _ _ hn, addPairs_cherries, pair_cherries]
    omega
  · have hn : (addBlocks (t - 1) (addPairs a .block)).isSingle = false :=
      addBlocks_not_single _ _ (addPairs_not_single _ _ rfl)
    simp only [realize, if_neg ht, addSingles_singles, addBlocks_singles,
      addPairs_singles, Macro.singles, addSingles_blocks, addBlocks_blocks,
      addPairs_blocks, Macro.blocks, addSingles_cherries _ _ hn,
      addBlocks_cherries, addPairs_cherries, Macro.cherries]
    omega

/-- Paper Theorem 1: all local binary-refinement cherry counts, with attainment. -/
theorem refinement_iff (s t a : ℕ) (hsize : 2 ≤ s + t) :
    (∃ m : Macro, m.singles = s ∧ m.blocks = t ∧ m.cherries = a) ↔
      Admissible s t a := by
  constructor
  · rintro ⟨m, hs, ht, ha⟩
    have hm : 2 ≤ m.singles + m.blocks := by omega
    simpa only [hs, ht, ha] using macro_admissible m hm
  · intro ha
    exact ⟨realize s t a, realize_stats s t a ha⟩

theorem expansion_tip {m : Macro} {t : Shape} {a : ℕ} (h : Expansion m t a) :
    t.isTip = m.isSingle := by
  cases h with
  | single => rfl
  | block t ht => exact ht
  | fork _ _ => rfl

/-- Paper Theorem 2: substitution into an actual binary refinement introduces
exactly the macro's cherries, in addition to the cherries inside retained blocks. -/
theorem expansion_cherries {m : Macro} {t : Shape} {a : ℕ} (h : Expansion m t a) :
    t.cherries = m.cherries + a := by
  induction h with
  | single => rfl
  | block t ht => simp [Macro.cherries]
  | @fork l r x y a b hl hr ihl ihr =>
      simp only [Shape.cherries, Macro.cherries, ihl, ihr, expansion_tip hl,
        expansion_tip hr]
      omega

end CherryUncertainty
