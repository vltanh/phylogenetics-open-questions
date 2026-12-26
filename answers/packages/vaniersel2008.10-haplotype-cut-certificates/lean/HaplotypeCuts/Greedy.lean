module

public import HaplotypeCuts.Matching
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace HaplotypeCuts

-- BEGIN SHARED GREEDY DEFINITIONS
/-- Coordinate test for a shared resolving haplotype. -/
def AlleleCompatible {J : Type*} (g f : Genotype J) : Prop :=
  ∀ j, g j = 2 ∨ f j = 2 ∨ g j = f j

instance {J : Type*} [Fintype J] (g f : Genotype J) :
    Decidable (AlleleCompatible g f) := inferInstanceAs (Decidable (∀ j,
      g j = 2 ∨ f j = 2 ∨ g j = f j))

def firstHaplotype {J : Type*} (g : Genotype J) : Haplotype J :=
  fun j => decide (g j = 1)

def otherHaplotype {J : Type*} (g : Genotype J) (h : Haplotype J) : Haplotype J :=
  fun j => if g j = 2 then !h j else h j

def commonHaplotype {J : Type*} (g f : Genotype J) : Haplotype J :=
  fun j => decide (g j = 1 ∨ f j = 1)

structure GreedyOutput (E J : Type*) where
  haplotypes : Finset (Haplotype J)
  unmatched : Finset E
  pairs : Nat

def GreedyOutput.addPair {E J : Type*} [Fintype J] (z : GreedyOutput E J)
    (g f : Genotype J) : GreedyOutput E J :=
  let h := commonHaplotype g f
  { haplotypes := insert h (insert (otherHaplotype g h)
      (insert (otherHaplotype f h) z.haplotypes))
    unmatched := z.unmatched
    pairs := z.pairs + 1 }

def GreedyOutput.addSingle {E J : Type*} [DecidableEq E] [Fintype J]
    (z : GreedyOutput E J) (e : E) (g : Genotype J) : GreedyOutput E J :=
  let h := firstHaplotype g
  { haplotypes := insert h (insert (otherHaplotype g h) z.haplotypes)
    unmatched := insert e z.unmatched
    pairs := z.pairs }

/-- Full correctness and the two cardinality invariants of the constructor. -/
def GreedyCorrect {E J : Type*} (g : E → Genotype J) (S : Finset E)
    (z : GreedyOutput E J) : Prop :=
  (∀ e ∈ S, ∃ u ∈ z.haplotypes, ∃ v ∈ z.haplotypes, blend u v = g e) ∧
  z.unmatched ⊆ S ∧
  (∀ e ∈ z.unmatched, ∀ f ∈ z.unmatched, e ≠ f → ¬ RowCompatible (g e) (g f)) ∧
  2 * z.pairs + z.unmatched.card = S.card ∧
  z.haplotypes.card + z.pairs ≤ 2 * S.card

/-- Greedy matching with canonical, explicit phasings. The smallest remaining
row is matched to the smallest compatible remaining partner, when one exists.
No search over the space of haplotypes is performed. -/
def greedy {E J : Type*} [LinearOrder E] [Fintype J]
    (g : E → Genotype J) (S : Finset E) : GreedyOutput E J :=
  if hs : S.Nonempty then
    let e := S.min' hs
    let T := (S.erase e).filter (fun f => AlleleCompatible (g e) (g f))
    if ht : T.Nonempty then
      let f := T.min' ht
      let z := greedy g ((S.erase e).erase f)
      z.addPair (g e) (g f)
    else
      let z := greedy g (S.erase e)
      z.addSingle e (g e)
  else
    { haplotypes := ∅, unmatched := ∅, pairs := 0 }
termination_by S.card
decreasing_by
  · exact lt_of_le_of_lt Finset.card_erase_le
      (Finset.card_erase_lt_of_mem (S.min'_mem hs))
  · exact Finset.card_erase_lt_of_mem (S.min'_mem hs)

-- END SHARED GREEDY DEFINITIONS

theorem firstHaplotype_resolves {J : Type*} (g : Genotype J) :
    blend (firstHaplotype g) (otherHaplotype g (firstHaplotype g)) = g := by
  funext j
  have hv : g j = 0 ∨ g j = 1 ∨ g j = 2 := by omega
  rcases hv with hv | hv | hv <;> simp [blend, firstHaplotype, otherHaplotype, hv]

theorem commonHaplotype_resolves {J : Type*} {g f : Genotype J}
    (hc : AlleleCompatible g f) :
    blend (commonHaplotype g f) (otherHaplotype g (commonHaplotype g f)) = g ∧
    blend (commonHaplotype g f) (otherHaplotype f (commonHaplotype g f)) = f := by
  have point (j : J) := hc j
  constructor <;> funext j
  all_goals
    have hg : g j = 0 ∨ g j = 1 ∨ g j = 2 := by omega
    have hf : f j = 0 ∨ f j = 1 ∨ f j = 2 := by omega
    have hc := point j
    rcases hg with hg | hg | hg <;> rcases hf with hf | hf | hf <;>
      simp_all [blend, commonHaplotype, otherHaplotype]

theorem alleleCompatible_iff {J : Type*} (g f : Genotype J) :
    AlleleCompatible g f ↔ RowCompatible g f := by
  constructor
  · intro hc
    exact ⟨commonHaplotype g f, otherHaplotype g (commonHaplotype g f),
      otherHaplotype f (commonHaplotype g f), commonHaplotype_resolves hc⟩
  · rintro ⟨u, v, w, rfl, rfl⟩ j
    cases hu : u j <;> cases hv : v j <;> cases hw : w j <;>
      simp [blend, hu, hv, hw]

theorem greedy_pair_correct {E J : Type*} [DecidableEq E] [Fintype J]
    {g : E → Genotype J} {S : Finset E} {e f : E} {z : GreedyOutput E J}
    (he : e ∈ S) (hf : f ∈ S.erase e) (hc : AlleleCompatible (g e) (g f))
    (hz : GreedyCorrect g ((S.erase e).erase f) z) :
    GreedyCorrect g S (z.addPair (g e) (g f)) := by
  rcases hz with ⟨hres, hsub, hind, hcount, hsize⟩
  have hecard := Finset.card_erase_of_mem he
  have hfcard := Finset.card_erase_of_mem hf
  have hp := commonHaplotype_resolves hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxe : x = e
    · subst x
      exact ⟨_, by simp [GreedyOutput.addPair], _, by simp [GreedyOutput.addPair], hp.1⟩
    by_cases hxf : x = f
    · subst x
      exact ⟨_, by simp [GreedyOutput.addPair], _, by simp [GreedyOutput.addPair], hp.2⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hres x (by simp [hx, hxe, hxf])
    exact ⟨u, by simp [GreedyOutput.addPair, hu], v, by simp [GreedyOutput.addPair, hv], huv⟩
  · intro x hx
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hsub hx))
  · exact hind
  · simp only [GreedyOutput.addPair]
    have := Finset.card_pos.mpr ⟨f, hf⟩
    omega
  · have h1 := Finset.card_insert_le (otherHaplotype (g f)
      (commonHaplotype (g e) (g f))) z.haplotypes
    have h2 := Finset.card_insert_le (otherHaplotype (g e)
      (commonHaplotype (g e) (g f)))
      (insert (otherHaplotype (g f) (commonHaplotype (g e) (g f))) z.haplotypes)
    have h3 := Finset.card_insert_le (commonHaplotype (g e) (g f))
      (insert (otherHaplotype (g e) (commonHaplotype (g e) (g f)))
        (insert (otherHaplotype (g f) (commonHaplotype (g e) (g f))) z.haplotypes))
    simp only [GreedyOutput.addPair]
    have := Finset.card_pos.mpr ⟨f, hf⟩
    omega

theorem greedy_single_correct {E J : Type*} [DecidableEq E] [Fintype J]
    {g : E → Genotype J} {S : Finset E} {e : E} {z : GreedyOutput E J}
    (he : e ∈ S) (hn : ∀ f ∈ S.erase e, ¬ RowCompatible (g e) (g f))
    (hz : GreedyCorrect g (S.erase e) z) :
    GreedyCorrect g S (z.addSingle e (g e)) := by
  rcases hz with ⟨hres, hsub, hind, hcount, hsize⟩
  have hecard := Finset.card_erase_of_mem he
  have heU : e ∉ z.unmatched := fun hm => (Finset.mem_erase.mp (hsub hm)).1 rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxe : x = e
    · subst x
      exact ⟨_, by simp [GreedyOutput.addSingle], _, by simp [GreedyOutput.addSingle],
        firstHaplotype_resolves (g e)⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hres x (by simp [hx, hxe])
    exact ⟨u, by simp [GreedyOutput.addSingle, hu], v, by simp [GreedyOutput.addSingle, hv], huv⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact he
    · exact Finset.mem_of_mem_erase (hsub hx)
  · intro x hx y hy hxy
    change x ∈ insert e z.unmatched at hx
    change y ∈ insert e z.unmatched at hy
    rcases Finset.mem_insert.mp hx with hxe | hxU
    · subst x
      rcases Finset.mem_insert.mp hy with hye | hyU
      · exact (hxy hye.symm).elim
      · exact hn y (hsub hyU)
    · rcases Finset.mem_insert.mp hy with hye | hyU
      · subst y
        rintro ⟨u, v, w, hu, hv⟩
        exact hn x (hsub hxU) ⟨u, w, v, hv, hu⟩
      · exact hind x hxU y hyU hxy
  · simp only [GreedyOutput.addSingle, Finset.card_insert_of_notMem heU]
    have := Finset.card_pos.mpr ⟨e, he⟩
    omega
  · have h1 := Finset.card_insert_le (otherHaplotype (g e) (firstHaplotype (g e))) z.haplotypes
    have h2 := Finset.card_insert_le (firstHaplotype (g e))
      (insert (otherHaplotype (g e) (firstHaplotype (g e))) z.haplotypes)
    simp only [GreedyOutput.addSingle]
    have := Finset.card_pos.mpr ⟨e, he⟩
    omega

theorem greedy_correct {E J : Type*} [LinearOrder E] [Fintype J]
    (g : E → Genotype J) (S : Finset E) : GreedyCorrect g S (greedy g S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [greedy]
    split
    · rename_i hs
      dsimp only
      let e := S.min' hs
      have he : e ∈ S := S.min'_mem hs
      let T := (S.erase e).filter (fun f => AlleleCompatible (g e) (g f))
      split
      · rename_i ht
        let f := T.min' ht
        have hft : f ∈ T := T.min'_mem ht
        have hf : f ∈ S.erase e := (Finset.mem_filter.mp hft).1
        have hc : AlleleCompatible (g e) (g f) := (Finset.mem_filter.mp hft).2
        apply greedy_pair_correct he hf hc
        exact ih _ (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _)
          (Finset.erase_ssubset he))
      · rename_i ht
        apply greedy_single_correct he
        · intro f hf hcomp
          exact ht ⟨f, Finset.mem_filter.mpr ⟨hf, (alleleCompatible_iff _ _).mpr hcomp⟩⟩
        · exact ih _ (Finset.erase_ssubset he)
    · rename_i hs
      have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      simp [GreedyCorrect]

/-- The executable greedy output has the matching approximation guarantee
against every competing distinct-haplotype resolution. No matching or output
certificate is assumed. -/
theorem greedy_resolution_approximation {E W J : Type*}
    [Fintype E] [LinearOrder E] [Fintype J] [Fintype W] [DecidableEq W] [Nonempty W]
    {g : E → Genotype J} {h : W → Haplotype J} {a b : E → W} {ell : Nat}
    (res : Resolves g h a b) (nt : Nontrivial g)
    (hg : Function.Injective g) (hh : Function.Injective h) (bound : ColumnBound g ell) :
    4 * (greedy g Finset.univ).haplotypes.card < (3 * ell + 4) * Fintype.card W := by
  let z := greedy g Finset.univ
  obtain ⟨_, _, hind, hcount, hsize⟩ := greedy_correct g Finset.univ
  change 2 * z.pairs + z.unmatched.card = Finset.univ.card at hcount
  change z.haplotypes.card + z.pairs ≤ 2 * Finset.univ.card at hsize
  simp only [Finset.card_univ] at hcount hsize
  have hU : 2 * z.unmatched.card ≤ Fintype.card W := by
    have hi := incompatible_rows_lower_bound res nt (fun u : z.unmatched => (u : E))
      (fun u v huv => hind u.val u.property v.val v.property
        (fun heq => huv (Subtype.ext heq)))
    simpa only [Fintype.card_coe] using hi
  have hcounter : 2 * Fintype.card E ≤ Fintype.card W + 4 * z.pairs := by omega
  exact matching_approximation_arithmetic hsize hcounter
    (general_lbsha res nt hg hh bound) Fintype.card_pos

/-- An unconditional finite-resolution statement exported to Palomar. Its
witness is the executable `greedy` output. -/
theorem greedy_resolution_exists {E W J : Type*}
    [Fintype E] [LinearOrder E] [Fintype J] [Fintype W] [DecidableEq W] [Nonempty W]
    {g : E → Genotype J} {h : W → Haplotype J} {a b : E → W} {ell : Nat}
    (res : Resolves g h a b) (nt : Nontrivial g)
    (hg : Function.Injective g) (hh : Function.Injective h) (bound : ColumnBound g ell) :
    ∃ H : Finset (Haplotype J),
      (∀ e, ∃ u ∈ H, ∃ v ∈ H, blend u v = g e) ∧
      4 * H.card < (3 * ell + 4) * Fintype.card W := by
  refine ⟨(greedy g Finset.univ).haplotypes, ?_,
    greedy_resolution_approximation res nt hg hh bound⟩
  intro e
  exact (greedy_correct g Finset.univ).1 e (Finset.mem_univ e)

end HaplotypeCuts
