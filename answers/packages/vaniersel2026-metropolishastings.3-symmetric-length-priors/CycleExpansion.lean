module

public import AtomicBounds
public import QuarticDefect
public import EvenSupport

@[expose] public section

open Finset

namespace LengthPriors

variable {E V ι G : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
variable [Group G] [Fintype G] [MulAction G E] [MulAction G V]

private noncomputable def fixedFactor (p : Equiv.Perm E) (atom : ι → ℝ) : ℝ :=
  (p.cycleType.map (fun k => ∑' i, atom i ^ k)).prod

private theorem fixedFactor_nonneg (p : Equiv.Perm E) (atom : ι → ℝ) (pos : ∀ i, 0 ≤ atom i) :
    0 ≤ fixedFactor p atom := by
  apply Multiset.prod_nonneg
  intro x hx
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hx
  exact tsum_nonneg fun i => pow_nonneg (pos i) k

/-- The full mixed-iid sum of fixed probabilities, with the contributions from six
and eight moved arcs extracted. Equalities with graph motifs are proved in GridDefect and
QuarticDefect. The 2-group hypothesis applies to the automorphism groups of binary networks. -/
theorem mixed_cycle_expansion (N : ArcChart V E)
    (tail : ∀ g : G, ∀ e, N.tail (g • e) = g • N.tail e)
    (head : ∀ g : G, ∀ e, N.head (g • e) = g • N.head e)
    (degree : ∀ g : G, ∀ v : V, g • v ≠ v → (incident N v).card = 3)
    (faith : ∀ g : G, g ≠ 1 → ∃ v : V, g • v ≠ v)
    (twoGroup : IsPGroup 2 G)
    (atom : ι → ℝ) (pos : ∀ i, 0 ≤ atom i) (summ : Summable atom) (unit : ∑' i, atom i ≤ 1) :
    let c := ∑' i, atom i ^ 2
    let supportSize := fun g : G => (arcPerm (E := E) g).support.card
    let t := (univ.filter fun g => supportSize g = 6).card
    let u := (univ.filter fun g => supportSize g = 8).card
    ∃ remainder : ℝ, 0 ≤ remainder ∧ remainder ≤ (Fintype.card G - 1 - t - u : ℕ) * c^5 ∧
      (∑ g : G, ((arcPerm (E := E) g).cycleType.map (fun k => ∑' i, atom i^k)).prod) =
        1 + t*c^3 + u*c^4 + remainder := by
  classical
  dsimp only
  let P := fun g : G => arcPerm (E := E) g
  let s := fun g : G => (P g).support.card
  let w := fun g : G => fixedFactor (P g) atom
  let c := ∑' i, atom i^2
  let H := univ.filter fun g : G => 10 ≤ s g
  have one : P 1 = 1 := by ext e; exact one_smul G e
  have oneSize : s 1 = 0 := by simp [s,one]
  have oneWeight : w 1 = 1 := by simp [w,one,fixedFactor]
  have split (g : G) (ne : g ≠ 1) : s g = 6 ∨ s g = 8 ∨ 10 ≤ s g := by
    obtain ⟨v,moves⟩ := faith g ne
    obtain ⟨six,sub⟩ := moved_pair N tail head degree g v moves
    have low : 6 ≤ s g := six ▸ Finset.card_le_card sub
    exact support_six_eight_or_ten twoGroup g low
  have small (g : G) (low : s g < 9) : w g = c ^ (P g).cycleType.card ∧
      s g = 2*(P g).cycleType.card := by
    have square := involutive_arcs N tail head g (small_support_involutive N tail head degree g low)
    exact ⟨atomic_cycle_involution (P g) atom square,support_even_of_square square⟩
  have indicator (g : G) : (1 : ℕ) = (if g = 1 then 1 else 0) +
      (if s g = 6 then 1 else 0) + (if s g = 8 then 1 else 0) +
      (if 10 ≤ s g then 1 else 0) := by
    by_cases id : g = 1
    · subst g; simp [oneSize]
    rcases split g id with six | eight | high
    · simp [id,six]
    · simp [id,eight]
    · simp [id,high,show s g ≠ 6 by omega,show s g ≠ 8 by omega]
  have partition := sum_congr (s₁ := (univ : Finset G)) rfl (fun g _ => indicator g)
  simp only [sum_add_distrib] at partition
  simp at partition
  have count : H.card = Fintype.card G - 1 - (univ.filter fun g => s g = 6).card -
      (univ.filter fun g => s g = 8).card := by dsimp [H]; omega
  refine ⟨∑ g ∈ H, w g, sum_nonneg (fun g _ => fixedFactor_nonneg (P g) atom pos),?_,?_⟩
  · calc
      ∑ g ∈ H, w g ≤ ∑ _g ∈ H, c^5 := sum_le_sum fun g hg =>
        atomic_cycle_bound_ten (P g) atom pos summ unit (mem_filter.mp hg).2
      _ = _ := by simp [count,c,s,P]
  · have decomp (g : G) : w g = (if g = 1 then 1 else 0) +
        (if s g = 6 then c^3 else 0) + (if s g = 8 then c^4 else 0) +
        (if 10 ≤ s g then w g else 0) := by
      by_cases id : g = 1
      · subst g; simp [oneSize,oneWeight]
      rcases split g id with six | eight | high
      · obtain ⟨eq,cnt⟩ := small g (by omega)
        simpa [id,six,show (P g).cycleType.card = 3 by omega] using eq
      · obtain ⟨eq,cnt⟩ := small g (by omega)
        simpa [id,eight,show (P g).cycleType.card = 4 by omega] using eq
      · simp [id,high,show s g ≠ 6 by omega,show s g ≠ 8 by omega]
    change (∑ g : G, w g) = _
    rw [sum_congr rfl (fun g _ => decomp g)]
    simp only [sum_add_distrib]
    simp [← sum_filter,H,c,s,P]

end LengthPriors
