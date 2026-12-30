module

public import LocusQuartets.RootCuts
public import LocusQuartets.RootSum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace LocusQuartets.Root

def Tree.mergers : Tree → ℕ
  | .leaf _ => 0
  | .join l r => l.mergers + r.mergers + 1

/-- A ranking specifies the chronological positions occupied by mergers
in the left subtree and a ranking within each subtree. The right subtree
takes the complementary positions. The root merger comes last. -/
def Tree.Ranking : Tree → Type
  | .leaf _ => Unit
  | .join l r =>
      {u : Finset (Fin (l.mergers + r.mergers)) // u.card = l.mergers} ×
        l.Ranking × r.Ranking

noncomputable instance Tree.rankingFintype (t : Tree) : Fintype t.Ranking := by
  induction t with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | join l r il ir =>
    rw [Tree.Ranking]
    infer_instance

theorem Tree.card_ranking (l r : Tree) :
    Fintype.card (Tree.join l r).Ranking =
      (l.mergers + r.mergers).choose l.mergers *
        (Fintype.card l.Ranking * Fintype.card r.Ranking) := by
  let e : (Tree.join l r).Ranking ≃
      {u : Finset (Fin (l.mergers + r.mergers)) // u.card = l.mergers} ×
        l.Ranking × r.Ranking := Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset_len,
    Fintype.card_fin]

theorem history_rank {m d : ℕ} {t : History} (h : t ∈ histories d m) :
    t.2.mergers + 1 = size m ∧ Fintype.card t.2.Ranking = t.1 := by
  induction d generalizing t m with
  | zero =>
    simp only [histories] at h
    split at h
    next hs =>
      rw [List.mem_singleton] at h
      subst t
      exact ⟨(beq_iff_eq.mp hs).symm, Fintype.card_unit⟩
    contradiction
  | succ d ih =>
    simp only [histories] at h
    split at h
    next hs =>
      rw [List.mem_singleton] at h
      subst t
      exact ⟨(beq_iff_eq.mp hs).symm, Fintype.card_unit⟩
    next =>
      obtain ⟨⟨a,b⟩, hab, ht⟩ := List.mem_flatMap.mp h
      obtain ⟨l, hl, ht'⟩ := List.mem_flatMap.mp ht
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht'
      obtain ⟨hlm, hlc⟩ := ih hl
      obtain ⟨hrm, hrc⟩ := ih hr
      have := cut_sizes hab
      dsimp only at hlm hrm
      change (l.2.join r.2).mergers + 1 = size m ∧
        Fintype.card (l.2.join r.2).Ranking = shuffles a b * l.1 * r.1
      rw [Tree.mergers, Tree.card_ranking, shuffles, hlc, hrc]
      rw [show l.2.mergers + r.2.mergers = size a + size b - 2 by omega,
        show l.2.mergers = size a - 1 by omega, Nat.mul_assoc]
      exact ⟨by omega, rfl⟩

/-- The depth bound in `histories` discards no history at the sample size. -/
theorem history_stable {m d : ℕ} (h : size m ≤ d + 1) :
    histories (d+1) m = histories d m := by
  induction d generalizing m with
  | zero =>
    by_cases hs : size m = 1
    · simp [histories, hs]
    have hempty : cuts m = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨a,b⟩ hm
      have := cut_sizes hm
      omega
    simp [histories, hempty, hs]
  | succ d ih =>
    conv_lhs => rw [histories]
    conv_rhs => rw [histories]
    split
    · rfl
    · apply List.flatMap_congr
      rintro ⟨a,b⟩ hab
      have := cut_sizes hab
      dsimp only
      rw [ih (m := a) (by omega), ih (m := b) (by omega)]

/-- The multiplicities in the vote sum count individual rankings. -/
theorem votes_rankings (p : Pattern) (agg : Bool) (s : Split) (m : ℕ) :
    votes p agg s m =
      ((histories (size m - 1) m).map (fun t =>
        ∑ _ : t.2.Ranking, score p agg s t.2 0 1)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [Finset.sum_const, Finset.card_univ, (history_rank ht).2, smul_eq_mul]

end LocusQuartets.Root
