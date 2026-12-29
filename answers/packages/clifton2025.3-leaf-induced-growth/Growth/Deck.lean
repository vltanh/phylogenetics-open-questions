module
public import Growth.Basic
import Mathlib.Tactic
@[expose] public section
namespace LeafGrowth

theorem fork_comm (a b : ℕ) : fork a b = fork b a := by simp [fork, min_comm, max_comm]
theorem fork_pos (a b : ℕ) : 0 < fork a b := Nat.zero_lt_succ _
theorem fork_inj {a b c d : ℕ} (h : fork a b = fork c d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  have e := Nat.pair_eq_pair.mp (Nat.succ.inj h)
  rcases le_total a b with h₁ | h₁ <;> rcases le_total c d with h₂ | h₂ <;>
    simp_all
theorem mem_merge {A B : Finset ℕ} {k} : k ∈ merge A B ↔
    k ∈ A ∨ k ∈ B ∨ ∃ a ∈ A, ∃ b ∈ B, fork a b = k := by
  simp [merge, Finset.mem_product]
  aesop
theorem merge_comm (A B : Finset ℕ) : merge A B = merge B A := by
  ext k
  simp only [mem_merge]
  constructor <;> rintro (h|h|⟨a,ha,b,hb,h⟩)
  all_goals first | exact Or.inl h | exact Or.inr (Or.inl h) |
    exact Or.inr (Or.inr ⟨b,hb,a,ha,(fork_comm _ _).trans h⟩)
theorem leaf_mem (T : Tree) : 0 ∈ deck T := by
  induction T with
  | leaf => simp [deck]
  | node l r hl _ => exact mem_merge.mpr (.inl hl)
theorem children_mem {t : Tree} {a b} (h : fork a b ∈ deck t) : a ∈ deck t ∧ b ∈ deck t := by
  induction t with
  | leaf => simp [deck, Nat.ne_of_gt (fork_pos _ _)] at h
  | node l r hl hr =>
    rcases mem_merge.mp h with h|h|⟨u,hu,v,hv,e⟩
    · exact ⟨mem_merge.mpr (.inl (hl h).1), mem_merge.mpr (.inl (hl h).2)⟩
    · exact ⟨mem_merge.mpr (.inr (.inl (hr h).1)), mem_merge.mpr (.inr (.inl (hr h).2))⟩
    · rcases fork_inj e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨mem_merge.mpr (.inl hu), mem_merge.mpr (.inr (.inl hv))⟩
      · exact ⟨mem_merge.mpr (.inr (.inl hv)), mem_merge.mpr (.inl hu)⟩

theorem deck_cases {t : Tree} {k} (h : k ∈ deck t) :
    k = 0 ∨ ∃ a b, k = fork a b := by
  induction t with
  | leaf => exact .inl (by simpa [deck] using h)
  | node l r hl hr =>
    rcases mem_merge.mp h with h|h|⟨a,_,b,_,e⟩
    · exact hl h
    · exact hr h
    · exact .inr ⟨a,b,e.symm⟩

end LeafGrowth
