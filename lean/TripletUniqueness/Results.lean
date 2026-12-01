module
public import TripletUniqueness.Defs
public section

namespace TripletUniqueness

theorem unbounded_witnesses (X : Taxa) (P Q : Profile) (k : Nat) (hk : 2 ≤ k)
    (hn : 3 ≤ X.card) (N : Network) (hw : Witness k X P Q N) :
    ∃ G : Nat → Network, (∀ i, Witness k X P Q (G i) ∧ SameTrees X N (G i)) ∧
      ∀ i j, Iso X (G i) (G j) → i = j := by
  sorry

theorem reduced_uncapped (X : Taxa) (P : Profile) (hn : 3 ≤ X.card) (N : Network)
    (hr : Reduced N) (hl : N.legal X) (hp : ∀ t ∈ P, N.displays t) :
    ∃ G : Nat → Network, (∀ i, Reduced (G i) ∧ (G i).legal X ∧ ∀ t ∈ P, (G i).displays t) ∧
      ∀ i j, Iso X (G i) (G j) → i = j := by
  sorry

theorem triangle_count (X : Taxa) (M : Network) (hl : M.legal X)
    (hk : M.levelAtMost 1) (hr : Reduced M) :
    Representatives X (fun N => N.legal X ∧ N.levelAtMost 1 ∧ Fiber X M N)
      (3^(splits M).card) := by
  sorry

theorem triangle_tree_sets (X : Taxa) (M N : Network) (hm : M.legal X)
    (hn : N.legal X) (h : Fiber X M N) : SameTrees X M N := by
  sorry

theorem full_characterization (X : Taxa) (M : Network) (hn : 3 ≤ X.card)
    (hl : M.legal X) (hk : M.levelAtMost 1) :
    (∀ N, Witness 1 X (displayed X M) ∅ N → Iso X N M) ↔
    Outwards M ∧ splits M = ∅ := by
  sorry

theorem reduced_size (X : Taxa) (k : Nat) (N : Network) (hl : N.legal X)
    (hk : N.levelAtMost k) (hr : Reduced N) :
    N.vertices.card ≤ 2*X.card - 1 + k*(X.card-1) := by
  sorry

theorem reduced_count (X : Taxa) (k : Nat) (P Q : Profile)
    (hp : WellFormed X P) (hq : WellFormed X Q) :
    (reducedCodes k X P Q).Finite ∧
    Representatives X (fun N => Reduced N ∧ Witness k X P Q N) (reducedCodes k X P Q).ncard := by
  sorry

theorem positive_recurrence (literal : Bool) (X : Taxa) (T : Profile)
    (hne : X.Nonempty) (hw : WellFormed X T) :
    Representatives X (fun N => Witness 1 X T ∅ N ∧ (literal = true ∨ Reduced N))
      (netCount literal T X.card X) := by
  sorry

end TripletUniqueness
