module
public import TripletUniqueness.Results
public section

namespace TripletUniquenessChallenge
open TripletUniqueness

theorem unbounded_witnesses (X : Taxa) (P Q : Profile) (k : Nat) (hk : 2 ≤ k)
    (hn : 3 ≤ X.card) (N : Network) (hw : Witness k X P Q N) :
    ∃ G : Nat → Network, (∀ i, Witness k X P Q (G i) ∧ SameTrees X N (G i)) ∧
      ∀ i j, Iso X (G i) (G j) → i = j :=
  TripletUniqueness.unbounded_witnesses X P Q k hk hn N hw

theorem reduced_uncapped (X : Taxa) (P : Profile) (hn : 3 ≤ X.card) (N : Network)
    (hr : Reduced N) (hl : N.legal X) (hp : ∀ t ∈ P, N.displays t) :
    ∃ G : Nat → Network, (∀ i, Reduced (G i) ∧ (G i).legal X ∧ ∀ t ∈ P, (G i).displays t) ∧
      ∀ i j, Iso X (G i) (G j) → i = j :=
  TripletUniqueness.reduced_uncapped X P hn N hr hl hp

theorem triangle_count (X : Taxa) (M : Network) (hl : M.legal X)
    (hk : M.levelAtMost 1) (hr : Reduced M) :
    Representatives X (fun N => N.legal X ∧ N.levelAtMost 1 ∧ Fiber X M N)
      (3^(splits M).card) :=
  TripletUniqueness.triangle_count X M hl hk hr

theorem triangle_tree_sets (X : Taxa) (M N : Network) (hm : M.legal X)
    (hn : N.legal X) (h : Fiber X M N) : SameTrees X M N :=
  TripletUniqueness.triangle_tree_sets X M N hm hn h

theorem full_characterization (X : Taxa) (M : Network) (hn : 3 ≤ X.card)
    (hl : M.legal X) (hk : M.levelAtMost 1) :
    (∀ N, Witness 1 X (displayed X M) ∅ N → Iso X N M) ↔
    Outwards M ∧ splits M = ∅ :=
  TripletUniqueness.full_characterization X M hn hl hk

theorem reduced_size (X : Taxa) (k : Nat) (N : Network) (hl : N.legal X)
    (hk : N.levelAtMost k) (hr : Reduced N) :
    N.vertices.card ≤ 2*X.card - 1 + k*(X.card-1) :=
  TripletUniqueness.reduced_size X k N hl hk hr

theorem reduced_count (X : Taxa) (k : Nat) (P Q : Profile)
    (hp : WellFormed X P) (hq : WellFormed X Q) :
    (reducedCodes k X P Q).Finite ∧
    Representatives X (fun N => Reduced N ∧ Witness k X P Q N) (reducedCodes k X P Q).ncard :=
  TripletUniqueness.reduced_count X k P Q hp hq

theorem positive_recurrence (literal : Bool) (X : Taxa) (T : Profile)
    (hne : X.Nonempty) (hw : WellFormed X T) :
    Representatives X (fun N => Witness 1 X T ∅ N ∧ (literal = true ∨ Reduced N))
      (netCount literal T X.card X) :=
  TripletUniqueness.positive_recurrence literal X T hne hw

end TripletUniquenessChallenge
