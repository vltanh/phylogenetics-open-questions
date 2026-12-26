import OwnedDCM.Defs

namespace OwnedDCMChallenge

open OwnedDCM
open scoped BigOperators

theorem committed_values_are_reference {J V : Type} [DecidableEq J]
    (D : OwnedDCM.Graph J V) (epoch : ℕ) (s : State D) (ref : J → V)
    (h : Reference D ref)
    (trace : Relation.ReflTransGen (Step D epoch) (initial D) s) :
    Consistent s ref := by
  sorry

theorem fair_epoch_completion {J V : Type} [DecidableEq J]
    (D : OwnedDCM.Graph J V) (epoch : ℕ) (f : ℕ → State D) (ref : J → V)
    (acyclic : D.Acyclic) (h : Reference D ref)
    (start : f 0 = initial D) (step : ∀ t, Step D epoch (f t) (f (t+1)))
    (progress : Fair f) (j : J) :
    ∃ t, (f t).result j = some (ref j) := by
  sorry

theorem duplicate_slot_idempotent {J V : Type} [DecidableEq J]
    (D : OwnedDCM.Graph J V) (s : State D) (k : Slot D) (a b : V) :
    writeSlot (writeSlot s k a) k b = writeSlot s k a := by
  sorry

theorem cut_traffic_conservation {J : Type} {P : ℕ}
    (o : J → Fin P) (E : List (Dependency J)) :
    (∑ rank : Fin P, rankTraffic o E rank) = 2 * cutVolume o E := by
  sorry

theorem owner_incidence_bound {J : Type} [Fintype J] [DecidableEq J] {P : ℕ}
    (o : J → Fin P) (E : List (Dependency J)) (rank : Fin P) :
    rankTraffic o E rank ≤ ∑ v : J, if o v = rank then taskWeight E v else 0 := by
  sorry

theorem numeric_portfolio_associative (a b c : ℕ × ℕ) :
    chooseScore (chooseScore a b) c = chooseScore a (chooseScore b c) := by
  sorry

theorem private_comb_distinguishes_order {J : Type} [DecidableEq J]
    (base : J) (xs ys : List J)
    (xu : xs.Nodup) (yu : ys.Nodup) (xb : base ∉ xs) (yb : base ∉ ys)
    (same : combClades base xs = combClades base ys) : xs = ys := by
  sorry

theorem transcript_capacity (m bits : ℕ)
    (encode : Equiv.Perm (Fin m) → Fin (2^bits))
    (h : Function.Injective encode) :
    m.factorial ≤ 2^bits := by
  sorry

end OwnedDCMChallenge
