module

public import RepresentativeLadder

@[expose] public section

namespace RepresentativeLadderChallenge

open RepresentativeLadder Finset

theorem two_early_one_late {s : ℕ} (early late : Fin s → ℕ)
    (hc : ∀ t, 0 < early t) (he : ∀ t, 0 < late t)
    (i j k : Fin s) (different : i ≠ j) (a b c : ℕ)
    (ha : a < early i) (hb : b < early j) (hx : c < late k) :
    AllThree early late (earlyLeaf i a) (earlyLeaf j b) (lateLeaf k c) := by
  exact RepresentativeLadder.two_early_one_late early late hc he i j k different a b c ha hb hx

theorem one_early_two_late {s : ℕ} (early late : Fin s → ℕ)
    (hc : ∀ t, 0 < early t) (he : ∀ t, 0 < late t)
    (i j k : Fin s) (ordered : j < k) (a b c : ℕ)
    (ha : a < early i) (hb : b < late j) (hx : c < late k) :
    AllThree early late (earlyLeaf i a) (lateLeaf j b) (lateLeaf k c) := by
  exact RepresentativeLadder.one_early_two_late early late hc he i j k ordered a b c ha hb hx

theorem late_adjacent_pairs {s : ℕ} (early late : Fin s → ℕ)
    (hc : ∀ t, 0 < early t) (he : ∀ t, 0 < late t)
    (i j k : Fin s) (hij : i < j) (hjk : j < k) (a b c : ℕ)
    (ha : a < late i) (hb : b < late j) (hx : c < late k) :
    Displays s early late (lateLeaf i a) (lateLeaf j b) (lateLeaf k c) ∧
    Displays s early late (lateLeaf j b) (lateLeaf k c) (lateLeaf i a) := by
  exact RepresentativeLadder.late_adjacent_pairs early late hc he i j k hij hjk a b c ha hb hx

theorem relabelling_lower_bound {n : ℕ} (size : 3 ≤ n)
    (cert : Fin n → Fin n → Fin n → Bool) (rows : List (WeightedTriple n)) :
    ∃ label : Equiv.Perm (Fin n),
      n * (n - 1) * (n - 2) * coveredWeight cert rows label ≥
        orderedCount cert * totalWeight rows := by
  exact RepresentativeLadder.relabelling_lower_bound size cert rows

theorem conditional_choice {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β]
    (classOf : α → β) (score : α → ℕ) :
    ∃ b : β, (Finset.univ.filter (fun a => classOf a = b)).Nonempty ∧
      Fintype.card α * (∑ a ∈ Finset.univ.filter (fun a => classOf a = b), score a) ≥
        (Finset.univ.filter (fun a => classOf a = b)).card * ∑ a, score a := by
  exact RepresentativeLadder.conditional_choice classOf score

theorem missing_pair {V X : Type} [Fintype V] (G : Network V X) (g : Normal G) :
    ∃ a b : X, a ≠ b ∧ ∀ c, ¬ shows G a b c ∧ ¬ shows G b a c := by
  exact RepresentativeLadder.missing_pair G g

theorem fan_normal {n : ℕ} {X : Type} (lab : X ≃ Taxa n) : Normal (fan lab) := by
  exact RepresentativeLadder.fan_normal lab

theorem fan_switch {n : ℕ} {X : Type} (lab : X ≃ Taxa n) (f : Fin n → Bool) :
    Switching (fan lab) (switched f) := by
  exact RepresentativeLadder.fan_switch lab f

theorem zone_iff {n : ℕ} (f : Fin n → Bool) (b : Bool) (x : Taxa n) :
    below (switched f) (.arm b 0) (taxon x) ↔ b = bank f x := by
  exact RepresentativeLadder.zone_iff f b x

theorem fan_shows {n : ℕ} {X : Type} (lab : X ≃ Taxa n) (a b c : X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ok : ¬ samePair (lab.symm (.inl false)) (lab.symm (.inl true)) a b) :
    shows (fan lab) a b c := by
  exact RepresentativeLadder.fan_shows lab a b c hab hac hbc ok

theorem fan_exact {n : ℕ} {X : Type} (lab : X ≃ Taxa n) (a b c : X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    shows (fan lab) a b c ↔ ¬ samePair (lab.symm (.inl false)) (lab.symm (.inl true)) a b := by
  exact RepresentativeLadder.fan_exact lab a b c hab hac hbc

theorem choose_ports {n : ℕ} (a b : Fin (n+2)) (ne : a ≠ b) :
    ∃ lab : Fin (n+2) ≃ Taxa n, lab.symm (.inl false) = a ∧ lab.symm (.inl true) = b := by
  exact RepresentativeLadder.choose_ports a b ne

theorem pair_bound {n : ℕ} {V : Type} [Fintype V] (G : Network V (Fin n))
    (hg : Normal G) :
    ∃ u v : Fin n, u ≠ v ∧ ∀ rows, netScore G rows + lost u v rows ≤ totalWeight rows := by
  exact RepresentativeLadder.pair_bound G hg

theorem fan_score {n : ℕ} (lab : Fin (n+2) ≃ Taxa n)
    (rows : List (WeightedTriple (n+2))) :
    netScore (fan lab) rows + lost (lab.symm (.inl false)) (lab.symm (.inl true)) rows =
      totalWeight rows := by
  exact RepresentativeLadder.fan_score lab rows

theorem pair_minimum {n : ℕ} (rows : List (WeightedTriple (n+2))) :
    ∃ u v, u ≠ v ∧ ∀ x y, x ≠ y → lost u v rows ≤ lost x y rows := by
  exact RepresentativeLadder.pair_minimum rows

theorem pair_mass {n : ℕ} (rows : List (WeightedTriple n)) :
    (∑ u : Fin n, ∑ v : Fin n, lost u v rows) = 2 * totalWeight rows := by
  exact RepresentativeLadder.pair_mass rows

theorem mean_bound {n : ℕ} (rows : List (WeightedTriple n)) (u v : Fin n)
    (hm : ∀ x y, x ≠ y → lost u v rows ≤ lost x y rows) :
    n * (n-1) * lost u v rows ≤ 2 * totalWeight rows := by
  exact RepresentativeLadder.mean_bound rows u v hm

theorem optimal_at {n : ℕ} (rows : List (WeightedTriple (n+2)))
    (u v : Fin (n+2)) (ne : u ≠ v)
    (hm : ∀ x y, x ≠ y → lost u v rows ≤ lost x y rows) :
    ∃ lab : Fin (n+2) ≃ Taxa n, Normal (fan lab) ∧
      netScore (fan lab) rows + lost u v rows = totalWeight rows ∧
      (∀ (V : Type) [Fintype V] (G : Network V (Fin (n+2))), Normal G →
        netScore G rows ≤ netScore (fan lab) rows) ∧
      ((n+2)*(n+1)-2)*totalWeight rows ≤ (n+2)*(n+1)*netScore (fan lab) rows := by
  exact RepresentativeLadder.optimal_at rows u v ne hm

theorem optimal_exists {n : ℕ} (rows : List (WeightedTriple (n+2))) :
    ∃ lab : Fin (n+2) ≃ Taxa n, Normal (fan lab) ∧
      ∀ (V : Type) [Fintype V] (G : Network V (Fin (n+2))), Normal G →
        netScore G rows ≤ netScore (fan lab) rows := by
  exact RepresentativeLadder.optimal_exists rows

theorem coverage_iff {n : ℕ} (rows : List (WeightedTriple (n+2))) :
    (∃ (V : Type) (_ : Fintype V) (G : Network V (Fin (n+2))),
      Normal G ∧ netScore G rows = totalWeight rows) ↔
    ∃ u v, u ≠ v ∧ lost u v rows = 0 := by
  exact RepresentativeLadder.coverage_iff rows

theorem sharp_when_uniform {n : ℕ} (rows : List (WeightedTriple (n+2)))
    (mass : ℕ) (h : ∀ u v, u ≠ v → lost u v rows = mass) :
    ∃ lab : Fin (n+2) ≃ Taxa n, Normal (fan lab) ∧
      netScore (fan lab) rows + mass = totalWeight rows ∧
      ∀ (V : Type) [Fintype V] (G : Network V (Fin (n+2))), Normal G →
        netScore G rows + mass ≤ totalWeight rows := by
  exact RepresentativeLadder.sharp_when_uniform rows mass h

theorem group_switch {r : ℕ} {X : Type} (group : X → Taxa r)
    (a b c : X) (hab : group a ≠ group b) (hac : group a ≠ group c)
    (hbc : group b ≠ group c)
    (ok : ¬ samePair (.inl false) (.inl true) (group a) (group b)) :
    shows (fan (Equiv.refl (Taxa r))) (group a) (group b) (group c) := by
  exact RepresentativeLadder.group_switch group a b c hab hac hbc ok

theorem collisions (r t : ℕ) (d : Fin r → ℕ) (total : ∑ i, d i = t)
    (balanced : ∀ i, r * (d i - 1) ≤ t) :
    r * (∑ i, d i * (d i - 1)) ≤ t*t := by
  exact RepresentativeLadder.collisions r t d total balanced

theorem cap_bound (r t : ℕ) (d : Fin r → ℕ) (total : ∑ i, d i = t)
    (balanced : ∀ i, r * (d i - 1) ≤ t) (hr : r ≤ t) :
    r * (t + t * (∑ i, d i * (d i - 1))) ≤ (t+2)*(t+1)*t := by
  exact RepresentativeLadder.cap_bound r t d total balanced hr

theorem grouped_count (t different : ℕ) (hd : different ≤ t.choose 3 + 2*t.choose 2) :
    ((t+2).choose 3 + 2*different + t) +
      (2*(t.choose 3 + 2*t.choose 2 - different) + t) = 3*(t+2).choose 3 := by
  exact RepresentativeLadder.grouped_count t different hd

end RepresentativeLadderChallenge
