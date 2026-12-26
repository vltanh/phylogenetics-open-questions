module

public import CanonicalBinet.Results

public section

namespace CanonicalBinetChallenge

open CanonicalBinet

theorem rootAut_isPGroup {n : ℕ} (M : Net n) (reach : ∀ v, Reach M.edge M.root v)
    (degree : ∀ v, deg (M.edge v) ≤ 2) : IsPGroup 2 (rootAut M) :=
  CanonicalBinet.rootAut_isPGroup M reach degree

theorem binary_symmetries_necessary {n : ℕ} (M : Net n) (binary : M.Binary)
    (H : Subgroup (Equiv.Perm (Fin n))) (lifts : ∀ p ∈ H, Lift M M p) :
    ∃ a : ℕ, Nat.card H = 2 ^ a :=
  CanonicalBinet.binary_symmetries_necessary M binary H lifts

theorem three_taxon_obstruction (M : Net 3) (binary : M.Binary) :
    ¬ ∀ p : Equiv.Perm (Fin 3), Lift M M p :=
  CanonicalBinet.three_taxon_obstruction M binary

theorem odd_part_divides_orbits {n : ℕ} (B : Data n) :
    ∃ d a : ℕ, Odd d ∧ groupSize B = d * 2 ^ a ∧
      ∀ M, M.Binary → d ∣ orbitSize B M :=
  CanonicalBinet.odd_part_divides_orbits B

theorem least_orbit_of_sylow_display {n : ℕ} (B : Data n)
    (P : Sylow 2 (profileAut B)) (M : Net n) (binary : BinaryDisplay B M)
    (lifts : ∀ p ∈ (P : Subgroup (profileAut B)), Lift M M p) :
    Odd (orbitSize B M) ∧
      groupSize B = orbitSize B M * 2 ^ (Nat.card (profileAut B)).factorization 2 ∧
      ∀ N, BinaryDisplay B N → orbitSize B M ∣ orbitSize B N :=
  CanonicalBinet.least_orbit_of_sylow_display B P M binary lifts

end CanonicalBinetChallenge
