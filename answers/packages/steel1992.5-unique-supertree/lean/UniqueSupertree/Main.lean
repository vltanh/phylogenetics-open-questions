module
public import UniqueSupertree.Defs
public noncomputable section
namespace UniqueSupertree

theorem profile_characterization (X : Labels) (r : ℕ) (P : Finset Observation)
    (hr : r ∈ X) (hn : 4 ≤ X.card) (hp : ∀ s ∈ P, s.valid X) :
    (∃! H, Tree (X.erase r) H ∧ ∀ s ∈ P, resolves X H s) ↔
      (∃ H, Binary (X.erase r) H ∧ (∀ q ∈ quartetProfile P X, displays H q) ∧
        distinguished X H (quartetProfile P X)) ∧
        (∃! G, minimalRestricted (quartetProfile P X) G) := by
  sorry

theorem rooted_alternatives (X : Labels) (r : ℕ) (H : Hierarchy) (q : Quartet)
    (hr : r ∈ X) (ht : Tree (X.erase r) H) (hq : q.valid X) :
    displays H q ↔ ∃ b, ∀ t ∈ options q r b, hasTriple H t := by
  sorry

theorem branch_count (r : ℕ) (Q : Finset Quartet) :
    Fintype.card ({q // q ∈ exceptional r Q} → Bool) = 2 ^ (exceptional r Q).card := by
  simp

theorem build_cut_criterion (U : Labels) (R : Finset Triple)
    (ht : ∀ t ∈ R, t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.b ≠ t.c) :
    build U R U.card ↔ buildable U R := by
  sorry

theorem feasibility (X : Labels) (r : ℕ) (Q : Finset Quartet) (R : Finset Triple)
    (hr : r ∈ X) (hn : 3 ≤ X.card) (hq : ∀ q ∈ Q, q.valid X)
    (hR : ∀ t ∈ R, t.a ∈ X.erase r ∧ t.b ∈ X.erase r ∧ t.c ∈ X.erase r ∧
      t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.b ≠ t.c) :
    feasible (X.erase r) r Q R ↔ ∃ H, Binary (X.erase r) H ∧
      (∀ q ∈ Q, displays H q) ∧ ∀ t ∈ R, hasTriple H t := by
  sorry

theorem insertion_count (U : Labels) (H : Hierarchy) (h : Binary U H) (x : ℕ) (hx : x ∉ U) :
    (H.image (fun C => attach H C x)).card = 2 * U.card - 1 := by
  sorry

theorem enumerate_exactly_once (X : Labels) (r x : ℕ) (xs : List ℕ) (Q : Finset Quartet)
    (hr : r ∈ X) (hn : 3 ≤ X.card) (hq : ∀ q ∈ Q, q.valid X)
    (hord : (x :: xs).Nodup) (hset : (x :: xs).toFinset = X.erase r) :
    let output := enumerate (X.erase r) r Q {x} {{x}} xs
    output.Nodup ∧ ∀ H, H ∈ output ↔ Binary (X.erase r) H ∧ ∀ q ∈ Q, displays H q := by
  sorry

theorem delay_calls (X : Labels) (r x : ℕ) (xs : List ℕ) (Q : Finset Quartet)
    (hr : r ∈ X) (hn : 3 ≤ X.card) (hq : ∀ q ∈ Q, q.valid X)
    (hord : (x :: xs).Nodup) (hset : (x :: xs).toFinset = X.erase r)
    (i : ℕ) (before after : List (Option Hierarchy))
    (hseg : trace (X.erase r) r Q {x} {{x}} xs =
      before ++ List.replicate i none ++ after) :
    i ≤ 4 * (X.card + 1)^2 := by
  sorry

end UniqueSupertree
