import MarkovSwitching.Defs

set_option autoImplicit false

open scoped BigOperators

namespace MarkovSwitchingChallenge

open MarkovSwitching

theorem distinct_switches {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {A B : Finset (Fin n × Fin n)} (hA : IsSwitch N A) (hB : IsSwitch N B)
    (f : Fin n ≃ Fin n) (hf : ArcIso N N A B f) : A = B :=
  sorry

theorem expose_arc {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {u v : Fin n} (e : (u, v) ∈ N.arc) :
    ∃ A : Finset (Fin n × Fin n), IsSwitch N A ∧ (u, v) ∈ A ∧
      (u ∈ N.X ∨ 2 ≤ (Children A u).card) ∧
      (v ∈ N.X ∨ 2 ≤ (Children A v).card) :=
  sorry

theorem opposite_sign_rows {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {A B : Finset (Fin n × Fin n)} {p q v : Fin n}
    (move : Reattached N A B p q v) (a : Fin n) (ha : a ∈ N.X) :
    a ∈ Desc N A v ↔
      (∃ b ∈ N.X, H A a b < H B a b) ∧
      (∃ c ∈ N.X, H B a c < H A a c) :=
  sorry

theorem highest_with_descendants {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {A B : Finset (Fin n × Fin n)} {p q v : Fin n}
    (move : Reattached N A B p q v) {w : Fin n}
    (hw : Desc N A w = Desc N A v) : Reaches A v w :=
  sorry

theorem unique_cut_alignment {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {A B : Finset (Fin n × Fin n)} {p q v : Fin n}
    (move : Reattached N A B p q v) (f : Fin n ≃ Fin n) (hv : f v = v)
    (hf : ArcIso N N (A.erase (p, v)) (B.erase (q, v)) f) :
    ∀ u, f u = u :=
  sorry

theorem choose_all_arcs {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    (u v : Fin n) : (u, v) ∈ N.arc ↔ ∃ s : Switch N, (u, v) ∈ s.val :=
  sorry

theorem switch_count_bound {m n : ℕ} (N : Network m n) (hN : BaseNormal N) :
    (switches N).card ≤ (m - 1) ^ (m - 1) :=
  sorry

theorem network_from_block {m n k : ℕ} (N : Network m n) (M : Network m k)
    (hN : BaseNormal N) (hM : BaseNormal M) (root : N.rootName = M.rootName)
    (rho sigma eps eta : ℝ) (hrho : 0 < rho ∧ rho < 1) (hsigma : 0 < sigma ∧ sigma < 1)
    (heps : 0 < eps ∧ eps < 1) (heta : 0 < eta ∧ eta < 1)
    (same : ∀ y : List (ObservedColumn m), y.length = blockBound m →
      wordLaw N rho eps y = wordLaw M sigma eta y) :
    (∃ f : Fin n ≃ Fin k, ArcIso N M N.arc M.arc f) ∧
    (N.arc.Nonempty → rho = sigma) :=
  sorry

end MarkovSwitchingChallenge
