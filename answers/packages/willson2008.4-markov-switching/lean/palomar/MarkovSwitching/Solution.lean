module

public import MarkovSwitching.Main

public section

namespace MarkovSwitchingChallenge

open MarkovSwitching

theorem distinct_switches {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {A B : Finset (Fin n × Fin n)} (hA : IsSwitch N A) (hB : IsSwitch N B)
    (f : Fin n ≃ Fin n) (hf : ArcIso N N A B f) : A = B :=
  MarkovSwitching.distinct_switches N hN hA hB f hf

theorem unique_cut_alignment {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {A B : Finset (Fin n × Fin n)} {p q v : Fin n}
    (move : Reattached N A B p q v) (f : Fin n ≃ Fin n) (_hv : f v = v)
    (hf : ArcIso N N (A.erase (p, v)) (B.erase (q, v)) f) :
    ∀ u, f u = u :=
  MarkovSwitching.unique_cut_alignment N hN move f _hv hf

theorem parents_incomparable {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {p q v : Fin n} (hp : (p, v) ∈ N.arc) (hq : (q, v) ∈ N.arc) (hpq : p ≠ q) :
    ¬ Reaches N.arc p q ∧ ¬ Reaches N.arc q p :=
  MarkovSwitching.parents_incomparable N hN hp hq hpq

theorem choose_all_arcs {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    (u v : Fin n) : (u, v) ∈ N.arc ↔ ∃ s : Switch N, (u, v) ∈ s.val :=
  MarkovSwitching.choose_all_arcs N hN u v

theorem expose_arc {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {u v : Fin n} (e : (u, v) ∈ N.arc) :
    ∃ A : Finset (Fin n × Fin n), IsSwitch N A ∧ (u, v) ∈ A ∧
      (u ∈ N.X ∨ 2 ≤ (Children A u).card) ∧
      (v ∈ N.X ∨ 2 ≤ (Children A v).card) :=
  MarkovSwitching.expose_arc N hN e

theorem transition_support {m n : ℕ} (N : Network m n) (eps : ℝ)
    (hzero : 0 < eps) (hone : eps < 1) (hhybrid : (Hybrids N).Nonempty) (s t : Switch N) :
    0 < transition N eps s t ↔ s = t ∨
      ∃ v ∈ Hybrids N, ∀ w ∈ Hybrids N, w ≠ v → Parents s.val w = Parents t.val w :=
  MarkovSwitching.transition_support N eps hzero hone hhybrid s t

end MarkovSwitchingChallenge
