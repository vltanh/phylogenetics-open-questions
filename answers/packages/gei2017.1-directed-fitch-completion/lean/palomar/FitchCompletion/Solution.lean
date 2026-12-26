import FitchCompletion

namespace FitchCompletionChallenge
open FitchCompletion

theorem deepest_mark_characterization {V : Type} (T : MarkedTree V) (y : V) :
    ∃ q : List Nat, q <+: T.path y ∧ (q = [] ∨ q ∈ T.marks) ∧
      (∀ p ∈ T.marks, p <+: T.path y → p <+: q) ∧
      ∀ x, T.arc x y ↔ x ≠ y ∧ ¬ q <+: T.path x := by
  obtain ⟨q, hq, hm, hmax⟩ := deepest_mark T y
  exact ⟨q, hq, hm, hmax, fun x => arc_deepest T x y q hq hm hmax⟩

theorem anchor_chain {V : Type} (T : MarkedTree V) (a : V) :
    ∃ r : V → Nat, ∀ x y, x ≠ a → y ≠ a →
      ¬ T.arc a x → ¬ T.arc a y → T.arc x y → r x < r y := by
  exact anchor_rank T a

theorem forward_realization {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (S : Fin n → Bool) (r : Fin n → Nat)
    (hr : ∀ x y, S x = true → S y = true → G x y → r x < r y) :
    ∃ H : Digraph (Fin n ⊕ Fin M), Fitch H ∧
      (∀ x y, amplify G x y → H x y) ∧
      blockCost (vertices n M) (vertices n M) (amplify G) H ≤
        n*n+M*(n-selectedCount S) := by
  exact ⟨constructed S r, constructed_fitch S r,
    constructed_preserves G hT S r hr, constructed_cost_bound G S r⟩

theorem completion_extract {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      M*(n-selectedCount S) ≤ blockCost (vertices n M) (vertices n M) (amplify G) H := by
  exact FitchCompletion.completion_extract G H hF hsuper hM

theorem reduction_iff {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (k : Nat) (hk : k ≤ n) (hM : n*n < M) :
    TransitiveSubset G k ↔ Completion (@amplify n M G) (M*(n-k)+n*n) := by
  exact FitchCompletion.reduction_iff G hT k hk hM

theorem tournament_input {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G) :
    Tournament (@amplify n M G) := by
  exact amplify_tournament G hT

theorem vertex_certificate (n M : Nat) :
    (vertices n M).length = n+M ∧ (vertices n M).Nodup ∧
      ∀ x : Fin n ⊕ Fin M, x ∈ vertices n M := by
  exact FitchCompletion.vertex_certificate n M

theorem approximation_ratio {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M)
    (p a q t : Nat) (hp : 0 < p) (hscale : t*(n*n) ≤ M)
    (hcost : q * blockCost (vertices n M) (vertices n M) (amplify G) H ≤
      a*(M*p+n*n)) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      t*q*(n-selectedCount S) ≤ a*(t+1)*p := by
  exact FitchCompletion.approximation_ratio G H hF hsuper hM p a q t hp hscale hcost

end FitchCompletionChallenge
