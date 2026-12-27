module
public import CompleteMDC.Bridge
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

variable {A : Type} [DecidableEq A]

theorem oneCopy {I E : Type} [Fintype I] [Nonempty I] [Fintype E]
    (g : I → Tree A) (s : Tree A) (p : Tree A → ℕ)
    (J : Type) [Fintype J] (n : ℝ) (h K : ℕ) (hn : 1024 ≤ n)
    (total : (size s : ℝ) = 2*n) (power : size s = 2^(h+1))
    (all : ∀ i, complete (g i) s) (freq : onClades (frequencies n p (average g) J) s)
    (num : n^6 ≤ Fintype.card I)
    (simple : (Fintype.card E:ℝ) ≤ n^2) (hh : (h:ℝ)+1 ≤ 2*n)
    (bound : K ≤ 2*h*Fintype.card E)
    (u v z : E → A) (xs : E → List A) (D : E → ℕ)
    (f : E → Tree A) (form : ∀ e, f e = graft
      (.fork (.fork (.leaf (u e)) (.leaf (v e))) (.leaf (z e))) (singles (xs e)))
    (allF : ∀ e, complete (f e) s)
    (spans : disciplined p s → ∀ e C, C ∈ allEdges s →
      ¬({u e,v e,z e} : Finset A) ⊆ C)
    (arrange : disciplined p s → ∀ e, depth s {u e,v e} + D e = h+1) :
    (∑ i, (score (g i) s : ℝ)) + (∑ e, (score (f e) s : ℝ)) ≤
      Fintype.card I * ideal n (2*n) +
      Fintype.card E * (2*n*(h+1)-2*(2*n-1)-(h+1)) + ((K/2 : ℕ):ℝ) ↔
      disciplined p s ∧ 2*(∑ e, D e) ≤ K := by
  apply decideProfile g s p n _ _ _ K hn total all
    (allData n p _ J hn s total.le freq) (by positivity)
  · intro ok
    have a := graphScore s f (fun e => {u e,v e}) h D
      (fun e => signal s (u e) (v e) (z e) (xs e) (spans ok e) (f e) (form e) (allF e))
      (arrange ok)
    have ht := ((minimize s (h+1) power).2.mpr (perfect p s ok)).symm
    rw [ht,Nat.cast_mul,Nat.cast_add,Nat.cast_one,total] at a
    exact a
  have b : ((K/2 : ℕ):ℝ) ≤ (K:ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact_mod_cast Nat.div_mul_le_self K 2
  exact lt_of_le_of_lt (add_le_add le_rfl b)
    (dominate n _ _ _ _ hn num (by positivity) simple hh (by exact_mod_cast bound))

theorem oneGene (s g : Tree A) (xs : List A) (es : List (A × A))
    (m h Q M L d K : ℕ)
    (hit : covers g s) (miss : ∀ C ∈ allEdges s, ¬support g ⊆ C)
    (all : complete g s)
    (full : ∀ C ∈ allEdges s, ((bouquet es ++ singles xs).map (copies C)).sum = M*copies C g)
    (power : size s = 2^h)
    (q : Q = 2*(size s)^2+1) (u : M = Q*m*size s+Q)
    (repeats : (es.map fun e => depth s {e.1,e.2}).sum = Q*L)
    (hi : L ≤ m*size s)
    (shape : uniform s → L + d = m*h) (rangeK : K ≤ 2*(m*h)) :
    score (graft g (bouquet es ++ singles xs)) s + Q*(m*h) ≤
      M*(size s*h) + Q*(K/2) + 2*(size s)^2 ↔ uniform s ∧ 2*d ≤ K := by
  have a := multiCopy s g xs es M hit miss all full
  rw [repeats] at a
  obtain ⟨le,e⟩ := minimize s h power
  have b := residual g s all
  rw [budget (size s) m h Q M (levels s) L _ (score g s) d K q u
    (by omega) a le hi (fun p => shape (e.mp p.symm)) rangeK,eq_comm (a := levels s),e]

end CompleteMDC
