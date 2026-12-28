module
public import RMNetwork.Metric
public import RMNetwork.Hidden
public import RMNetwork.Candidates
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

open RMNetwork.Representation

lemma laws {n r q : ℕ} (N : Network n r) (hN : N.Valid) (alphabet : 2 ≤ q)
    (μ p : ℝ) (params : Admissible q μ p) :
    (∀ s, ∑ x : Pattern n q, emission N μ s x = 1) ∧
    ∀ s, ∀ x : Pattern n q, 0 ≤ emission N μ s x := by
  obtain ⟨a⟩ := representation N hN
  have g := fun s => emission_metric N a.A a.good a.live a.tips s (a.select s)
    (a.pick s) (a.arcs s) alphabet μ p params
  exact ⟨fun s => (g s).1,fun s => (g s).2.1⟩

theorem sizeIdentifies {n r t q k : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (M : Network n t) (hN : N.Valid) (hM : M.Valid)
    (μ p μ' p' : ℝ) (params : Admissible q μ p) (params' : Admissible q μ' p')
    (len : 2^r + 2^t ≤ k)
    (block : ∀ w : Word n q k,
       wordLaw N μ p (List.ofFn w) = wordLaw M μ' p' (List.ofFn w)) :
    N.Isomorphic M ∧ r = t ∧ μ = μ' ∧ (0 < r → p = p') := by
  obtain ⟨a⟩ := representation N hN
  obtain ⟨b⟩ := representation M hM
  obtain ⟨f,g,rate_eq⟩ := hidden_law N M μ p μ' p' params params'
    (laws N hN alphabet μ p params).1 (laws M hM alphabet μ' p' params').1 len block
  have s : a.A.Same b.A (rate q μ) (rate q μ') :=
    ⟨fun x => iff_of_true (a.used x) (b.used x),
      a.covers b alphabet params params' f,
      b.covers a alphabet params' params fun u => by
        obtain ⟨v,eq⟩ := g u
        exact ⟨v,eq.symm⟩⟩
  obtain ⟨eq,marks⟩ := Arbor.recover_scale a.good b.good (rate_pos alphabet params)
    (rate_pos alphabet params') s (a.hasShort taxa) (b.hasShort taxa)
  obtain ⟨iso,num⟩ := a.identify b taxa marks
  exact ⟨iso,num,rate_unique alphabet params params' eq,
    rate_eq (a.separate alphabet params) (b.separate alphabet params') num⟩

theorem shortIdentifies {n r t q k : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (M : Network n t) (hN : N.Valid) (hM : M.Valid)
    (μ p μ' p' : ℝ) (params : Admissible q μ p) (params' : Admissible q μ' p')
    (len : 2^(n-1) ≤ k)
    (block : ∀ w : Word n q k,
       wordLaw N μ p (List.ofFn w) = wordLaw M μ' p' (List.ofFn w)) :
    N.Isomorphic M ∧ r = t ∧ μ = μ' ∧ (0 < r → p = p') := by
  apply sizeIdentifies taxa alphabet N M hN hM μ p μ' p' params params' _ block
  have a := retic_limit N hN
  have b := retic_limit M hM
  calc
    _ ≤ 2^(n-2) + 2^(n-2) :=
      Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2^(n-1) := by rw [show n-1=n-2+1 by omega,pow_succ]; omega
    _ ≤ k := len

theorem blockIdentifies {n r t q : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (M : Network n t) (hN : N.Valid) (hM : M.Valid)
    (μ p μ' p' : ℝ) (params : Admissible q μ p) (params' : Admissible q μ' p')
    (block : ∀ w : Word n q (blockLength n),
       wordLaw N μ p (List.ofFn w) = wordLaw M μ' p' (List.ofFn w)) :
    N.Isomorphic M ∧ r = t ∧ μ = μ' ∧ (0 < r → p = p') := by
  apply shortIdentifies taxa alphabet N M hN hM μ p μ' p' params params' _ block
  unfold blockLength
  dsimp
  rw [Nat.mul_add, Nat.mul_one]
  omega

end RMNetwork
