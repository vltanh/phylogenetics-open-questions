module
public import RMNetwork.Reconstruct
public import RMNetwork.Bridge
public import RMNetwork.Emission
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Representation

variable {n r t q : ℕ} {N : Network n r} {M : Network n t} {μ p μ' p' : ℝ}

def rate (q : ℕ) (μ : ℝ) := -Real.log (1 - q * μ)

private lemma range_rate (alphabet : 2 ≤ q) (h : Admissible q μ p) :
    0 < 1 - (q : ℝ) * μ ∧ 1 - (q : ℝ) * μ < 1 := by
  have qt : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact ⟨sub_pos.mpr (by rw [mul_comm]; exact (lt_div_iff₀ qt).mp h.2.1),
    sub_lt_self _ (mul_pos qt h.1)⟩

lemma rate_pos (alphabet : 2 ≤ q) (h : Admissible q μ p) : 0 < rate q μ :=
  neg_pos.mpr (Real.log_neg (range_rate alphabet h).1 (range_rate alphabet h).2)

lemma rate_unique (alphabet : 2 ≤ q) (h : Admissible q μ p) (g : Admissible q μ' p')
    (e : rate q μ = rate q μ') : μ = μ' := by
  have l := Real.log_injOn_pos (range_rate alphabet h).1 (range_rate alphabet g).1
    (neg_injective e)
  have qt : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact mul_left_cancel₀ qt.ne' (by linarith only [l])

lemma metric (a : Representation N) (alphabet : 2 ≤ q) (h : Admissible q μ p)
    (s : Choice r) {P} (f : a.A.Pick P) (eq : ∀ v, v ≠ a.A.root → P v = a.select s v)
    (x y : Fin n) :
    -Real.log (((q : ℝ) * (∑ w : Pattern n q, if w x = w y then emission N μ s w else 0) - 1) /
      (q - 1 : ℝ)) = rate q μ * a.A.length P x y := by
  have arcs (u v) : (u,v) ∈ N.switchArcs s ↔ v ≠ a.A.root ∧ u = P v := by
    rw [a.arcs]
    exact and_congr_right fun hv => by rw [eq v hv]
  rw [(emission_metric N a.A a.good a.live a.tips s P f arcs alphabet μ p h).2.2,
    Real.log_pow,rate,neg_mul,mul_comm]

lemma covers (a : Representation N) (b : Representation M)
    (alphabet : 2 ≤ q) (h : Admissible q μ p) (g : Admissible q μ' p')
    (inc : ∀ s, ∃ t, emission (q := q) N μ s = emission M μ' t) :
    a.A.Covers b.A (rate q μ) (rate q μ') := by
  intro P f
  obtain ⟨s,e⟩ := a.all P f
  obtain ⟨t,k⟩ := inc s
  refine ⟨_,b.pick t,fun x y _ => ?_⟩
  rw [← a.metric alphabet h s f e,← b.metric alphabet g t (b.pick t) (fun _ _ => rfl),k]

lemma separate (a : Representation N) (alphabet : 2 ≤ q) (h : Admissible q μ p) :
    Function.Injective (emission (q := q) N μ) := by
  intro s t eq
  apply a.unique
  refine fun v hv => Arbor.distinguishes a.good (a.pick s) (a.pick t) ?_ v (a.live _) hv
  intro x y _ _
  have ev := a.metric alphabet h s (a.pick s) (fun _ _ => rfl) x y
  rw [eq,a.metric alphabet h t (a.pick t) (fun _ _ => rfl)] at ev
  exact_mod_cast mul_left_cancel₀ (rate_pos alphabet h).ne' ev.symm

lemma hasShort (a : Representation N) (taxa : 2 ≤ n) : a.A.Short := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have ne : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  exact a.good.short (x := i) (y := j) ⟨a.used i,a.used j,ne⟩

lemma identify (a : Representation N) (b : Representation M) (taxa : 2 ≤ n)
    (s : a.A.Same b.A 1 1) : N.Isomorphic M ∧ r = t := by
  obtain ⟨f,bj,tips,edges⟩ := Arbor.reconstruct a.good b.good s
  have bij : Function.Bijective f := by
    apply Set.bijOn_univ.mp
    simpa [a.live,b.live] using bj
  let e := Equiv.ofBijective f bij
  have count := Fintype.card_congr e
  simp only [Vertex,Fintype.card_fin] at count
  refine ⟨⟨e,fun x => ?_,fun u v => ?_⟩,by omega⟩
  · rw [←a.tips,←b.tips]
    exact tips x (a.used x)
  · rw [←a.edge,←b.edge]
    exact edges _ _ (a.live _) (a.live _)

end Representation
end RMNetwork
