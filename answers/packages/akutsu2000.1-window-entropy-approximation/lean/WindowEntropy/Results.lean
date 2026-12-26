module
public import WindowEntropy.Parameters
public import WindowEntropy.Test
public import WindowEntropy.Transfer
public import WindowEntropy.Walsh

/-! Polynomial machine specifications and the transfer of quadratic guarantees. -/
@[expose] public noncomputable section
namespace WindowEntropy

namespace MachineGoals

/-- These propositions specify bit complexity. The finite score theorems do not
construct the machines for semidefinite optimization or column enumeration. -/
def entropy_approx : Prop := ∀ η : ℚ, 0 < η → (η:ℝ)<2/Real.pi →
  approximation (fun I => 2≤I.alphabet)
    (fun I => (2/Real.pi-η)*gamma (R I)/loss I) true

def two_binary : Prop := ∀ η : ℚ, 0 < η → (η:ℝ)<2/Real.pi →
  approximation (fun I => I.alphabet=2 ∧ (∀ a,I.q a=1/2) ∧ largest I≤2)
    (fun _ => (2/Real.pi-η)/(2*Real.log 2)) true

def column_guarantee : Prop := ∀ A : Nat,
  approximation (fun I => I.alphabet=A) (fun I => 1/(I.L:ℝ)) false

end MachineGoals

theorem machine_transfer (restrict : Input → Prop) (a b c : Input → ℝ) (random : Bool)
    (bounds : ∀ I, restrict I → 0 ≤ a I ∧ 0 < b I ∧ 0 ≤ c I)
    (comparison : ∀ I, restrict I → ∀ u, legal I u →
      a I * deviation I u ≤ I.L*Real.log 2*information I u ∧
      I.L*Real.log 2*information I u ≤ b I * deviation I u)
    (algorithm : quadraticMachine restrict c random) :
    approximation restrict (fun I => c I*a I/b I) random := by
  obtain ⟨M,C,D,m,l,h⟩ := algorithm
  refine ⟨M,C,D,m,l,?_⟩
  intro I hi size seeds
  obtain ⟨out,go,quality⟩ := h I hi
  refine ⟨out,go,?_⟩
  intro s hs
  have q : c I * deviation I s ≤ (∑ w, deviation I (out w))/(2^seeds) := quality s hs
  rw [le_div_iff₀ (by positivity)] at q
  have eq : (Fintype.card (Fin seeds → Bool):ℝ) = 2^seeds := by simp
  obtain ⟨pa,pb,pc⟩ := bounds I hi
  have e := expected_transfer I s hs out (fun w => (go w).1) (a I) (b I) (c I) pa pb pc
    (comparison I hi) (by rw [eq]; linarith)
  rw [eq] at e
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^seeds)).mpr
  linarith
end WindowEntropy
