module
public import DependentQuartets.Witness
public import DependentQuartets.Sites
@[expose] public noncomputable section
namespace DependentQuartets

def flipParameter (mode : Sampling) (q : ℝ) : ℝ :=
  if mode = .ordinary then 2*q else q/(1-q)

def witnessEdges (mode : Sampling) (q : ℝ) : Fin 5 → ℝ :=
  ![0,0,2*flipParameter mode q,0,1]

def redrawWitness (t : ℝ) (x : Pattern) : ℝ :=
  if x 0 = x 2 then (if x 0 = x 1 then 1-t else t)/4 else 0

set_option maxHeartbeats 1000000 in
theorem quartet_half_formula (t : ℝ) (x : Pattern) :
    quartet (1/2) ![0,0,2*t,0,1] x = redrawWitness t x := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    norm_num [quartet,redrawWitness,kernel,twoState,Fintype.sum_bool,h0,h1,h2,h3] <;> ring

theorem redraw_variable_mass (t : ℝ) : eventMass (redrawWitness t) varies = (1+t)/2 := by
  norm_num [eventMass,sum_patterns,redrawWitness,varies,Fin.exists_fin_succ]
  ring

theorem witness_edges_valid (mode : Sampling) (q : ℝ) (hq : 0 ≤ q) (hc : q ≤ cap mode) :
    ∀ i, witnessEdges mode q i ∈ Set.Icc (0:ℝ) 1 := by
  intro i
  have tpos : 0 ≤ flipParameter mode q := by
    cases mode <;> simp [flipParameter]
    · positivity
    · exact div_nonneg hq (by have := hc.trans_lt (cap_lt_one .variable); linarith)
  have tmax : 2*flipParameter mode q ≤ 1 := by
    cases mode <;> simp [cap,flipParameter] at hc ⊢
    · linarith
    · have den : 0 < 1-q := by linarith
      have h : q/(1-q) ≤ 1/2 := (div_le_iff₀ den).2 (by linarith)
      linarith
  fin_cases i <;> norm_num [witnessEdges] <;> exact ⟨by linarith,tmax⟩

theorem witness_from_quartet (mode : Sampling) (q : ℝ) (x : Pattern) :
    witnessLaw mode q x =
      if mode = .ordinary then quartet (1/2) (witnessEdges mode q) x
      else if varies x then quartet (1/2) (witnessEdges mode q) x /
        eventMass (quartet (1/2) (witnessEdges mode q)) varies else 0 := by
  have formula : quartet (1/2) (witnessEdges mode q) = redrawWitness (flipParameter mode q) := by
    funext y
    exact quartet_half_formula _ y
  rw [formula,redraw_variable_mass]
  cases mode <;> simp [witnessLaw,flipParameter,redrawWitness]

end DependentQuartets
