module
public import SuppressionRecovery
@[expose] public section
namespace Macaron.Recovery.Tripod
open Finset LevelTwo

abbrev Taxon := Fin 3
def F : Finset (Finset Taxon) := {{1}, {2}, {1,2}}
def metric (arm : Taxon → ℤ) (x y : Taxon) := if x=y then 0 else arm x + arm y

/-- A nontrivial ordinary branching chart. All arm lengths may vary independently. -/
def junction (arm : Taxon → ℤ) : LocalChart Taxon F {1,2} (metric arm) where
  arity := 3
  parent := 0
  block := fun j => {j}
  parent_side := by decide +kernel
  child := by decide +kernel
  cover := fun x => ⟨x,Finset.mem_singleton_self x⟩
  rep := id
  is_rep := fun j => Finset.mem_singleton_self j
  d := fun _ _ => 0
  arm := arm
  data := by intro i j h; simp [metric,h]
  triangle := by intros; decide
  symmetric := by intros; rfl
  nonnegative := by intros; decide
  isolated := by
    have triples : ∀ P : Finset Taxon, P.Nonempty → (∃ i, i ∉ P) →
        (∃ j, ∀ i, i ∈ P ↔ i=j) ∨ (∃ j, ∀ i, i ∉ P ↔ i=j) := by decide +kernel
    intro P inside outside _
    exact triples P inside outside

theorem singletonTest (arm : Taxon → ℤ) (positive : ∀ i, 1 ≤ arm i) (i : Taxon) :
    BridgeTest (metric arm) {i} := by
  intro x hx y hy z hz w hw
  have ex : x=i := Finset.mem_singleton.mp hx
  have ey : y=i := Finset.mem_singleton.mp hy
  subst x
  subst y
  have nz : i ≠ z := fun h => hz (Finset.mem_singleton.mpr h.symm)
  have nw : i ≠ w := fun h => hw (Finset.mem_singleton.mpr h.symm)
  have := positive i; have := positive z; have := positive w
  by_cases zw : z=w <;> simp [metric,nz,nw,zw] <;> omega

def atlas (arm : Taxon → ℤ) (positive : ∀ i, 1 ≤ arm i) : Atlas 0 F (metric arm) where
  symmetric := by
    intro a b
    by_cases h : a=b
    · subst b; rfl
    · simp [metric,h,Ne.symm h,add_comm]
  top := by decide +kernel
  trueEdges := by
    intro e he
    have basic : ∀ c ∈ F, c.Nonempty ∧ (0 : Taxon) ∉ c := by decide +kernel
    obtain ⟨nonempty,avoid⟩ := basic e he
    refine ⟨nonempty,avoid,?_⟩
    simp only [F,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact singletonTest arm positive 1
    · exact singletonTest arm positive 2
    · intro x hx y hy z hz w hw
      have outside : ∀ v : Taxon, v ∉ ({1,2} : Finset Taxon) → v=0 := by decide +kernel
      obtain rfl := outside z hz
      obtain rfl := outside w hw
      have nz : x ≠ 0 := fun h => avoid (h ▸ hx)
      have nw : y ≠ 0 := fun h => avoid (h ▸ hy)
      have := positive x; have := positive y; have := positive 0
      by_cases xy : x=y <;> simp [metric,nz,nw,xy] <;> omega
  nodes := by
    intro c hc n
    have only : ∀ c ∈ F, 1<c.card → c=({1,2} : Finset Taxon) := by decide +kernel
    obtain rfl := only c hc n
    exact junction arm

def star (i : Taxon) : Star Taxon where
  degree := 3
  rep := id
  incoming := i
  room := by fin_cases i <;> decide +kernel

theorem starRecovers (t : Taxon → ℕ) (i : Taxon) :
    let D := metric (fun k => 1+3*(t k:ℤ))
    shores 0 D = F ∧ (Sample.pendant (star i)).count D = t i := by
  dsimp only
  refine ⟨recover_shores _ _ _ (atlas _ (by intro j; exact_mod_cast (Nat.le_add_right 1 (3*t j)))),count_of_fits _ _ _ ?_⟩
  refine ⟨fun _ _ => 0,fun j => 1+3*(t j:ℤ),?_,rfl,Or.inl (by intros; rfl)⟩
  change ∀ a b : Taxon, a ≠ b → metric (fun k => 1+3*(t k:ℤ)) a b =
    (1+3*(t a:ℤ))+0+(1+3*(t b:ℤ))
  intro a b ne
  simp [metric,ne]

end Macaron.Recovery.Tripod
