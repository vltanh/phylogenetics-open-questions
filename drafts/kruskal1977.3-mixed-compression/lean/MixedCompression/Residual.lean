module
public import MixedCompression.Eliminate
public section
namespace MixedCompression
open Module
variable {K X Y W ι : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]

private theorem cross_gate (g : Gate K X Y W) (x : X) (y : Y) :
    evalList g.cross x y =
      g.eval x y - g.eval 0 y - g.eval x 0 + g.eval 0 0 := by
  classical
  unfold Gate.cross
  split
  · rename_i h
    have ha := DFunLike.congr_fun h.choose_spec x
    simp only [LinearMap.smul_apply,smul_eq_mul] at ha
    simp [evalList,Gate.eval,ha,←add_smul,←sub_smul]
    module
  · split
    · rename_i h
      have hc := DFunLike.congr_fun h.choose_spec x
      simp only [LinearMap.smul_apply,smul_eq_mul] at hc
      simp [evalList,Gate.eval,hc,←add_smul,←sub_smul]
      module
    · simp [evalList,Gate.eval,Gate.cross1,Gate.cross2,←add_smul,←sub_smul]
      module

private theorem cross_count (g : Gate K X Y W) :
    g.cross.length ≤ 2 ∧ (g.proportional → g.cross.length ≤ 1) ∧ Separated g.cross := by
  classical
  unfold Gate.cross Gate.proportional
  split
  · simp [Separated]
  · split <;> simp_all [Separated,Gate.cross1,Gate.cross2]

private theorem cross_list (l : List (Gate K X Y W)) :
    let b := l.flatMap Gate.cross
    b.length ≤ 2*l.length ∧
    ((∀ g ∈ l, g.proportional) → b.length ≤ l.length) ∧ Separated b ∧
    ∀ x y, evalList b x y =
      evalList l x y - evalList l 0 y - evalList l x 0 + evalList l 0 0 := by
  induction l with
  | nil => simp [evalList,Separated]
  | cons g l ih =>
    rcases ih with ⟨ih₁,ih₂,ih₃,ih₄⟩
    rcases cross_count g with ⟨gc₁,gc₂,gc₃⟩
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    refine ⟨by omega,?_,?_,?_⟩
    · intro h
      have a := gc₂ (h _ (by simp))
      have b := ih₂ (fun g hg => h _ (by simp [hg]))
      omega
    · intro h hh
      rcases List.mem_append.mp hh with h | h
      · exact gc₃ _ h
      · exact ih₃ _ h
    · intro x y
      change ((g.cross ++ l.flatMap Gate.cross).map _).sum = _
      rw [List.map_append,List.sum_append]
      change evalList g.cross x y + evalList (l.flatMap Gate.cross) x y = _
      rw [cross_gate,ih₄]
      simp [evalList]
      abel

private theorem eval_restrict (g : Gate K X Y W) (U : Submodule K X) (H : Y →ₗ[K] X)
    (u : U) (y : Y) : (g.restrict U H).eval u y = g.eval ((u:X)+H y) y := by
  simp [Gate.restrict,Gate.eval,add_assoc]

/-- A circuit on a shear gives an explicit separated circuit for the honest
restriction. A generic survivor costs two products, and proportional first-input
factors reduce that cost to one. -/
theorem residual (F : X →ₗ[K] Y →ₗ[K] W) (g : ι → Gate K X Y W)
    (U : Submodule K X) (H : Y →ₗ[K] X) (A : Finset ι)
    (res : ∀ (u : U) y, F ((u:X) + H y) y = circuit A g ((u:X) + H y) y) :
    ∃ b : List (Gate K U Y W), Separated b ∧
      (∀ (u : U) y, F (u:X) y = evalList b u y) ∧ b.length ≤ 2*A.card ∧
      ((∀ i ∈ A, ((g i).restrict U H).proportional) → b.length ≤ A.card) := by
  classical
  let l := A.val.toList.map (fun i => (g i).restrict U H)
  have size : l.length = A.card := by simp [l]
  have source (u : U) (y : Y) : evalList l u y = F ((u:X)+H y) y := by
    rw [res]
    simp only [evalList,l,List.map_map,Function.comp_def,eval_restrict,Multiset.sum_map_toList]
    rfl
  obtain ⟨bound,short,sep,exactly⟩ := cross_list l
  refine ⟨l.flatMap Gate.cross,sep,?_,by omega,?_⟩
  · intro u y
    rw [exactly]
    simp [source]
  · intro yes
    rw [←size]
    apply short
    intro h hh
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
    exact yes i (by simpa using hi)

/-- This combines the elimination and reconstruction with the same compression. -/
theorem half_bound [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W)
    (faithful : Function.Injective F) (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y) (M : ℕ) (hM : M ≤ finrank K X) :
    ∃ (U : Submodule K X) (b : List (Gate K U Y W)),
      finrank K U = M ∧ Separated b ∧ (∀ (u : U) y, F (u:X) y = evalList b u y) ∧
      b.length + 2*(finrank K X-M) ≤ 2*S.card := by
  obtain ⟨U,H,A,dim,sz,_,res⟩ := eliminate F faithful g S realizes (finrank K X-M) (by omega)
  obtain ⟨b,sep,ev,len,_⟩ := residual F g U H A res
  exact ⟨U,b,by omega,sep,ev,by omega⟩

end MixedCompression
