module
public import MixedCompression.Defs
public section
namespace MixedCompression
open Module
variable {K X Y W ι : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]
  [FiniteDimensional K X]

private theorem pick_factor (F : X →ₗ[K] Y →ₗ[K] W)
    (faithful : Function.Injective F) (g : ι → Gate K X Y W) (S : Finset ι)
    (U : Submodule K X) (H : Y →ₗ[K] X) (pos : 0 < finrank K U)
    (res : ∀ (u : U) y, F (u + H y) y = circuit S g (u + H y) y) :
    ∃ i ∈ S, ((g i).a.comp U.subtype ≠ 0 ∨ (g i).c.comp U.subtype ≠ 0) := by
  classical
  by_contra! bad
  have univ_zero (u : U) : (u : X) = 0 := by
    apply faithful
    ext y
    have hsame : circuit S g ((u : X) + H y) y = circuit S g (H y) y := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨af,cf⟩ := bad i hi
      have ha : (g i).a u = 0 := DFunLike.congr_fun af u
      have hc : (g i).c u = 0 := DFunLike.congr_fun cf u
      simp [Gate.eval,ha,hc]
    have h := res u y
    have h0 := res 0 y
    simp only [Submodule.coe_zero,zero_add] at h0
    rw [hsame,←h0,map_add,LinearMap.add_apply] at h
    simpa using h
  have eq : U = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    exact univ_zero ⟨u,hu⟩
  rw [eq,finrank_bot] at pos
  omega

private theorem cut (a : X →ₗ[K] K) (b : Y →ₗ[K] K)
    (U : Submodule K X) (H : Y →ₗ[K] X) (nz : a.comp U.subtype ≠ 0) :
    ∃ (V : Submodule K X) (J : Y →ₗ[K] X),
      V ≤ U ∧ finrank K V + 1 = finrank K U ∧
      (∀ y, J y - H y ∈ U) ∧ ∀ (v : V) y, a ((v : X) + J y) + b y = 0 := by
  classical
  let f := a.comp U.subtype
  have onto := LinearMap.range_eq_top.mp (Module.Dual.range_eq_top_of_ne_zero nz)
  obtain ⟨z,hz⟩ := onto 1
  let V := (LinearMap.ker f).map U.subtype
  let J := H - (a.comp H + b).smulRight (z : X)
  refine ⟨V,J,?_,?_,?_,?_⟩
  · rintro _ ⟨v,_,rfl⟩; exact v.property
  · have eq := Submodule.finrank_map_subtype_eq U (LinearMap.ker f)
    rw [show finrank K V = _ from eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero nz
  · intro y
    change H y - (a (H y) + b y) • (z:X) - H y ∈ U
    rw [sub_right_comm,sub_self,zero_sub]
    exact U.neg_mem (U.smul_mem _ z.property)
  · rintro ⟨v,hv⟩ y
    obtain ⟨u,hu,rfl⟩ := hv
    have h0 : a (u : X) = 0 := hu
    change a ((u : X)+(H y-(a (H y)+b y) • (z:X)))+b y=0
    have h1 : a (z:X) = 1 := hz
    simp [h0,h1] <;> ring

/-- Each step deletes one gate and one first-mode dimension. The residual output is
the original evaluated on the shear, including its possible pure-right term. -/
theorem eliminate (F : X →ₗ[K] Y →ₗ[K] W) (faithful : Function.Injective F)
    (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y)
    (d : ℕ) (hd : d ≤ finrank K X) :
    ∃ (U : Submodule K X) (H : Y →ₗ[K] X) (A : Finset ι),
      finrank K U + d = finrank K X ∧ A.card + d = S.card ∧ A ⊆ S ∧
      ∀ (u : U) y, F ((u:X) + H y) y = circuit A g ((u:X) + H y) y := by
  classical
  induction d with
  | zero => exact ⟨⊤,0,S,by simp,by simp,by rfl,fun u y => realizes _ y⟩
  | succ d ih =>
    obtain ⟨U,H,A,dim,sz,sub,res⟩ := ih (by omega)
    obtain ⟨i,hi,choice⟩ := pick_factor F faithful g A U H (by omega) res
    have make (V : Submodule K X) (J : Y →ₗ[K] X)
        (vs : V ≤ U) (small : finrank K V + 1 = finrank K U)
        (delta : ∀ y, J y - H y ∈ U)
        (van : ∀ (v : V) y, (g i).eval ((v:X)+J y) y = 0) :
        ∀ (v : V) y, F ((v:X)+J y) y = circuit (A.erase i) g ((v:X)+J y) y := by
      intro v y
      let u : U := ⟨(v:X) + (J y - H y), U.add_mem (vs v.property) (delta y)⟩
      have e : (u:X)+H y = (v:X)+J y := by dsimp [u]; abel
      have hh := res u y
      rw [e] at hh
      rw [hh]
      unfold circuit
      rw [← Finset.add_sum_erase _ _ hi,van,zero_add]
    obtain ⟨V,J,vs,small,delta,van⟩ :
      ∃ (V : Submodule K X) (J : Y →ₗ[K] X), V ≤ U ∧
        finrank K V + 1 = finrank K U ∧ (∀ y, J y - H y ∈ U) ∧
          ∀ (v : V) y, (g i).eval ((v:X)+J y) y = 0 := by
      rcases choice with ha | hc
      · obtain ⟨V,J,vs,dim,ds,z⟩ := cut (g i).a (g i).b U H ha
        exact ⟨V,J,vs,dim,ds, fun v y => by unfold Gate.eval; rw [z v y]; simp⟩
      · obtain ⟨V,J,vs,dim,ds,z⟩ := cut (g i).c (g i).e U H hc
        exact ⟨V,J,vs,dim,ds, fun v y => by unfold Gate.eval; rw [z v y]; simp⟩
    refine ⟨V,J,A.erase i,by omega,?_,(Finset.erase_subset _ _).trans sub,make V J vs small delta van⟩
    have := Finset.card_erase_add_one hi
    omega

end MixedCompression
