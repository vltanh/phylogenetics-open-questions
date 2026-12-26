module

public import RareLandscape.NNIBinary
public import RareLandscape.Jump

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

variable {T U : Tree X V} {a b x y : V}

variable [Fintype V] [Fintype S]

lemma all_child_mass (T : Tree X V) (π : V → ℝ) :
    π T.root * (∏ e ∈ T.arcs, π e.2) = ∏ v, π v := by
  have h : T.arcs.image Prod.snd = univ.erase T.root := by
    ext v
    simp only [mem_image,mem_erase,mem_univ,and_true]
    constructor
    · rintro ⟨⟨u,w⟩,he,rfl⟩ h
      exact tree_no_parent T u (h ▸ he)
    · intro hv
      obtain ⟨u,hu,_⟩ := (tree_parent T v).mp hv
      exact ⟨(u,v),hu,rfl⟩
  have hi : Set.InjOn Prod.snd (↑T.arcs : Set (V × V)) := by
    rintro ⟨u,v⟩ hu ⟨w,z⟩ hw eq
    change v = z at eq
    subst z
    exact Prod.ext ((arc_parent T hu).trans (arc_parent T hw).symm) rfl
  rw [← prod_image hi,h,mul_prod_erase _ _ (mem_univ _)]

variable [DecidableEq S]

def normalizedJump (P : Truth S X V) (F : Fit S P.pi) (g h : S) (t : ℝ) : ℝ :=
  (JumpCoefficient F.Q g h / P.pi h) * t ^ JumpDistance F.Q g h

omit [Fintype V] in
lemma normalizedJump_symm (P : Truth S X V) (F : Fit S P.pi) (g h : S) (t : ℝ) :
    normalizedJump P F g h t = normalizedJump P F h g t := by
  rw [normalizedJump,normalizedJump,jump_symm P F g h]
  congr 1
  rw [div_eq_div_iff (P.positive h).ne' (P.positive g).ne']
  simpa only [mul_comm] using jump_coeff_rev P F g h

omit [DecidableEq S] in
lemma switch_hist (P : Truth S X V) (F : Fit S P.pi) (h : Switch T U a b x y)
    (η : V → S) (eq : η a = η b) : HistCount U F.Q η = HistCount T F.Q η := by
  rw [HistCount, HistCount, ← switch_image h, sum_image (switch_inj h)]
  apply sum_congr rfl
  intro e _
  rcases switch_values η eq U x y e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
  exact jump_symm P F _ _

lemma switch_product (P : Truth S X V) (F : Fit S P.pi) (h : Switch T U a b x y)
    (η : V → S) (eq : η a = η b) (z : Times V) :
    P.pi (η U.root) * (∏ f ∈ U.arcs,
      JumpCoefficient F.Q (η f.1) (η f.2) * (z f) ^ JumpDistance F.Q (η f.1) (η f.2)) =
    (∏ v, P.pi (η v)) * ∏ e ∈ T.arcs,
      normalizedJump P F (η e.1) (η e.2) (z (switched U a b x y e)) := by
  have hprod : (∏ f ∈ U.arcs, normalizedJump P F (η f.1) (η f.2) (z f)) =
      ∏ e ∈ T.arcs, normalizedJump P F (η e.1) (η e.2) (z (switched U a b x y e)) := by
    rw [← switch_image h, prod_image (switch_inj h)]
    apply prod_congr rfl
    intro e _
    rcases switch_values η eq U x y e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    exact normalizedJump_symm P F _ _ _
  rw [← hprod,← all_child_mass U (fun v => P.pi (η v)),mul_assoc,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro e _
  rw [normalizedJump,← mul_assoc,mul_div_cancel₀ _ (P.positive _).ne']

end RareLandscapeProof
