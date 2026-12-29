module
public import ArityThreshold.Blocks
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

theorem width_iff {d k : ℕ} (R : Fin d → Fin d → Prop) (base : ℕ) :
    width R base ≤ k ↔ base ≤ k ∧ ∀ i, (univ.filter (Reach R i)).card ≤ k := by
  simp [width,sup_le_iff]

theorem assembly_optimum {n d k : ℕ} (R : Fin d → Fin d → Prop) (base : ℕ)
    (display : Net n → Prop)
    (floor : ∀ M, M.Binary → display M → ∀ j, Capacity M j → base ≤ j)
    (force : ∀ M, M.Binary → display M → Forced M R)
    (build : ∃ M, M.Binary ∧ display M ∧ Assigned M R base) :
    (∃ M, M.Binary ∧ display M ∧ Capacity M k) ↔ width R base ≤ k := by
  rw [width_iff]
  constructor
  · rintro ⟨M,m,u,c⟩
    obtain ⟨r,d,w,t⟩ := force M m u
    exact ⟨floor M m u _ c,block_bound M m c R r d w t⟩
  rintro ⟨lb,cb⟩
  obtain ⟨M,m,h,a⟩ := build
  refine ⟨M,m,h,fun S b => ?_⟩
  rw [deg_eq]
  rcases a S b with z|⟨i,f,t,g⟩
  · exact z.trans lb
  exact (card_le_card_of_injOn f (fun v h => mem_filter.mpr ⟨mem_univ _,t v h⟩) g).trans (cb i)

theorem no_transfer {n : ℕ} (M : Net n) (m : M.Binary) (a b : Fin M.size)
    (ne : a ≠ b) (ra : 1 < deg (M.edge · a)) (rb : 1 < deg (M.edge · b))
    (S T : Finset (Fin M.size)) (u : Block M S) (v : Block M T)
    (ha : a ∈ S) (hb : b ∈ T) (touch : ∃ z ∈ S, z ∈ T) :
    ¬ M.LevelOne := by
  intro g
  have both := u.combine m v touch
  exact ne (g.2 _ both.1 both.2 _ (mem_union_left _ ha) _ (mem_union_right _ hb) ra rb)

theorem binary_two {n : ℕ} {M : Net n} (h : Capacity M 2) : M.AtMostTwo := by
  exact fun S c b => h S ⟨c,b⟩

end ArityThreshold
