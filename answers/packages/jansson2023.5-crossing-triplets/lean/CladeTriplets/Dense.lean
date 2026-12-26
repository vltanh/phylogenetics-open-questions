module
public import CladeTriplets.Boxes
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

theorem resolved_mass (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i _ => i ≠ 0) = resolved T w := by
  apply mul_left_cancel₀ (show (2:ℚ) ≠ 0 by norm_num)
  rw [← resolved_count,resolved,mul_sum]
  let g := fun U => inside U U (band T U)
  rw [volume_score_sum (edges T) (shows T) g w]
  · apply sum_congr rfl
    intro U _
    rw [show g U = inside U U (band T U) from rfl,pair_box w (by
      rw [disjoint_left];simp only [band,mem_sdiff];tauto),mul_assoc]
    rfl
  · exact fun _ _ _ m => shows_strip m.1
  intro a b c _ U u x V v y
  exact stop_unique u v x.1 y.1 x.2.2 y.2.2

def same_region (T S : Tree n) (p : Clade n × Clade n) :=
  inside (p.1 ∩ p.2) (p.1 ∩ p.2) (band T p.1 ∩ band S p.2)

def opp_region (T S : Tree n) (p : Clade n × Clade n) :=
  inside (p.1 ∩ p.2) (p.1 ∩ band S p.2) (p.2 ∩ band T p.1)

theorem same_dense (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) =
      ∑ U ∈ edges T, ∑ V ∈ edges S, strips T S w U V := by
  apply mul_left_cancel₀ (show (2:ℚ) ≠ 0 by norm_num)
  rw [← agree_count,volume_score_sum (edges T ×ˢ edges S) (agree T S) (same_region T S) w]
  · rw [sum_product,mul_sum]
    apply sum_congr rfl
    intro U _
    rw [mul_sum]
    apply sum_congr rfl
    intro V _
    simp only [same_region]
    rw [pair_box w (by rw [disjoint_left];simp only [band,mem_inter,mem_sdiff];tauto),mul_assoc]
    rfl
  · intro a b c m
    rw [agree,shows_strip m.1,shows_strip m.1]
    constructor
    · rintro ⟨⟨U,u,h,i,j⟩,⟨V,v,k,l,t⟩⟩
      exact ⟨(U,V),mem_product.mpr ⟨u,v⟩,mem_inter.mpr ⟨h,k⟩,mem_inter.mpr ⟨i,l⟩,
        mem_inter.mpr ⟨j,t⟩⟩
    rintro ⟨⟨U,V⟩,e,q⟩
    simp only [same_region,inside,mem_inter] at q
    exact ⟨⟨U,(mem_product.mp e).1,q.1.1,q.2.1.1,q.2.2.1⟩,
      ⟨V,(mem_product.mp e).2,q.1.2,q.2.1.2,q.2.2.2⟩⟩
  rintro a b c _ ⟨U,V⟩ i h ⟨A,B⟩ j k
  simp only [mem_product,same_region,inside,mem_inter] at i j h k
  exact Prod.ext (stop_unique i.1 j.1 h.1.1 k.1.1 h.2.2.1 k.2.2.1)
    (stop_unique i.2 j.2 h.1.2 k.1.2 h.2.2.2 k.2.2.2)

theorem opp_dense (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) =
      ∑ U ∈ edges T, ∑ V ∈ edges S, opposite T S w U V := by
  rw [← conflict_count,volume_score_sum (edges T ×ˢ edges S) (conflict T S) (opp_region T S) w]
  · rw [sum_product]
    apply sum_congr rfl
    intro U _
    apply sum_congr rfl
    intro V _
    simp only [opp_region]
    apply disjoint_box
    all_goals rw [disjoint_left];simp only [band,mem_inter,mem_sdiff];tauto
  · intro a b c m
    rw [conflict,shows_strip m.1,shows_strip m.2.1]
    constructor
    · rintro ⟨⟨U,u,h,i,j⟩,⟨V,v,k,l,t⟩⟩
      exact ⟨(U,V),mem_product.mpr ⟨u,v⟩,mem_inter.mpr ⟨h,k⟩,mem_inter.mpr ⟨i,t⟩,
        mem_inter.mpr ⟨l,j⟩⟩
    rintro ⟨⟨U,V⟩,e,q⟩
    simp only [opp_region,inside,mem_inter] at q
    exact ⟨⟨U,(mem_product.mp e).1,q.1.1,q.2.1.1,q.2.2.2⟩,
      ⟨V,(mem_product.mp e).2,q.1.2,q.2.2.1,q.2.1.2⟩⟩
  rintro a b c _ ⟨U,V⟩ i h ⟨A,B⟩ j k
  simp only [mem_product,opp_region,inside,mem_inter] at i j h k
  exact Prod.ext (stop_unique i.1 j.1 h.1.1 k.1.1 h.2.2.2 k.2.2.2)
    (stop_unique i.2 j.2 h.1.2 k.1.2 h.2.1.2 k.2.1.2)

end CladeTriplets
