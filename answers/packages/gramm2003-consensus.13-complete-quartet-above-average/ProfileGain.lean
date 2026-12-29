module
public import ScaffoldTrees
public import ScaffoldContrast
public import RowIndex

@[expose] public noncomputable section
namespace CompleteQuartets
open Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] [Fintype X] {h r : ℕ}

def points (B : Complete X) {Y : Type*} [DecidableEq Y] (e : X≃Y) (t : Option (Tree Y)) : ℝ :=
  ∑q : B.rows,if showsO (q.val.trans e.toEmbedding) t then 1 else 0

def gap (B : Complete X) (e : X≃Position h r) (s : Four (Signs h)) :=
  points B e (column (coat s)) - points B e (diagonal (coat s))

def weight (B : Complete X) (e : X≃Position h r) (u : Four (Fin h)) : ℝ :=
  coeff (kinds e (entry B e u))

private theorem raw_gap (B : Complete X) (e : X≃Position h r) (s : Four (Signs h)) :
    gap B e s=∑q:B.rows, (contrast (tup4 (fun i=>coat s (e (q.val i)))):ℝ) := by
  unfold gap points
  rw [←sum_sub_distrib]
  apply sum_congr rfl; intro q _
  have eq := congrArg ((↑) : ℤ→ℝ) (scaffold_difference (coat s) (q.val.trans e.toEmbedding))
  simpa only [Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,Function.comp_def,
    Function.Embedding.trans_apply,Equiv.toEmbedding_apply] using eq

omit [DecidableEq X] [Fintype X] in
private theorem paint_switch (e : X≃Position h r) (q : Vote X) (s : Four (Signs h)) (g : Mask) :
    tup4 (fun i=>coat (switches g s) (e (q i)))=changed g (kinds e q) (bits e q s) := by
  simp [changed,coat,kinds,bits,signAt_switch]

theorem projected_gap (B : Complete X) (e : X≃Position h r) (s : Four (Signs h)) :
    16*projector (gap B e) s=∑u,weight B e u*spinProduct u s := by
  let val (q : Vote X) : ℝ := if transversal (kinds e q) then
    (coeff (kinds e q) : ℝ)*(productSign (bits e q s) : ℝ) else 0
  have row (q : Vote X) : (∑g:Mask,(productSign g:ℝ)*(contrast (changed g (kinds e q) (bits e q s)):ℝ))=val q := by
    have eq := congrArg ((↑):ℤ→ℝ) (projection_row (kinds e q) (bits e q s))
    simpa only [projected,Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_zero,val] using eq
  have total : 16*projector (gap B e) s=∑q∈B.rows,val q := by
    unfold projector mean
    rw [show (Fintype.card Mask :ℝ)=16 by norm_num [Fintype.card_prod]]
    rw [show (16:ℝ)*((∑g:Mask,(productSign g:ℝ)*gap B e (switches g s))/16)=
      ∑g:Mask,(productSign g:ℝ)*gap B e (switches g s) by ring]
    simp only [raw_gap,paint_switch,mul_sum]
    rw [sum_comm]
    simp only [row,Finset.sum_coe_sort]
  let U := (univ : Finset (Four (Fin h))).image (entry B e)
  have sub : U⊆B.rows := by rintro _ hq; obtain ⟨u,_,rfl⟩ := mem_image.mp hq; exact entry_mem B e u
  have off (q) (hb : q∈B.rows) (no:q∉U) : val q=0 := by
    have fail : ¬transversal (kinds e q)=true := by
      intro tr; obtain ⟨u,hu⟩ := transverse_entry B e q hb tr; exact no (mem_image.mpr ⟨u,mem_univ _,hu⟩)
    simp [val,fail]
  rw [total,←sum_subset sub off,Finset.sum_image (entry_inj B e).injOn]
  apply sum_congr rfl; intro u _
  obtain ⟨tr,par⟩ := entry_sign B e u s
  simp [val,tr,par,weight]

theorem profile_gain (B : Complete X) (e : X≃Position h r) :
    (alpha h)^4 * (∑u,|weight B e u|) ≤ 16*mean (fun s=>|gap B e s|) := by
  calc
    _ ≤ mean (fun s=>|∑u,weight B e u*spinProduct u s|) := four_tensor h (weight B e)
    _ = mean (fun s=>16*|projector (gap B e) s|) := by
      apply mean_congr; intro s; rw [←projected_gap,abs_mul]; norm_num
    _ = 16*mean (fun s=>|projector (gap B e) s|) := mean_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (projector_contraction _) (by norm_num)

theorem coefficient_floor (B : Complete X) (e : X≃Position h r) (u : Four (Fin h)) : 1≤|weight B e u| := by
  unfold weight coeff
  split <;> norm_num

end CompleteQuartets
