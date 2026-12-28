module
public import BalancedEntries
public import ProfileGain
public import UniformQuartet

@[expose] public noncomputable section
namespace CompleteQuartets
open Finset
open scoped Classical
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private theorem mean_attained {I : Type*} [Fintype I] [Nonempty I] (f : I→ℝ) : ∃i,mean f≤f i := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image f univ_nonempty
  exact ⟨i,(mean_mono (fun x=>hi x (mem_univ x))).trans_eq (mean_const _)⟩

private def allLayouts (e₀:X≃Y) : Equiv.Perm Y ≃ (X≃Y) where
  toFun σ := e₀.trans σ
  invFun e := e₀.symm.trans e
  left_inv σ := by ext; simp
  right_inv e := by ext; simp

private theorem mean_points (B:Complete X) (e₀:X≃Y) [Nonempty Y]
    (t:Option (Tree Y)) (ht:properO t) (hf:leavesO t=univ) :
    mean (fun e:X≃Y=>points B e t)=B.rows.card/3 := by
  cases t with
  | none => obtain ⟨y⟩ := (inferInstance : Nonempty Y); have := Finset.mem_univ y; rw [←hf] at this; contradiction
  | some t =>
    rw [←mean_equiv (allLayouts e₀)]
    unfold points
    rw [mean_sum]
    have single (q:B.rows) : mean (fun σ : Equiv.Perm Y=>
        if showsO (q.val.trans ((allLayouts e₀) σ).toEmbedding) (some t) then (1:ℝ) else 0)=1/3 := by
      have n := Relabelling.permuted_vote t ht hf (q.val.trans e₀.toEmbedding)
      have hr := congrArg ((↑):ℕ→ℝ) n
      push_cast at hr
      unfold mean
      have pos : (0:ℝ)<Fintype.card (Equiv.Perm Y) := by positivity
      apply (div_eq_div_iff pos.ne' (by norm_num)).mpr
      rw [one_mul,mul_comm]; exact hr
    simp only [single,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    ring

private theorem realizes (B:Complete X) (e:X≃Y) [Nonempty Y] (t:Option (Tree Y))
    (ht:properO t) (hf:leavesO t=univ) : ∃T:Tree X,Proper T ∧ leaves T=univ ∧
      (score B (some T):ℝ)=points B e t := by
  cases t with
  | none => obtain ⟨y⟩ := (inferInstance : Nonempty Y); have := Finset.mem_univ y; rw [←hf] at this; contradiction
  | some t =>
    refine ⟨Relabelling.rename e.symm t,Relabelling.proper_rename e.symm t ht,?_,?_⟩
    · change leaves t=univ at hf
      simp [hf]
    · have tr (q:Vote X) : showsO q (some (Relabelling.rename e.symm t)) ↔ showsO (q.trans e.toEmbedding) (some t) := by
        have z:=Relabelling.shows_rename (q.trans e.toEmbedding) e.symm t
        have eq : (q.trans e.toEmbedding).trans e.symm.toEmbedding=q := by ext; simp
        rwa [eq] at z
      unfold score points
      have eq := Finset.sum_coe_sort B.rows (fun q=>if showsO (q.trans e.toEmbedding) (some t) then (1:ℝ) else 0)
      rw [eq,←Nat.cast_id (B.rows.filter _).card]
      simp only [Nat.cast_id]
      have cnt : (B.rows.filter (fun q=>showsO q (some (Relabelling.rename e.symm t)))).card =
          ∑q∈B.rows,if showsO (q.trans e.toEmbedding) (some t) then (1:ℕ) else 0 := by
        rw [sum_boole]; congr 1; exact filter_congr (fun q _=>tr q)
      exact_mod_cast cnt

def excessBound (h:ℕ) : ℝ := (h:ℝ)^4*(alpha h)^4/24

def bestScaffold (B:Complete X) {h r:ℕ} (e:X≃Position h r) (s:Four (Signs h)) :=
  max (points B e (column (coat s))) (points B e (diagonal (coat s)))

theorem expected_scaffold (B:Complete X) {h r:ℕ} (hh:0<h) (e₀:X≃Position h r) :
    (B.rows.card:ℝ)/3+excessBound h≤mean (fun e:X≃Position h r=>mean (bestScaffold B e)) := by
  let : Nonempty (Position h r) := ⟨Sum.inl (0,⟨0,hh⟩)⟩
  let : Nonempty (X≃Position h r) := ⟨e₀⟩
  let C (e:X≃Position h r) (s:Four (Signs h)) := points B e (column (coat s))
  let D (e:X≃Position h r) (s:Four (Signs h)) := points B e (diagonal (coat s))
  let W := bestScaffold B (r:=r) (h:=h)
  have masses (u:Four (Fin h)) : mean (fun e:X≃Position h r=>|weight B e u|)=4/3 := by
    have hc : (0:ℝ)<Fintype.card (X≃Position h r) := by positivity
    apply (div_eq_div_iff hc.ne' (by norm_num)).mpr
    simpa [weight,mul_comm] using average_entry (r:=r) B u
  have absGain := mean_mono (fun e:X≃Position h r=>profile_gain B e)
  simp only [mean_mul,mean_sum,masses,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at absGain
  have columns : mean (fun e:X≃Position h r=>mean fun s=>C e s)=B.rows.card/3 := by
    rw [mean_comm]; simp only [C,mean_points B e₀ _ (column_proper _) (column_full _),mean_const]
  have diags : mean (fun e:X≃Position h r=>mean fun s=>D e s)=B.rows.card/3 := by
    rw [mean_comm]; simp only [D,mean_points B e₀ _ (diagonal_proper _) (diagonal_full _),mean_const]
  have idW (e:X≃Position h r) (s:Four (Signs h)) : 2*W e s=C e s+D e s+|gap B e s| := by
    change 2*max (C e s) (D e s)=C e s+D e s+|C e s-D e s|
    rcases le_total (C e s) (D e s) with l|l
    · rw [max_eq_right l,abs_of_nonpos (sub_nonpos.mpr l)]; ring
    · rw [max_eq_left l,abs_of_nonneg (sub_nonneg.mpr l)]; ring
  have avg := mean_congr (fun e=>mean_congr (idW e))
  simp only [mean_mul,mean_add,columns,diags] at avg
  change _≤mean (fun e=>mean (W e))
  unfold excessBound
  nlinarith only [avg,absGain]

theorem complete_excess (B:Complete X) {h r:ℕ} (hh:0<h) (e₀:X≃Position h r) :
    ∃T:Tree X,Proper T ∧ leaves T=univ ∧ (B.rows.card:ℝ)/3 + excessBound h≤score B (some T) := by
  let : Nonempty (Position h r) := ⟨Sum.inl (0,⟨0,hh⟩)⟩
  let : Nonempty (X≃Position h r) := ⟨e₀⟩
  let C (e:X≃Position h r) (s:Four (Signs h)) := points B e (column (coat s))
  let D (e:X≃Position h r) (s:Four (Signs h)) := points B e (diagonal (coat s))
  let W := bestScaffold B (r:=r) (h:=h)
  have av := expected_scaffold B hh e₀
  obtain ⟨e,ge⟩ := mean_attained (fun e=>mean (W e))
  obtain ⟨s,gs⟩ := mean_attained (W e)
  have big : B.rows.card/3+excessBound h≤W e s := av.trans (ge.trans gs)
  change _≤max (C e s) (D e s) at big
  rcases le_total (C e s) (D e s) with ed|de
  · obtain ⟨T,hT,hF,hS⟩ := realizes B e _ (diagonal_proper (coat s)) (diagonal_full _)
    rw [max_eq_right ed] at big
    exact ⟨T,hT,hF,by rw [hS]; exact big⟩
  · obtain ⟨T,hT,hF,hS⟩ := realizes B e _ (column_proper (coat s)) (column_full _)
    rw [max_eq_left de] at big
    exact ⟨T,hT,hF,by rw [hS]; exact big⟩

theorem square_cutoff (B:Complete X) (n:Fintype.card X≥4) (k:ℕ)
    (enough : 96*k ≤ (Fintype.card X /4)^2) :
    ∃T:Tree X,Proper T ∧ leaves T=univ ∧ B.rows.card+3*k≤3*score B (some T) := by
  let h := Fintype.card X/4
  let r := Fintype.card X%4
  have hh : 0<h := by unfold h; omega
  let e : X≃Position h r := Fintype.equivOfCardEq (by simp [Position,Fintype.card_prod,h,r]; omega)
  obtain ⟨T,ht,hf,big⟩ := complete_excess B hh e
  have sq := alpha_square h hh
  have lower : (h:ℝ)^2/96≤excessBound h := by
    unfold excessBound
    have z : 1≤(2*(h:ℝ)*(alpha h)^2)^2 := by nlinarith only [sq,sq_nonneg (2*(h:ℝ)*(alpha h)^2-1)]
    nlinarith only [mul_le_mul_of_nonneg_left z (sq_nonneg (h:ℝ))]
  have kk : 96*(k:ℝ)≤(h:ℝ)^2 := by exact_mod_cast enough
  refine ⟨T,ht,hf,?_⟩
  exact_mod_cast (show (B.rows.card:ℝ)+3*k≤3*score B (some T) by linarith)

end CompleteQuartets
