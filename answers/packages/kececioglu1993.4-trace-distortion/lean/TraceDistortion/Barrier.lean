module
public import TraceDistortion.Bounds

/-! A finite exponential moment and a union bound over compressed labelings. -/
@[expose] public noncomputable section
namespace TraceDistortion
open Finset

open Real
variable {k L : ℕ}

private abbrev Pairs (k : ℕ) := Fin k × Fin k
private abbrev Draw (k L : ℕ) := Pairs k → Pairs L

private def reward (t : Fin k → Fin L → ℕ) (s : ℝ) (ij : Pairs k) (xy : Pairs L) :=
  if ij ∈ rowPairs k ∧ t ij.1 xy.1 = t ij.2 xy.2 then s else 0

private theorem step_moment (t : Fin k → Fin L → ℕ) (ht : ∀ i, StrictMono (t i))
    (hL : 0 < L) (u : ℝ) (hu : 0 < u) (ij : Pairs k) :
    (∑ xy, exp (reward t (log (1+u)) ij xy)) ≤
      (Fintype.card (Pairs L) : ℝ) * exp (if ij ∈ rowPairs k then u/L else 0) := by
  by_cases h : ij ∈ rowPairs k
  · let hit := fun p : Pairs L => t ij.1 p.1 = t ij.2 p.2
    have small : (univ.filter hit).card ≤ L := by
      apply le_trans _ (show (univ : Finset (Fin L)).card ≤ L by simp)
      apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
      intro a ha b hb e
      have h1 : t ij.1 a.1 = t ij.2 a.2 := (mem_filter.mp ha).2
      have h2 : t ij.1 b.1 = t ij.2 b.2 := (mem_filter.mp hb).2
      exact Prod.ext e ((ht ij.2).injective (h1.symm.trans ((congrArg (t ij.1) e).trans h2)))
    have ex (p) : exp (reward t (log (1+u)) ij p) = 1 + (if hit p then u else 0) := by
      simp only [reward,h,true_and,hit]
      split <;> simp [exp_log (by positivity : 0 < 1+u)]
    simp_rw [ex]
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,
      ite_eq_left h]
    have hc : ((univ.filter hit).card:ℝ) ≤ L := by exact_mod_cast small
    have hl : (0:ℝ) < L := by positivity
    have e : (Fintype.card (Pairs L):ℝ) = L*(L:ℝ) := by simp [Pairs]
    rw [e]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hc hu.le]
  simp [reward,h]

private theorem mgf (t : Fin k → Fin L → ℕ) (ht : ∀ i, StrictMono (t i))
    (hL : 0 < L) (u : ℝ) (hu : 0 < u) :
    ∑ p : Draw k L, exp (randomInstanceHits p t * log (1+u)) ≤
      (Fintype.card (Draw k L) : ℝ) * exp ((rowPairs k).card * (u/L)) := by
  let f := reward t (log (1+u))
  have hh (p : Draw k L) : (randomInstanceHits p t : ℝ) * log (1+u) =
      ∑ ij, f ij (p ij) := by
    unfold f reward
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    simp only [randomInstanceHits,←filter_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [hh,exp_sum]
  rw [←Fintype.prod_sum (fun ij xy => exp (f ij xy))]
  apply le_trans (prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => (exp_pos _).le))
    (fun ij _ => step_moment t ht hL u hu ij))
  rw [prod_mul_distrib,prod_const,←exp_sum,←sum_filter,sum_const,nsmul_eq_mul]
  simp [Draw]

private theorem rows_lower (h : 2 ≤ k) : (k:ℝ)^2 ≤ 4 * (rowPairs k).card := by
  let f := fun p : Pairs k => if p.1 < p.2 then (1:ℝ) else 0
  have eq : ∑ p, f p = (rowPairs k).card := by rw [show f = _ from rfl]; simp [f,sum_boole,rowPairs]
  have swap : ∑ p : Pairs k, f p.swap = (rowPairs k).card :=
    (Equiv.sum_comp (Equiv.prodComm _ _) f).trans eq
  have single (p : Pairs k) :
      f p + f p.swap + (if p.1 = p.2 then (1:ℝ) else 0) = 1 := by
    rcases lt_trichotomy p.1 p.2 with g|g|g
    · simp [f,g,g.ne,g.not_gt]
    · simp [f,g]
    simp [f,g,g.ne',g.not_gt]
  have diag : (∑ p : Pairs k, (if p.1 = p.2 then (1:ℝ) else 0)) = k := by
    rw [Fintype.sum_prod_type]
    simp
  have hh := sum_congr (s₁:=univ) rfl (fun p _ => single p)
  rw [sum_add_distrib,sum_add_distrib,eq,swap,diag,sum_const,card_univ] at hh
  have hk : (2:ℝ) ≤ k := by exact_mod_cast h
  simp [Pairs] at hh
  nlinarith

private theorem entropy (L : ℕ) (hL : 0 < L) (d : ℝ) (hd : 0 < d) :
    ∃ k : ℕ, 2 ≤ k ∧ (k:ℝ)*L * log (k*(L:ℝ)) < (rowPairs k).card * d := by
  obtain ⟨a,ha⟩ := exists_nat_gt (12*L/d + L + 2)
  have hl : (0:ℝ) < L := by positivity
  have ax : 0 < 12*(L:ℝ)/d := by positivity
  have ha' : (2:ℝ) < a := by linarith
  have ge : (L:ℝ) < a := by linarith
  have hh : 12*L < (a:ℝ)*d := (div_lt_iff₀ hd).mp (by linarith)
  let k := a^2
  have he : (k:ℝ) = (a:ℝ)^2 := by simp [k]
  have hk : (2:ℝ) ≤ k := by nlinarith
  have hk' : 2 ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ)<a := by linarith
  have s : log (k*(L:ℝ)) ≤ 3*a := by
    rw [he,log_mul (by positivity) hl.ne',log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos hp,log_le_sub_one_of_pos hl]
  refine ⟨k,hk',?_⟩
  calc
    _ ≤ (k:ℝ)*L*(3*a) := mul_le_mul_of_nonneg_left s (by positivity)
    _ = (k:ℝ)*a/4*(12*L) := by ring
    _ < (k:ℝ)*a/4*(a*d) := mul_lt_mul_of_pos_left hh (by positivity)
    _ = (k:ℝ)^2/4*d := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [rows_lower hk']) hd.le

private abbrev Table (k L : ℕ) := Fin k → Fin L → Fin (k*L)
private def observe (t : Table k L) := fun i j => (t i j).val

private theorem compress (t : Fin k → Fin L → ℕ) (ht : ∀ i, StrictMono (t i)) :
    ∃ f : Table k L, (∀ i, StrictMono (observe f i)) ∧
      ∀ p, randomInstanceHits p t ≤ randomInstanceHits p (observe f) := by
  let S := univ.image (fun z : Fin k × Fin L => t z.1 z.2)
  have hm (i j) : t i j ∈ S := mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  have hc : S.card ≤ k*L := by
    simpa using (card_image_le (s:=univ) (f:= fun z : Fin k × Fin L => t z.1 z.2))
  let f : Table k L := fun i j => ⟨numBelow S (t i j),lt_of_lt_of_le (below_lt (hm _ _)) hc⟩
  refine ⟨f,fun i _ _ h => below_strict (hm _ _) (ht i h),fun p => card_le_card ?_⟩
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨a,congrArg (numBelow S) b⟩

private theorem select_draw (hL : 0 < L) (u : ℝ) (hu : 0 < u) :
    ∃ p : Draw k L, ∀ t : Fin k → Fin L → ℕ, (∀ i, StrictMono (t i)) →
      (randomInstanceHits p t : ℝ) * log (1+u) ≤
        log ((Fintype.card (Table k L)):ℝ) + (rowPairs k).card * (u/L) := by
  classical
  let T := univ.filter (fun t : Table k L => ∀ i, StrictMono (observe t i))
  let M := Fintype.card (Table k L)
  let D := Fintype.card (Draw k L)
  let W (t : Table k L) (p : Draw k L) := exp (randomInstanceHits p (observe t) * log (1+u))
  let C := exp ((rowPairs k).card * (u/L))
  have hp : Nonempty (Draw k L) := ⟨fun _ => (⟨0,hL⟩,⟨0,hL⟩)⟩
  have bound : (∑ p, ∑ t ∈ T, W t p) ≤ (∑ _p : Draw k L, (M:ℝ) * C) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _t ∈ T, (D:ℝ)*C := sum_le_sum (fun t ht =>
        mgf _ (mem_filter.mp ht).2 hL u hu)
      _ ≤ _ := by
        have h : T.card ≤ M := card_le_univ _
        have h' : (T.card:ℝ) ≤ M := by exact_mod_cast h
        rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
        have hc : 0 ≤ (D:ℝ)*C := mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le
        apply le_trans (mul_le_mul_of_nonneg_right h' hc)
        change (M:ℝ)*(D*C) ≤ D*(M*C)
        exact le_of_eq (mul_left_comm _ _ _)
  obtain ⟨p,_,good⟩ := exists_le_of_sum_le univ_nonempty bound
  refine ⟨p,fun t ht => ?_⟩
  obtain ⟨f,hf,better⟩ := compress t ht
  have hmem : f ∈ T := mem_filter.mpr ⟨mem_univ _,hf⟩
  have hs := (single_le_sum (f:=fun t => W t p) (fun _ _ => (exp_pos _).le) hmem).trans good
  have hM : 0 < (M:ℝ) := by
    have h : 0 < M := Fintype.card_pos_iff.mpr ⟨f⟩
    exact_mod_cast h
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (better p))
    (log_nonneg (show 1 ≤ 1+u by linarith)))
  apply exp_le_exp.mp
  rw [exp_add,exp_log hM]
  exact hs

theorem raw_weight_barrier (L : ℕ) (hL : 0 < L) (eps : ℝ) (heps : 0 < eps) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ p : (Fin k × Fin k) → Fin L × Fin L,
      ∀ t : Fin k → Fin L → ℕ, (∀ i, StrictMono (t i)) →
        (randomInstanceHits p t : ℝ) ≤ (1/(L:ℝ)+eps) * (rowPairs k).card := by
  let u := (L:ℝ)*eps/2
  have hu : 0 < u := by unfold u; positivity
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hs : 0 < log (1+u) := log_pos (by linarith)
  have hd : 0 < (1/L+eps)*log (1+u) - u/L := by
    apply sub_pos.mpr
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos
      (by positivity : 0 < 1+u)) (by positivity))
    field_simp
    unfold u
    nlinarith [mul_pos (mul_pos hl heps) (mul_pos hl heps)]
  obtain ⟨k,hk,h⟩ := entropy L hL _ hd
  obtain ⟨p,hp⟩ := select_draw (k:=k) hL u hu
  refine ⟨k,hk,p,fun t ht => ?_⟩
  have hcard : log (Fintype.card (Table k L) : ℝ) = (k:ℝ)*L * log (k*(L:ℝ)) := by
    simp only [Table,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,log_pow]
    ring
  have g := hp t ht
  rw [hcard] at g
  apply le_of_mul_le_mul_right _ hs
  linarith only [h,g]

end TraceDistortion
