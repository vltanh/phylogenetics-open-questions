import NonnegativeOLS.Defs

open scoped BigOperators
namespace NonnegativeOLS

theorem loss_add {P : Type*} [Fintype P] (r v : P → ℝ) (t : ℝ) :
    loss (fun p => r p + t*v p) = loss r + 2*t*dot r v + t^2*loss v := by
  calc
    _ = ∑ p, ((r p)^2 + (2*t)*(r p*v p) + t^2*(v p)^2) := by
      unfold loss
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ = _ := by simp only [loss, dot, Finset.sum_add_distrib, Finset.mul_sum]

theorem local_ray_inner {P : Type*} [Fintype P] (r v : P → ℝ) (h : LocalRay r v) : 0 ≤ dot r v := by
  rcases h with ⟨δ, hδ, h⟩
  by_contra! hneg
  let a := dot r v
  let b := loss v
  have ha : a < 0 := hneg
  have hb : 0 ≤ b := by
    dsimp [b, loss]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp : 0 < b+1 := by linarith
  let q := -a/(b+1)
  let t := min δ q
  have hq : 0 < q := div_pos (neg_pos.mpr ha) hp
  have ht : 0 < t := lt_min hδ hq
  have htd : t ≤ δ := min_le_left _ _
  have htq : t ≤ -a/(b+1) := min_le_right _ _
  have htb : t*(b+1) ≤ -a := (le_div_iff₀ hp).mp htq
  have hn : 2*a+t*b < 0 := by nlinarith only [htb, ha, ht]
  have hh := h t ht.le htd
  rw [loss_add] at hh
  change loss r ≤ loss r + 2*t*a + t^2*b at hh
  have hpoly : 0 ≤ t*(2*a+t*b) := by nlinarith only [hh]
  exact (not_lt_of_ge hpoly) (mul_neg_of_pos_of_neg ht hn)

theorem normal_of_free {P : Type*} [Fintype P] (r v : P → ℝ)
    (h : Free r v) : dot r v = 0 := by
  have hn := local_ray_inner r (fun p => -v p) h.2
  have he : dot r (fun p => -v p) = -dot r v := by
    simp [dot, mul_neg, Finset.sum_neg_distrib]
  rw [he] at hn
  linarith [local_ray_inner r v h.1]

theorem block_zero {G : Type*} [Fintype G] [DecidableEq G] (C : G → G → ℝ)
    (hd : ∀ i, C i i = 0) (hr : ∀ i, (∑ j, C i j) = 0)
    (hp : ∀ i j, i ≠ j → 0 ≤ (∑ l, C i l) + (∑ l, C j l) - 2*C i j) :
    ∀ i j, C i j = 0 := by
  have hle : ∀ i j, C i j ≤ 0 := by
    intro i j
    by_cases h : i = j
    · subst j
      simp [hd]
    · have h0 := hp i j h
      rw [hr i, hr j] at h0
      linarith
  intro i j
  have hs : (Finset.univ.erase j).sum (C i) ≤ 0 :=
    Finset.sum_nonpos (fun k _ => hle i k)
  have he : (Finset.univ.erase j).sum (C i) + C i j = ∑ k, C i k :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  linarith [hr i, hle i j]

theorem normal_of_block {P : Type*} [Fintype P] (r v : P → ℝ)
    (h : BlockCertificate r v) : dot r v = 0 := by
  rcases h with ⟨k, C, side, hd, hr, hp, hcol⟩
  have hz := block_zero C hd hr hp
  rw [hcol]
  simp [hz]

theorem dot_lin {E P : Type*} [Fintype E] [Fintype P]
    (r : P → ℝ) (A : E → P → ℝ) (z : E → ℝ) :
    dot r (lin A z) = ∑ e, z e * dot r (A e) := by
  unfold dot lin
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem normal_min {E P : Type*} [Fintype E] [Fintype P]
    (A : E → P → ℝ) (w : E → ℝ) (d : P → ℝ)
    (hn : ∀ e, dot (residual A w d) (A e) = 0) :
    ∀ z, score A w d ≤ score A z d := by
  intro z
  let r := residual A w d
  let q := lin A (fun e => z e-w e)
  have hq : dot r q = 0 := by
    change dot r (lin A (fun e => z e-w e)) = 0
    rw [dot_lin]
    simp [r, hn]
  have hres : residual A z d = fun p => r p + 1*q p := by
    funext p
    simp only [r, q, residual, lin, sub_mul, Finset.sum_sub_distrib, one_mul]
    ring
  have hb : 0 ≤ loss q := by
    unfold loss
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold score
  change loss r ≤ loss (residual A z d)
  rw [hres, loss_add, hq]
  nlinarith only [hb]

theorem refined_min {S E P : Type*} [Fintype E] [Fintype P]
    (A : S → E → P → ℝ) (pendant : S → E → Prop) (d : P → ℝ)
    (t : S) (w : E → ℝ) (s : S) (v : E → ℝ)
    (hb : Best A pendant d t w) (hr : Refined A pendant d t w s v) :
    (∀ e, 0 ≤ v e) ∧ Best A pendant d s v ∧
    (∀ z, score (A s) v d ≤ score (A s) z d) := by
  rcases hr with ⟨hf, heq, hcols, hpend⟩
  have hn : ∀ e, dot (residual (A s) v d) (A s e) = 0 := by
    intro e
    rcases hcols e with h | h
    · exact normal_of_free _ _ h
    · exact normal_of_block _ _ h
  have hnn : ∀ e, 0 ≤ v e := by
    intro e
    by_cases hp : pendant s e
    · rcases hpend e hp hn with ⟨a,b,c,h,h'⟩
      linarith
    · exact hf e hp
  have hscore : score (A s) v d = score (A t) w d := by
    unfold score residual
    rw [← heq]
  refine ⟨hnn, ?_, normal_min (A s) v d hn⟩
  intro u z hz
  rw [hscore]
  exact hb u z hz

theorem global_rejection_exact {S E P : Type*} [Fintype E] [Fintype P]
    (A : S → E → P → ℝ) (pendant : S → E → Prop) (d : P → ℝ)
    (hmin : ∃ t w, Feasible pendant t w ∧ Best A pendant d t w)
    (hrefine : ∀ t w, Feasible pendant t w → Best A pendant d t w →
      ∃ s v, Refined A pendant d t w s v) :
    ∃ s v, (∀ e, 0 ≤ v e) ∧ Best A pendant d s v ∧
      (∀ z, score (A s) v d ≤ score (A s) z d) := by
  rcases hmin with ⟨t,w,ht,hb⟩
  rcases hrefine t w ht hb with ⟨s,v,hr⟩
  exact ⟨s,v,refined_min A pendant d t w s v hb hr⟩

theorem strict_pendant_positive (a b c w : ℝ) (h : c < a+b) (he : 2*w = a+b-c) : 0 < w := by
  linarith

theorem bad_pendant (w : ℝ) (h : 2*w = 1+1-3) : w = -1/2 := by
  linarith

theorem nonmetric_three (x y z : ℝ) (h : ∀ a b c : ℝ, loss3 x y z ≤ loss3 a b c) :
    x = -1/2 := by
  have hh := h (-1/2) (3/2) (3/2)
  norm_num [loss3] at hh
  have h1 : (x+y-1)^2 = 0 := by
    nlinarith only [hh, sq_nonneg (x+y-1), sq_nonneg (x+z-1), sq_nonneg (y+z-3)]
  have h2 : (x+z-1)^2 = 0 := by
    nlinarith only [hh, sq_nonneg (x+y-1), sq_nonneg (x+z-1), sq_nonneg (y+z-3)]
  have h3 : (y+z-3)^2 = 0 := by
    nlinarith only [hh, sq_nonneg (x+y-1), sq_nonneg (x+z-1), sq_nonneg (y+z-3)]
  have h1' : x+y-1 = 0 := by
    by_contra hne
    exact (ne_of_gt (sq_pos_of_ne_zero hne)) h1
  have h2' : x+z-1 = 0 := by
    by_contra hne
    exact (ne_of_gt (sq_pos_of_ne_zero hne)) h2
  have h3' : y+z-3 = 0 := by
    by_contra hne
    exact (ne_of_gt (sq_pos_of_ne_zero hne)) h3
  linarith

theorem quartet_obstruction : (3/4+3/4 : ℝ) = 3/2 ∧ (3/4+3/4-1/2 : ℝ) = 1 ∧
    ¬ FourPoint (3 : ℝ) 2 2 := by
  norm_num [FourPoint]

end NonnegativeOLS
