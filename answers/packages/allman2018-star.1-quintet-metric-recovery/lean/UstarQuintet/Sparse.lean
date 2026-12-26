import UstarQuintet.Inversion

namespace UstarQuintet

theorem cat_three_coordinates (p : Parameters) :
    catB (caterpillar p) = p.x*p.y^3*(1+p.z^6/5) ∧
    catC (caterpillar p) = p.x*p.y^3+(2-p.x)*p.y := by
  norm_num [catB, catC, catX, caterpillar] <;> constructor <;> ring

/-- Three split marginals suffice for the fixed rooted caterpillar. -/
theorem caterpillar_three_identifies (p q : Parameters) (hp : Positive p) (hq : Positive q)
    (h0 : caterpillar p 0 = caterpillar q 0)
    (h1 : caterpillar p 1 = caterpillar q 1)
    (h7 : caterpillar p 7 = caterpillar q 7) : p = q := by
  have hpx := (cat_coordinates p).1
  have hqx := (cat_coordinates q).1
  have hx : p.x = q.x := by
    dsimp [catX] at hpx hqx
    linarith
  have hB : catB (caterpillar p) = catB (caterpillar q) := by
    dsimp [catB, catX]
    rw [h0,h1]
  have hC : catC (caterpillar p) = catC (caterpillar q) := by
    unfold catC
    rw [hB,h7]
  rw [(cat_three_coordinates p).1,(cat_three_coordinates q).1,←hx] at hB
  rw [(cat_three_coordinates p).2,(cat_three_coordinates q).2,←hx] at hC
  have hs : 0 ≤ p.y^2+p.y*q.y+q.y^2 :=
    add_nonneg (add_nonneg (sq_nonneg p.y) (mul_nonneg hp.2.1.1.le hq.2.1.1.le))
      (sq_nonneg q.y)
  have hf : 0 < p.x*(p.y^2+p.y*q.y+q.y^2)+2-p.x := by
    have hn := mul_nonneg hp.1.1.le hs
    linarith [hp.1.2]
  have he : (p.y-q.y)*(p.x*(p.y^2+p.y*q.y+q.y^2)+2-p.x) = 0 := by
    calc
      _ = (p.x*p.y^3+(2-p.x)*p.y) -
        (p.x*q.y^3+(2-p.x)*q.y) := by ring
      _ = 0 := sub_eq_zero.mpr hC
  have hy : p.y = q.y := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (ne_of_gt hf))
  rw [←hy] at hB
  have hv : p.x*p.y^3 ≠ 0 := ne_of_gt (mul_pos hp.1.1 (pow_pos hp.2.1.1 3))
  have hzmul : p.x*p.y^3*(p.z^6-q.z^6) = 0 := by nlinarith [hB]
  have hzpow : p.z^6 = q.z^6 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hzmul).resolve_left hv)
  have hz := nonnegative_power_injective p.z q.z hp.2.2.1.le hq.2.2.1.le 6
    (by norm_num) hzpow
  cases p
  cases q
  simp_all

/-- Three split marginals suffice for the fixed rooted balanced shape. -/
theorem balanced_three_identifies (p q : Parameters) (hp : Positive p) (hq : Positive q)
    (h0 : balanced p 0 = balanced q 0)
    (h1 : balanced p 1 = balanced q 1)
    (h2 : balanced p 2 = balanced q 2) : p = q := by
  have hx : balX (balanced p) = balX (balanced q) := by
    dsimp [balX]; rw [h0,h1]
  have hy : balY2 (balanced p) = balY2 (balanced q) := by
    dsimp [balY2,balT,balU,balX]; rw [h0,h1,h2]
  have hz : balZ2 (balanced p) = balZ2 (balanced q) := by
    dsimp [balZ2,balT,balU,balX]; rw [h0,h1,h2]
  rcases balanced_inverse p (ne_of_gt hp.1.1) (ne_of_gt hp.2.1.1)
    (ne_of_gt hp.2.2.1) with ⟨hpx,hpy,hpz⟩
  rcases balanced_inverse q (ne_of_gt hq.1.1) (ne_of_gt hq.2.1.1)
    (ne_of_gt hq.2.2.1) with ⟨hqx,hqy,hqz⟩
  rw [hpx,hqx] at hx
  rw [hpy,hqy] at hy
  rw [hpz,hqz] at hz
  have hyy := nonnegative_power_injective p.y q.y hp.2.1.1.le hq.2.1.1.le 2
    (by norm_num) hy
  have hzz := nonnegative_power_injective p.z q.z hp.2.2.1.le hq.2.2.1.le 2
    (by norm_num) hz
  cases p
  cases q
  simp_all

/-- Three split marginals suffice for the fixed rooted pseudocaterpillar. -/
theorem pseudo_three_identifies (p q : Parameters) (hp : Positive p) (hq : Positive q)
    (h0 : pseudo p 0 = pseudo q 0)
    (h2 : pseudo p 2 = pseudo q 2)
    (h9 : pseudo p 9 = pseudo q 9) : p = q := by
  have hx : pcX (pseudo p) = pcX (pseudo q) := by
    dsimp [pcX,pcH,pcDelta,pcA,pcB]; rw [h0,h2,h9]
  have hy : pcY (pseudo p) = pcY (pseudo q) := by
    dsimp [pcY,pcH,pcDelta,pcA,pcB]; rw [h0,h2,h9]
  have hz : pcZ6 (pseudo p) = pcZ6 (pseudo q) := by
    unfold pcZ6; rw [hx,hy,h2]
  rcases pseudo_inverse p hp.1.1 hp.2.1.1 with ⟨hpx,hpy,hpz⟩
  rcases pseudo_inverse q hq.1.1 hq.2.1.1 with ⟨hqx,hqy,hqz⟩
  rw [hpx,hqx] at hx
  rw [hpy,hqy] at hy
  rw [hpz,hqz] at hz
  have hzz := nonnegative_power_injective p.z q.z hp.2.2.1.le hq.2.2.1.le 6
    (by norm_num) hz
  cases p
  cases q
  simp_all

end UstarQuintet
