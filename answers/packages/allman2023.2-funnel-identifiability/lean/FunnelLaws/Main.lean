module

public import FunnelLaws.Defs

set_option autoImplicit false

@[expose] public section

namespace FunnelLaws
open Finset
noncomputable section
open scoped Classical

/-- `lem:reduce` -/
theorem arm_formula (A : Arm) (m u : ℝ) :
    A.run m u = (A.mass - A.hold)*m + A.hold*u := by
  unfold Arm.run Arm.mass Arm.hold
  rw [← sum_sub_distrib,sum_mul,sum_mul,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

/-- `lem:compress` -/
theorem collapse_arm (A : Arm) (h : A.valid) :
    0 < A.hold ∧ A.hold < A.mass ∧ A.collapse.valid ∧
    A.collapse.mass = A.mass ∧ A.collapse.hold = A.hold := by
  have p : 0 < A.hold := sum_pos (fun s hs =>
    mul_pos (h.2 s hs).2.2 (h.2 s hs).1) h.1
  have u : A.hold < A.mass := sum_lt_sum_of_nonempty h.1 fun s hs =>
    mul_lt_of_lt_one_right (h.2 s hs).2.2 (h.2 s hs).2.1
  have a := p.trans u
  refine ⟨p,u,⟨singleton_nonempty _,?_⟩,?_,?_⟩
  · intro s hs
    have e : s = A.hold / A.mass := mem_singleton.mp hs
    subst s
    exact ⟨div_pos p a,(div_lt_one a).mpr u,a⟩
  · simp [Arm.mass,Arm.collapse]
  · simp [Arm.hold,Arm.collapse,mul_div_cancel₀ _ a.ne']

/-- `thm:law` -/
theorem same_law {Ω : Type} (P Q : Routes) (K : Kernel Ω)
    (hp : P.valid) (hq : Q.valid) (eq : P.summary = Q.summary) :
    law P K = law Q K := by
  simp only [Routes.summary,Prod.mk.injEq] at eq
  have a : P.a.mass = Q.a.mass := by linarith [hp.2.2,hq.2.2,eq.1]
  funext o
  simp only [law, arm_formula, a, eq.1, eq.2.1, eq.2.2]

/-- `thm:law` -/
theorem compress_law {Ω : Type} (P : Routes) (K : Kernel Ω) (hp : P.valid) :
    P.collapse.valid ∧ P.collapse.summary = P.summary ∧ law P.collapse K = law P K := by
  obtain ⟨_,_,b,bm,bh⟩ := collapse_arm P.b hp.1
  obtain ⟨_,_,a,am,ah⟩ := collapse_arm P.a hp.2.1
  have ok : P.collapse.valid := ⟨b,a,by simpa [Routes.collapse,bm,am] using hp.2.2⟩
  have eq : P.collapse.summary = P.summary := by simp [Routes.summary,Routes.collapse,bm,bh,ah]
  exact ⟨ok,eq,same_law _ _ K ok hp eq⟩

lemma recover {u v s t : ℝ} (e : tri u v = tri s t) : u = s ∧ v = t := by
  have a := congrFun e 0
  have b := congrFun e 1
  have c := congrFun e 2
  norm_num [tri] at a b c
  constructor <;> linarith

/-- `thm:inverse` -/
theorem quartet_inverse (x z : ℝ) (P Q : Routes) (hx : x < 1)
    (hp : P.valid) (hq : Q.valid) :
    quartets x P = quartets z Q ↔ x = z ∧ P.summary = Q.summary := by
  constructor
  · intro h
    have c := (recover (u:=1-x) (v:=0) (s:=1-z) (t:=0) (congrFun h 0)).1
    have e : x = z := by linarith
    subst z
    have j : tri (P.b.mass * (1-x)) (P.a.mass - P.a.hold) =
        tri (Q.b.mass * (1-x)) (Q.a.mass - Q.a.hold) := congrFun h 1
    have k : tri (P.b.mass - P.b.hold) (P.a.mass * (1-x)) =
        tri (Q.b.mass - Q.b.hold) (Q.a.mass * (1-x)) := congrFun h 4
    have f := mul_right_cancel₀ (sub_ne_zero.mpr hx.ne') (recover j).1
    refine ⟨rfl,?_⟩
    simp only [Routes.summary,Prod.mk.injEq]
    exact ⟨f,by linarith [(recover k).1], by linarith [hp.2.2,hq.2.2,(recover j).2]⟩
  · rintro ⟨rfl,eq⟩
    simp only [Routes.summary,Prod.mk.injEq] at eq
    have a : P.a.mass = Q.a.mass := by linarith [hp.2.2,hq.2.2,eq.1]
    funext q
    simp only [quartets,a,eq.1,eq.2.1,eq.2.2]

/-- `lem:push` -/
theorem push_margins {Ω : Type} [Fintype Ω] (P : Routes) (K : Kernel Ω)
    (read : Fin 5 → Ω → Fin 3) (q : Fin 5) (i : Fin 3) :
    margin read (law P K) q i = law P (marginals read K) (q,i) := by
  simp only [margin,law,marginals,arm_formula,mul_sum,←sum_add_distrib]
  refine sum_congr rfl (fun o _ => ?_)
  by_cases e : read q o = i <;> simp [e]

/-- `lem:push` -/
theorem quartet_table (P : Routes) (x : ℝ) (hp : P.valid) (q : Fin 5) (i : Fin 3) :
    law P (cut x) (q,i) = quartets x P q i := by
  have e : P.a.mass = 1 - P.b.mass := by linarith [hp.2.2]
  fin_cases q <;> fin_cases i <;>
    norm_num [law,arm_formula,quartets,cut,tri,e] <;> ring

/-- `thm:full` -/
theorem full_iff {Ω : Type} [Fintype Ω] (x : ℝ) (P Q : Routes) (K : Kernel Ω)
    (read : Fin 5 → Ω → Fin 3) (hx : x < 1) (hp : P.valid) (hq : Q.valid)
    (hm : marginals read K = cut x) :
    law P K = law Q K ↔ P.summary = Q.summary := by
  refine ⟨fun e => ?_,same_law P Q K hp hq⟩
  have get (R : Routes) (hr : R.valid) : margin read (law R K) = quartets x R := by
    funext q i
    rw [push_margins,hm,quartet_table R x hr]
  exact ((quartet_inverse x x P Q hx hp hq).mp
    ((get P hp).symm.trans ((congrArg (margin read) e).trans (get Q hq)))).2

lemma expand_one (A : Arm) (h : A.valid) :
    ∃ B : Arm, B.valid ∧ B.sites.card = A.sites.card + 1 ∧
      B.mass = A.mass ∧ B.hold = A.hold := by
  let t := A.sites.min' h.1
  have ht : t ∈ A.sites := min'_mem _ _
  obtain ⟨pos,hi,wt⟩ := h.2 t ht
  let S := A.sites.erase t
  have old : ∀ z ∈ S, t < z := fun z hz =>
    lt_of_le_of_ne (min'_le _ z (mem_erase.mp hz).2) (mem_erase.mp hz).1.symm
  let R := insert (1:ℝ) S
  have hr : R.Nonempty := insert_nonempty _ _
  let u := R.min' hr
  have gt : t < u := by
    rcases mem_insert.mp (show u ∈ R from min'_mem _ _) with j|j
    · exact j.symm ▸ hi
    · exact old _ j
  have hu : u ≤ 1 := min'_le _ _ (mem_insert_self _ _)
  let d := min t (u-t) / 2
  have hd : 0 < d := half_pos (lt_min pos (by linarith))
  have sm : d < t := by dsimp [d]; linarith [min_le_left t (u-t)]
  have lg : t + d < u := by dsimp [d]; linarith [min_le_right t (u-t)]
  let l := t - d
  let r := t + d
  have p : 0 < l := sub_pos.mpr sm
  have q : l < r := by unfold l r; linarith
  have w : r < u := lg
  have f : ∀ z ∈ S, u ≤ z := fun z hz => min'_le _ _ (mem_insert_of_mem hz)
  have hl : l ∉ S := fun a => (q.trans w).not_ge (f _ a)
  have j : r ∉ S := fun a => w.not_ge (f _ a)
  have i : r ∉ insert l S := by simp [q.ne',j]
  let b := fun x => if x ∈ S then A.weight x else A.weight t / 2
  let B : Arm := ⟨insert r (insert l S),b⟩
  have repl : insert t S = A.sites := insert_erase ht
  have absent : t ∉ S := notMem_erase _ _
  refine ⟨B,⟨insert_nonempty _ _,?_⟩,?_,?_,?_⟩
  · intro s hs
    change s ∈ insert r (insert l S) at hs
    rcases mem_insert.mp hs with h1|h1
    · subst s
      exact ⟨p.trans q,w.trans_le hu,by simpa [B,b,j] using half_pos wt⟩
    rcases mem_insert.mp h1 with h2|h2
    · subst s
      exact ⟨p,q.trans_le (w.le.trans hu),by simpa [B,b,hl] using half_pos wt⟩
    simpa [B,b,h2] using h.2 s (mem_erase.mp h2).2
  · change (insert r (insert l S)).card = A.sites.card + 1
    rw [card_insert_of_notMem i,card_insert_of_notMem hl,←card_erase_add_one ht]
  · have eq : (∑ s ∈ S, b s) = ∑ s ∈ S, A.weight s :=
      sum_congr rfl fun s hs => ite_eq_left hs
    change ∑ s ∈ insert r (insert l S), b s = ∑ s ∈ A.sites, A.weight s
    rw [sum_insert i,sum_insert hl,eq,←repl,sum_insert absent]
    simp only [b,ite_eq_right hl,ite_eq_right j]
    ring
  · have eq : (∑ s ∈ S, b s * s) = ∑ s ∈ S, A.weight s * s :=
      sum_congr rfl fun s hs => by simp [b,hs]
    change ∑ s ∈ insert r (insert l S), b s * s = ∑ s ∈ A.sites, A.weight s * s
    rw [sum_insert i,sum_insert hl,eq,←repl,sum_insert absent]
    simp only [b,ite_eq_right hl,ite_eq_right j]
    unfold r l
    ring

/-- `thm:levels` -/
theorem all_levels {Ω : Type} (P : Routes) (K : Kernel Ω) (hp : P.valid) (n : ℕ) :
    ∃ Q : Routes, Q.valid ∧ Q.b.sites.card = n+1 ∧ Q.a.sites.card = 1 ∧
      Q.summary = P.summary ∧ law Q K = law P K := by
  induction n with
  | zero =>
    obtain ⟨ok,eq,lawEq⟩ := compress_law P K hp
    exact ⟨P.collapse,ok,card_singleton _,card_singleton _,eq,lawEq⟩
  | succ n ih =>
    obtain ⟨Q,hq,nb,na,eq,_⟩ := ih
    obtain ⟨B,h,k,m,u⟩ := expand_one Q.b hq.1
    let R := Routes.mk B Q.a
    have hr : R.valid := ⟨h,hq.2.1,by rw [m];exact hq.2.2⟩
    have e : R.summary = P.summary := by rw [←eq];simp [R,Routes.summary,m,u]
    exact ⟨R,hr,k.trans (congrArg (·+1) nb),na,e,same_law _ _ K hr hp e⟩

/-- `thm:levels` -/
theorem average_success {Ω I : Type} [Fintype Ω] [Fintype I]
    (P : Routes) (K : Kernel Ω) (hp : P.valid)
    (Q : I → Routes) (ok : ∀ i, (Q i).valid) (same : ∀ i, (Q i).summary = P.summary)
    (decideLevel : Ω → I → ℝ)
    (norm : ∑ o, law P K o = 1) (sum : ∀ o, ∑ i, decideLevel o i = 1) :
    (∑ i, ∑ o, law (Q i) K o * decideLevel o i) = 1 := by
  simp_rw [fun i => same_law _ _ K (ok i) hp (same i)]
  rw [sum_comm]
  simp_rw [← mul_sum,sum,mul_one]
  exact norm

/-- `lem:ramp` -/
theorem ramp_formula (S : Finset ℝ) (w : ℝ → ℝ) (z : ℝ) (hz : 0 < z) :
    z * (∑ t ∈ S, w t * max 0 (1-t/z)) = ramp S w z := by
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_left_comm, mul_max_of_nonneg _ _ hz.le,mul_zero,mul_sub,mul_one,
      mul_div_cancel₀ _ hz.ne']

/-- `thm:times` -/
theorem ramp_second (S : Finset ℝ) (w : ℝ → ℝ) (s h : ℝ) (hs : s ∈ S)
    (hp : 0 < h) (sep : ∀ t ∈ S, t ≠ s → h ≤ |t-s|) :
    ramp S w (s+h) - 2*ramp S w s + ramp S w (s-h) = h * w s := by
  unfold ramp
  rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,sum_eq_single s]
  · rw [max_eq_right (by linarith : 0 ≤ s+h-s),max_eq_left (by linarith : s-s ≤ 0),
         max_eq_left (by linarith : s-h-s ≤ 0)]
    ring
  · intro t ht ne
    have b := sep t ht ne
    rcases le_total t s with g|g
    · rw [abs_of_nonpos (by linarith)] at b
      rw [max_eq_right (by linarith : 0 ≤ s+h-t),max_eq_right (by linarith : 0 ≤ s-t),
          max_eq_right (by linarith : 0 ≤ s-h-t)]
      ring
    · rw [abs_of_nonneg (by linarith)] at b
      rw [max_eq_left (by linarith : s+h-t ≤ 0),max_eq_left (by linarith : s-t ≤ 0),
          max_eq_left (by linarith : s-h-t ≤ 0)]
      ring
  · intro u
    exact (u hs).elim

/-- `thm:times` -/
theorem times_recover (S : Finset ℝ) (v w : ℝ → ℝ) (l r : ℝ)
    (bound : ∀ t ∈ S, l < t ∧ t < r)
    (eq : ∀ z ∈ Set.Icc l r, ramp S v z = ramp S w z) :
    ∀ s ∈ S, v s = w s := by
  intro s hs
  let G := insert (s-l) (insert (r-s) ((S.erase s).image fun t => |t-s|))
  have ne : G.Nonempty := insert_nonempty _ _
  let h := G.min' ne
  have hl : h ≤ s-l := min'_le _ _ (mem_insert_self _ _)
  have hr : h ≤ r-s := min'_le _ _ (mem_insert_of_mem (mem_insert_self _ _))
  have sep : ∀ t ∈ S, t ≠ s → h ≤ |t-s| := fun t ht a =>
    min'_le _ _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨a,ht⟩))))
  have hp : 0 < h := by
    have u : h ∈ G := min'_mem _ _
    rcases mem_insert.mp u with a|a
    · rw [a]; exact sub_pos.mpr (bound s hs).1
    rcases mem_insert.mp a with b|b
    · rw [b]; exact sub_pos.mpr (bound s hs).2
    obtain ⟨t,ht,b⟩ := mem_image.mp b
    rw [←b]
    exact abs_pos.mpr (sub_ne_zero.mpr (mem_erase.mp ht).1)
  have u := ramp_second S v s h hs hp sep
  rw [eq (s+h) ⟨by linarith,by linarith⟩,eq s ⟨by linarith,by linarith⟩,
      eq (s-h) ⟨by linarith,by linarith⟩,ramp_second S w s h hs hp sep] at u
  exact mul_left_cancel₀ hp.ne' u.symm

/-- `thm:times` -/
theorem times_stability (S : Finset ℝ) (v w : ℝ → ℝ) (s h ε : ℝ) (hs : s ∈ S)
    (hp : 0 < h) (sep : ∀ t ∈ S, t ≠ s → h ≤ |t-s|)
    (left : |ramp S v (s-h) - ramp S w (s-h)| ≤ ε)
    (mid : |ramp S v s - ramp S w s| ≤ ε)
    (right : |ramp S v (s+h) - ramp S w (s+h)| ≤ ε) :
    h * |v s - w s| ≤ 4*ε := by
  rw [← abs_of_pos hp,←abs_mul,abs_le]
  have b := ramp_second S v s h hs hp sep
  have a := ramp_second S w s h hs hp sep
  rw [abs_le] at left mid right
  constructor <;> linarith

end
end FunnelLaws
