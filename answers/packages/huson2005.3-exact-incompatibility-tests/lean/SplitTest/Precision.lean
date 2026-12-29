module

public import SplitTest.ScaleDefs
public import SplitTest.Scan

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {A T : Type} [Fintype A] {n : ℕ} {p : A → ℝ} {X : A → Table T}
  {s r u : ℝ}

theorem scale_tail (hn : 0 < n) (law : Law p) {f : A → ℝ} (hs : 0 < s)
    (b : ∀ x, f x ∈ Set.Icc (1-2*s) 1) (hr : 0 ≤ r) :
    chance (iid n p) (fun x => s*r < |estimate f x - avg p f|) ≤ 2 * tail n r := by
  let g (x : A) := s⁻¹ * (f x - (1-s))
  have unit (x : A) : g x ∈ Set.Icc (-1) 1 := by
    have hx := b x
    exact ⟨(le_inv_mul_iff₀ hs).mpr (by linarith [hx.1]),
      (inv_mul_le_iff₀ hs).mpr (by linarith [hx.2])⟩
  refine le_trans ((law.sample n).subset ?_) (two_tails n hn law unit hr)
  intro x event
  have avg_g : avg p g = s⁻¹ * (avg p f - (1-s)) := by
    unfold g
    rw [avg_mul,avg_sub,law.const]
  have est_g : estimate g x = s⁻¹ * (estimate f x - (1-s)) := by
    have nn : (0:ℝ) < n := by exact_mod_cast hn
    unfold g estimate
    rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rw [avg_g,est_g,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos (inv_pos.mpr hs)]
  exact (lt_inv_mul_iff₀ hs).mpr event

theorem scale_table {I : Type} [Fintype I] (e : I → T × T) (hn : 0 < n)
    (law : Law p) (b : RangeScale X s) (hr : 0 ≤ r) :
    chance (iid n p) (fun x => ∃ i,
      s*r < |observed X x (e i).1 (e i).2 - meanTable p X (e i).1 (e i).2|) ≤
        Fintype.card I * (2 * tail n r) := by
  let event (i : I) (x : Fin n → A) :=
    s*r < |observed X x (e i).1 (e i).2 - meanTable p X (e i).1 (e i).2|
  have aux (i : I) (_ : i ∈ univ) : chance (iid n p) (event i) ≤ 2 * tail n r :=
    scale_tail hn law b.1 (fun a => b.2 a (e i).1 (e i).2) hr
  exact ((law.sample n).union event).trans ((sum_le_sum aux).trans_eq
    (by simp [nsmul_eq_mul]))

theorem scaled_level [Fintype T] (hn : 0 < n) (law : Law p) (b : RangeScale X s)
    (unit : UnitTable (meanTable p X)) (tie : Ties (meanTable p X)) (hr : 0 ≤ r) :
    chance (iid n p) (scan X (s*r)) ≤ 2 * (Fintype.card T : ℝ)^2 * tail n r := by
  have t := scale_table (fun e : T × T => e) hn law b hr
  rw [Fintype.card_prod,Nat.cast_mul] at t
  refine le_trans ((law.sample n).subset ?_) (t.trans_eq (by ring))
  rintro x ⟨a,b,c,d,h,l⟩
  by_contra! h'
  exact covered unit tie _ (fun i j => h' (i,j)) a b c d h l

theorem resilient {v w : Table T} {a b c d : T}
    (hit : Separates w (s*(r+u)) a b c d)
    (ab : |v a b - w a b| ≤ s*u) (cd : |v c d - w c d| ≤ s*u)
    (ac : |v a c - w a c| ≤ s*u) (bd : |v b d - w b d| ≤ s*u)
    (ad : |v a d - w a d| ≤ s*u) (bc : |v b c - w b c| ≤ s*u) :
    Separates v (s*r) a b c d := by
  have mono (x y : ℝ) (e : x ≤ y) : clip x ≤ clip y :=
    max_le_max le_rfl (min_le_min le_rfl e)
  have hi (i j : T) (e : |v i j - w i j| ≤ s*u) :
      top v (s*r) i j ≤ top w (s*(r+u)) i j :=
    mono _ _ (by linarith [(abs_le.mp e).2])
  have lo (i j : T) (e : |v i j - w i j| ≤ s*u) :
      bottom w (s*(r+u)) i j ≤ bottom v (s*r) i j :=
    mono _ _ (by linarith [(abs_le.mp e).1])
  have bnd := mul_le_mul (hi _ _ ab) (hi _ _ cd) (clip_unit _).1 (clip_unit _).1
  exact ⟨(bnd.trans_lt hit.1).trans_le
      (mul_le_mul (lo _ _ ac) (lo _ _ bd) (clip_unit _).1 (clip_unit _).1),
    (bnd.trans_lt hit.2).trans_le
      (mul_le_mul (lo _ _ ad) (lo _ _ bc) (clip_unit _).1 (clip_unit _).1)⟩

theorem scaled_miss (hn : 0 < n) (law : Law p) (b : RangeScale X s)
    {i j k l : T} (dist : Four i j k l) (hu : 0 ≤ u)
    (hit : Separates (meanTable p X) (s*(r+u)) i j k l) :
    chance (iid n p) (fun x => ¬scan X (s*r) x) ≤ 12 * tail n u := by
  let e : Fin 6 → T × T := ![(i,j),(k,l),(i,k),(j,l),(i,l),(j,k)]
  have t := scale_table e hn law b hu
  rw [Fintype.card_fin] at t
  refine le_trans ((law.sample n).subset ?_) (t.trans_eq (by push_cast; ring))
  intro x miss
  by_contra! h
  exact miss ⟨i,j,k,l,dist,resilient hit (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)⟩

end SplitTest
