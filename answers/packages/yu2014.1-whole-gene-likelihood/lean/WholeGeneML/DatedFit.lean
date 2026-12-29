module

public import WholeGeneML.Corners

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {I P : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]

omit [Fintype I] in
lemma blend_slots {c : I → ℝ} {s t : Slots S ℝ} {δ : ℝ}
    (a : divides c s) (b : divides c t) (p : ∀ i j, 0 < t i j)
    (h : δ ∈ Set.Ioc (0:ℝ) 1) :
    divides c (perturbed s t δ) ∧ ∀ i j, 0 < perturbed s t δ i j := by
  have u (i j) : 0 < perturbed s t δ i j :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.2) (a.1 i j)) (mul_pos h.1 (p i j))
  refine ⟨⟨fun i j => (u i j).le,fun i => ?_⟩,u⟩
  simp only [perturbed,sum_add_distrib,← mul_sum,a.2,b.2];ring

lemma exposure_change (a : Slots S ℕ) (s t : Slots S ℝ) (δ : ℝ) :
    exposure a (perturbed s t δ) = (1-δ)*exposure a s + δ*exposure a t := by
  simp only [exposure,perturbed,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring

lemma exposure_pos (a : Slots S ℕ) (s : Slots S ℝ) (p : ∀ i j, 0 ≤ s i j) :
    0 ≤ exposure a s := sum_nonneg fun i _ =>
      sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (p i j)

lemma dated_retains (x y : P → ℝ) (g : cube x) {ρ : ℝ} (p : 0 < ρ) (q : ρ ≤ 1)
    (u : tracks ρ x y) (s t : Slots S ℝ) (δ : ℝ) (j : 0 ≤ δ) (e : ∀ i b, 0 ≤ s i b)
    (L : List (Term S P)) (r : ℕ) (a : ℝ)
    (bound : ∀ b ∈ L, b.routing.depth ≤ r ∧ exposure b.charge t ≤ a) :
    Real.exp (-δ*a) * ρ^r * total L x s ≤ total L y (perturbed s t δ) := by
  induction L with
  | nil => simp [total]
  | cons b L ih =>
    have f := bound b (by simp)
    have h := ih (fun d h => bound d (by simp [h]))
    change _ * (b.eval x s + total L x s) ≤ b.eval _ _ + total L _ _
    rw [mul_add]
    refine add_le_add ?_ h
    rw [Term.eval,Term.eval,mul_mul_mul_comm,← Real.exp_add]
    have w : ρ^r * b.routing.value x ≤ b.routing.value y :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.le q f.1) (nonneg _ x g)).trans
        (Proof.retention _ _ _ g _ p.le q u)
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) w
      (mul_nonneg (pow_nonneg p.le _) (nonneg _ x g)) (Real.exp_pos _).le
    rw [exposure_change]
    linarith [mul_nonneg j (exposure_pos b.charge s e),mul_le_mul_of_nonneg_left f.2 j]

lemma term_limits (L : List (Term S P)) (t : Slots S ℝ) :
    ∀ b ∈ L, b.routing.depth ≤ limitDepth L ∧ exposure b.charge t ≤ limitTime L t := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro b e
    simp only [limitDepth,limitTime,List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp e with rfl | r
    · exact ⟨le_max_left _ _,le_max_left _ _⟩
    · exact ⟨(ih b r).1.trans (le_max_right _ _),(ih b r).2.trans (le_max_right _ _)⟩

/-- `thm:datefit` A corner and an interior inheritance grid control the dated likelihood even at an open age boundary. -/
theorem Proof.dated_fit {I P : Type} {S : I → Type} [Fintype P] [Fintype I]
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (d : Data S P) (c : I → ℝ) (p : ∀ i, 0 < c i)
    (t : Slots S ℝ) (b : divides c t) (a : ∀ i j, 0 < t i j)
    (δ : ℝ) (h : δ ∈ Set.Ioc (0:ℝ) 1) (k : ℕ) :
    ∃ (q : ∀ i, S i) (j : P → Fin (k+1)),
      let u := perturbed (corner c q) t δ
      divides c u ∧ (∀ i r, 0 < u i r) ∧ interior (point k j) ∧
        ∀ x s, cube x → divides c s →
          Real.exp (-δ * limitTime (joined d) t) * fraction k ^ limitDepth (joined d) *
            dated d x s ≤ dated d (point k j) u := by
  let score (z : (∀ i, S i) × (P → Fin (k+1))) :=
    dated d (point k z.2) (perturbed (corner c z.1) t δ)
  obtain ⟨⟨q,j⟩,_,w⟩ := exists_max_image univ score univ_nonempty
  have e : divides c (corner c q) := by
    refine ⟨fun i r => ?_,fun i => by simp [corner]⟩
    unfold corner
    split
    · exact (p i).le
    · exact le_rfl
  obtain ⟨e',g'⟩ := blend_slots e b a h
  refine ⟨q,j,e',g',grid_valid _ _,fun x s g v => ?_⟩
  obtain ⟨r,t',l⟩ := Proof.dated_corner d c s p v x g
  obtain ⟨m,_,o⟩ := Proof.rounding k x g
  have rho := rho_range k
  apply le_trans _ (w (r,m) (mem_univ _))
  apply le_trans (mul_le_mul_of_nonneg_left l
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg rho.1.le _)))
  unfold score
  rw [Proof.dated_value,Proof.dated_value]
  exact dated_retains _ _ g rho.1 rho.2 o _ _ _ h.1.le t'.1 _ _ _ (term_limits _ _)

end
end WholeGeneML
