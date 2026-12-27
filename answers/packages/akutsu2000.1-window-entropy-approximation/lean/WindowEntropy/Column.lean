module
public import WindowEntropy.Defs

/-! Selecting letters by likelihood ratio and comparing their information. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset Real
variable {n A : ℕ}

theorem hist_sum (x : Fin n → Fin A) (f : Fin A → ℝ) :
    ∑ a, hist x a * f a = (∑ i, f (x i))/n := by
  simp only [hist,div_mul_eq_mul_div,←sum_div,sum_mul]
  rw [sum_comm]
  simp

theorem hist_total (x : Fin n → Fin A) (hn : 0<n) : ∑ a, hist x a = 1 := by
  simpa [hn.ne'] using hist_sum x (fun _ => 1)

theorem hist_nonneg (x : Fin n → Fin A) (a : Fin A) : 0 ≤ hist x a := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro i _
  split <;> simp

theorem hist_pos (x : Fin n → Fin A) (hn : 0<n) (a : Fin A) :
    0 < hist x a ↔ ∃ i, x i = a := by
  simp only [hist,sum_boole]
  rw [div_pos_iff_of_pos_right (by positivity)]
  simp [card_pos,Finset.Nonempty]

theorem gibbs {p t q : Fin A → ℝ} (pp : ∀ a,0 ≤ p a) (pt : ∀ a,0 ≤ t a)
    (pq : ∀ a,0 < q a) (ps : ∑ a,p a=1) (ts : ∑ a,t a=1)
    (support : ∀ a,0 < t a → 0 < p a) :
    ∑ a, t a * log (p a/q a) ≤ kl t q := by
  have h (a) : t a * log (p a/q a) ≤ t a * log (t a/q a) + p a - t a := by
    rcases (pt a).eq_or_lt with z|z
    · simp [←z,pp a]
    have u := support a z
    have v := log_le_sub_one_of_pos (div_pos u z)
    rw [log_div u.ne' z.ne'] at v
    have w := mul_le_mul_of_nonneg_left v z.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ z.ne',mul_one] at w
    rw [log_div u.ne' (pq a).ne',log_div z.ne' (pq a).ne']
    linarith
  simpa [sum_sub_distrib,sum_add_distrib,ts,ps,kl] using sum_le_sum (s:=univ) (fun a _ => h a)

theorem column_order (x y : Fin n → Fin A) (hn : 0<n) (q : Fin A → ℝ) (qp : ∀ a,0<q a)
    (pick : ∀ i, hist x (x i)/q (x i) ≤ hist x (y i)/q (y i)) :
    kl (hist x) q ≤ kl (hist y) q := by
  have live (i) := div_pos ((hist_pos x hn (x i)).mpr ⟨i,rfl⟩) (qp (x i))
  have supp : ∀ a,0 < hist y a → 0 < hist x a := by
    intro a ha
    obtain ⟨i,rfl⟩ := (hist_pos y hn a).mp ha
    exact (div_pos_iff_of_pos_right (qp _)).mp ((live i).trans_le (pick i))
  refine le_trans ?_ (gibbs (hist_nonneg x) (hist_nonneg y) qp
    (hist_total x hn) (hist_total y hn) supp)
  let f (a) := log (hist x a/q a)
  change ∑ a,hist x a * f a ≤ ∑ a,hist y a * f a
  rw [hist_sum,hist_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => log_le_log (live i) (pick i))
    (by positivity)

theorem hist_profile (I : Input) (s : Fin I.n → ℕ) (j : Fin I.L) (hs : legal I s) :
    profile I s j = hist (observed I s j hs) := by
  funext a
  have eq (i) : (I.strings i)[s i+j.val]? = some (observed I s j hs i) :=
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (hs i))
  simp [profile,hist,eq]

theorem col_pos (I : Input) (s : Fin I.n → ℕ) (hs : legal I s) (j : Fin I.L) :
    0 ≤ colKL I s j := by
  rw [colKL,hist_profile I s j hs]
  let q (a) := (I.q a:ℝ)
  have qp : ∀ a, 0 < q a := fun a => by unfold q; exact_mod_cast I.qpos a
  have qs : ∑ a,q a=1 := by unfold q; exact_mod_cast I.qsum
  have e := gibbs (fun a => (qp a).le) (hist_nonneg (observed I s j hs)) qp qs
    (hist_total _ I.positiveRows) (fun a _ => qp a)
  simpa [div_self (qp _).ne'] using e

theorem column_ratio (I : Input) (s : Fin I.n → ℕ) (hs : legal I s)
    (u : Fin I.L → Fin I.n → ℕ) (hu : ∀ j, legal I (u j))
    (pick : ∀ j i, let f := fun a => profile I s j a / (I.q a:ℝ);
                    f (observed I s j hs i) ≤ f (observed I (u j) j (hu j) i)) :
    ∃ j, 1/(I.L:ℝ)*information I s ≤ information I (u j) := by
  have hl := I.positiveWidth
  have : Nonempty (Fin I.L) := ⟨⟨0,hl⟩⟩
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (colKL I s) univ_nonempty
  have eq : colKL I s j ≤ colKL I (u j) j := by
    rw [colKL,colKL,hist_profile I s j hs,hist_profile I (u j) j (hu j)]
    apply column_order _ _ I.positiveRows _ (fun a => by exact_mod_cast I.qpos a)
    intro i
    simpa only [hist_profile I s j hs] using pick j i
  have upper := eq.trans (single_le_sum (f:=colKL I (u j))
    (fun l _ => col_pos I _ (hu j) l) (mem_univ j))
  have bnd := sum_le_sum (s:=univ) (fun l h => (hj l h).trans upper)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bnd
  refine ⟨j,?_⟩
  change 1/(I.L:ℝ)*((∑ l,colKL I s l)/(I.L*log 2)) ≤
    (∑ l,colKL I (u j) l)/(I.L*log 2)
  rw [←mul_div_assoc,one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact bnd
end WindowEntropy
