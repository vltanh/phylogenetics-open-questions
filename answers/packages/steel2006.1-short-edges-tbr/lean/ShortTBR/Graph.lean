module
public import ShortTBR.Tail
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

def unionMass {n : ℕ} (w : Pattern n → ℝ) (g : Edges) (m : ℕ) : ℝ :=
  ∑ y : Fin m → Pattern n, if ∃ h, TBR n g h ∧
    (∑ i, score h (y i)) ≤ ∑ i, score g (y i) then ∏ i, w (y i) else 0

variable {n : ℕ} {g k : Edges} {c : Cut} {w : Pattern n → ℝ}

theorem supported (c : Cut) (f : ℝ → ℝ) (h : ∀ a b, f (change a b) = 0) :
    E (scores c) f = 0 := by
  simp only [E_scores,h,joint_const,zero_mul,add_zero]

theorem pointwise_of_representation (w : Pattern n → ℝ) (g k : Edges) (c : Cut)
    (h : Represents w g k c) (p : ∀ t, 0 < w t) (t : Pattern n) :
    |difference g k t| ≤ 1 := by
  by_contra! big
  let f : ℝ → ℝ := fun d => if 1 < |d| then 1 else 0
  have z := supported c f (fun a b => by
    rcases pointwise_change a b with x|x|x <;> norm_num [f,x])
  have nn : ∀ v ∈ (univ : Finset (Pattern n)), 0 ≤ w v*f (difference g k v) := by
    intro v _
    apply mul_nonneg (p v).le
    unfold f
    split <;> norm_num
  have l := single_le_sum nn (mem_univ t)
  rw [h f,z] at l
  simp [f,big] at l
  exact (not_lt.mpr l) (p t)

theorem tilt_product (h : Represents w g k c) (a : ℝ) (m : ℕ) :
    (∑ y : Fin m → Pattern n, ∏ i, w (y i)*tilt a (difference g k (y i))) =
      (E (scores c) (tilt a))^m := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (t : Pattern n) => w t*tilt a (difference g k t))]
  simp [h (tilt a)]

theorem union_bound (w : Pattern n → ℝ) (g : Edges) (u P b a : ℝ) (m : ℕ)
    (v : Neighborhood w g u P) (nn : ∀ t, 0 ≤ w t) (ha : a ≤ 0)
    (est : ∀ c, Cut.valid c u P → E (scores c) (tilt a) ≤ 1-b) :
    unionMass w g m ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*b) := by
  obtain ⟨H,card,cover,pr⟩ := v
  let X (y : Fin m → Pattern n) (k : Edges) :=
    ∏ i, w (y i)*tilt a (difference g k (y i))
  have xn (y k) : 0 ≤ X y k :=
    prod_nonneg fun _ _ => mul_nonneg (nn _) (Real.exp_pos _).le
  calc
    _ ≤ ∑ y : Fin m → Pattern n, ∑ k ∈ H, X y k := by
      refine sum_le_sum fun y _ => ?_
      split
      · rename_i h
        obtain ⟨h,t,le⟩ := h
        obtain ⟨k,hk,s⟩ := cover _ t
        apply le_trans _ (single_le_sum (f := X y) (fun i _ => xn _ i) hk)
        have d : (∑ i, difference g k (y i)) ≤ 0 := by
          simp_rw [s] at le
          simp only [difference,sum_sub_distrib,sub_nonpos]
          exact_mod_cast le
        unfold X
        rw [prod_mul_distrib]
        refine le_mul_of_one_le_right (prod_nonneg fun i _ => nn _) ?_
        unfold tilt
        rw [← Real.exp_sum,← mul_sum]
        exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos ha d)
      exact sum_nonneg fun _ _ => xn _ _
    _ ≤ ∑ _k ∈ H, Real.exp (-(m:ℝ)*b) := by
      rw [sum_comm]
      refine sum_le_sum fun k hk => ?_
      obtain ⟨c,s,r⟩ := pr k hk
      have p : 0 ≤ E (scores c) (tilt a) := by
        rw [← r]
        exact sum_nonneg fun _ _ => mul_nonneg (nn _) (Real.exp_pos _).le
      unfold X
      rw [tilt_product r,show -(m:ℝ)*b = (m:ℝ)*(-b) by ring,Real.exp_natCast_mul]
      exact pow_le_pow_left₀ p (by linarith [est c s,Real.add_one_le_exp (-b)]) m
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (Real.exp_pos _).le

theorem coverage {u P : ℝ} (v : Neighborhood w g u P) (h : Edges) (ht : TBR n g h) :
    ∃ c, Cut.valid c u P ∧ Represents w g h c := by
  obtain ⟨H,_,cov,pr⟩ := v
  obtain ⟨k,hk,s⟩ := cov _ ht
  obtain ⟨c,t,r⟩ := pr k hk
  refine ⟨c,t,fun f => ?_⟩
  simp only [difference,s]
  exact r f

theorem weighted_nonneg {P : ℝ} (p : P ≤ 1)
    {f : (ℕ × ℕ) → ℝ} (hf : ∀ e ∈ g, 0 ≤ f e ∧ f e ≤ P) (t : Pattern n) :
    0 ≤ weightedSiteMass f g t := by
  unfold weightedSiteMass
  refine sum_nonneg fun a _ => ?_
  split
  · apply mul_nonneg (by norm_num)
    refine prod_nonneg fun e he => ?_
    obtain ⟨l,b⟩ := hf e he
    split <;> linarith
  exact le_rfl

theorem equal_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (n : ℕ) (hn : 4 ≤ n)
    (g : Edges) (t : Pattern n) : 0 < siteMass p g t := by
  let a := t.image Fin.val
  have sub : a ⊆ vertices n := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by omega)
  have pat : tipPattern n a = t := by
    ext i
    simp [tipPattern,a,Fin.val_inj]
  unfold siteMass
  refine sum_pos' (fun _ _ => ?_) ⟨a,mem_powerset.mpr sub,?_⟩
  · have : 0 < 1-p := by linarith
    split <;> positivity
  have : 0 < 1-p := by linarith
  simp only [pat,↓reduceIte]
  positivity

theorem short_graph (w : Pattern n → ℝ) (g : Edges) (u P : ℝ) (m : ℕ)
    (hu : 0 < u) (scale : 96*P^2 ≤ u) (v : Neighborhood w g u P) (nn : ∀ t, 0 ≤ w t) :
    (∀ h, TBR n g h → u/2 ≤ ∑ t : Pattern n, w t*difference g h t) ∧
    unionMass w g m ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(u/8)) := by
  constructor
  · intro h ht
    obtain ⟨c,k,r⟩ := coverage v h ht
    simpa only [← r id,id] using (short_edges c u P hu scale k m).2.1
  apply union_bound _ _ _ _ _ (Real.log (2/3)) _ v nn (Real.log_neg (by norm_num) (by norm_num)).le
  intro c k
  have t := k.1.trans k.2.1
  have p : P ≤ 1/96 := by nlinarith
  have l := (total_parity hu (by linarith) k).1
  exact (rates hu p scale k).2.trans (by linarith)

theorem equal_graph (n m : ℕ) (hn : 4 ≤ n) (g : Edges) (p : ℝ) (hp : 0 < p)
    (hs : p ≤ 1/96) (v : Neighborhood (siteMass (n := n) p g) g p p) :
    (∀ h, TBR n g h → (∀ t : Pattern n, |difference g h t| ≤ 1) ∧ p/2 ≤ meanGap n p g h) ∧
    lossRisk n m p g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(p/8)) := by
  have pos := equal_pos hp (by linarith) n hn g
  obtain ⟨l,r⟩ := short_graph _ _ _ _ m hp (by nlinarith : 96*p^2 ≤ p) v fun t => (pos t).le
  refine ⟨fun h ht => ⟨?_,l h ht⟩,r⟩
  obtain ⟨c,_,rep⟩ := coverage v h ht
  exact pointwise_of_representation _ _ _ _ rep pos

theorem unequal_graph (n m : ℕ) (g : Edges) (f : (ℕ × ℕ) → ℝ)
    (u P : ℝ) (hu : 0 < u) (hp : u ≤ P) (scale : 96*P^2 ≤ u)
    (hr : ∀ e ∈ g, u ≤ f e ∧ f e ≤ P)
    (v : Neighborhood (weightedSiteMass (n := n) f g) g u P) :
    (∀ h, TBR n g h → u/2 ≤ weightedMeanGap n f g h) ∧
    weightedLossRisk n m f g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(u/8)) := by
  exact short_graph _ _ _ _ m hu scale v (weighted_nonneg (P := P) (by nlinarith)
    fun e he => ⟨hu.le.trans (hr e he).1,(hr e he).2⟩)

end ShortTBR
