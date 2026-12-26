module
public import DriftDistance.Defs
public noncomputable section
namespace DriftDistance
open scoped BigOperators Classical

theorem quadratic_identity (T t xy xz yz : ℝ) (ht : 0<t) (hT : t<T) :
    scoreC T t xy xz yz=(xy+xz+yz)/(2*(2*T-t/2))+
        (T-t)/(t*(2*T-t/2))*yz := by
  unfold scoreC
  have v : 2*T-t/2≠0 := by linarith
  have w : -t + T*4 ≠ 0 := by linarith
  field_simp [ht.ne',v,w]; ring_nf
  linear_combination -4 * yz * mul_inv_cancel₀ w

theorem closest_pair (T t a b S : ℝ) (ht : 0<t) (hT : t<T) :
    S/(2*(2*T-t/2))+(T-t)/(t*(2*T-t/2))*a≤
      S/(2*(2*T-t/2))+(T-t)/(t*(2*T-t/2))*b ↔ a≤b := by
  have v : 0<(T-t)/(t*(2*T-t/2)) := div_pos (sub_pos.mpr hT) (mul_pos ht (by linarith))
  simp [mul_le_mul_iff_right₀ v]

theorem exact_factor {X : Type*} (p : X → ℝ) (S : X → X → ℝ) (v : Obs X)
    (hp : ∀ x,0<p x) (i : I) :
    exact p S v i=p v.x*p v.y*p v.z*pairScore p S (v.left i) (v.right i) := by
  fin_cases i <;> simp [exact,pairScore,Obs.out,Obs.left,Obs.right]
  all_goals field_simp [fun x => (hp x).ne']

theorem independent_loci {X : Type*} {m : ℕ} (p : Fin m → X → ℝ) (S : Fin m → X → X → ℝ)
    (v : Fin m → Obs X) (hp : ∀ j x,0<p j x) (i : I) :
    (∏ j,exact (p j) (S j) (v j) i)=
      (∏ j,p j (v j).x*p j (v j).y*p j (v j).z)*
      (∏ j,pairScore (p j) (S j) ((v j).left i) ((v j).right i)) := by
  simp_rw [exact_factor _ _ _ (hp _) i,Finset.prod_mul_distrib]

theorem offdiag_range {X : Type*} [DecidableEq X] (K : X → X → ℝ) (hk : ∀ i j,0≤K i j)
    (x y : X) (ne : x≠y) : 1<dist K x y ∧ dist K x y≤2 := by
  unfold dist; rw [ite_eq_right ne]
  have h := hk x y
  constructor
  · have := inv_pos.mpr (show 0<1+K x y by linarith); linarith
  · have hi : (1+K x y)⁻¹≤1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
    linarith

theorem metric_properties {X : Type*} [DecidableEq X] (K : X → X → ℝ) (hk : ∀ i j,0≤K i j)
    (symm : ∀ i j,K i j=K j i) : proper (dist K) ∧ ∀ x y z,dist K x z≤dist K x y+dist K y z := by
  constructor
  · refine ⟨fun x => by simp [dist], fun x y ne => by linarith [(offdiag_range K hk x y ne).1],?_⟩
    intro x y; by_cases e : x=y
    · subst y; rfl
    · simp [dist,e,Ne.symm e,symm x y]
  · intro x y z
    by_cases xy : x=y
    · subst y; simp [dist]
    by_cases yz : y=z
    · subst z; simp [dist]
    obtain ⟨l,_⟩ := offdiag_range K hk x y xy
    obtain ⟨r,_⟩ := offdiag_range K hk y z yz
    by_cases xz : x=z
    · subst z; rw [show dist K x x = 0 by simp [dist]]; linarith
    · linarith [(offdiag_range K hk x z xz).2]

theorem distinct_winners {X : Type*} [DecidableEq X] (p : X → ℝ) (S : X → X → ℝ)
    (hp : ∀ x,0<p x) (hS : ∀ i j,0≤S i j) (v : Obs X)
    (xy : v.x≠v.y) (xz : v.x≠v.z) (yz : v.y≠v.z) :
    distanceWinners (dist (pairScore p S)) v=likelihoodWinners p S v := by
  have ne (i : I) : v.left i≠v.right i := by
    fin_cases i <;> simp [Obs.left,Obs.right,xy,xz,yz]
  have pos (i : I) : 0<1+pairScore p S (v.left i) (v.right i) :=
    add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (hS _ _) (mul_pos (hp _) (hp _)).le)
  have common : 0<p v.x*p v.y*p v.z := mul_pos (mul_pos (hp _) (hp _)) (hp _)
  ext i
  simp only [distanceWinners,likelihoodWinners,Finset.mem_filter,Finset.mem_univ,true_and,
    dist,ite_eq_right (ne _),exact_factor p S v hp,add_le_add_iff_left,mul_le_mul_iff_right₀ common]
  constructor <;> intro h j
  · have := (inv_le_inv₀ (pos i) (pos j)).mp (h j)
    linarith
  · exact (inv_le_inv₀ (pos i) (pos j)).mpr (by linarith [h j])

theorem forced_pair {X : Type*} (d : X → X → ℝ) (hd : proper d) (x y : X) (ne : x≠y) :
    distanceWinners d ⟨x,y,y⟩={0} := by
  ext i; fin_cases i <;> simp [distanceWinners,Obs.left,Obs.right,Fin.forall_fin_succ,hd.1,
    (hd.2.1 x y ne).le,not_le.mpr (hd.2.1 x y ne)]

theorem all_equal {X : Type*} (p : X → ℝ) (S d : X → X → ℝ) (x : X) :
    distanceWinners d ⟨x,x,x⟩=Finset.univ ∧ likelihoodWinners p S ⟨x,x,x⟩=Finset.univ := by
  constructor <;> ext i <;> fin_cases i <;> simp [distanceWinners,likelihoodWinners,
    exact,Obs.out,Obs.left,Obs.right,Fin.forall_fin_succ]

theorem universal_metric_iff {X : Type*} [DecidableEq X] (p : X → ℝ) (S : X → X → ℝ)
    (hp : ∀ x,0<p x) (hS : ∀ i j,0≤S i j) (symm : ∀ i j,S i j=S j i) :
    (∃ d : X → X → ℝ,proper d ∧ (∀ x y z,d x z≤d x y+d y z) ∧
      ∀ v,distanceWinners d v⊆likelihoodWinners p S v) ↔
      ∀ x y,x≠y → (0:I)∈likelihoodWinners p S ⟨x,y,y⟩ := by
  constructor
  · rintro ⟨d,hd,_,wins⟩ x y ne
    apply wins ⟨x,y,y⟩
    rw [forced_pair d hd x y ne]; simp
  · intro repeats
    let K := pairScore p S
    have nn (x y : X) : 0≤K x y := div_nonneg (hS x y) (mul_pos (hp x) (hp y)).le
    have sy (x y : X) : K x y=K y x := by
      dsimp [K,pairScore]; rw [symm x y,mul_comm]
    have met := metric_properties K nn sy
    refine ⟨dist K,met.1,met.2,?_⟩
    intro v
    by_cases distinct : v.x≠v.y ∧ v.x≠v.z ∧ v.y≠v.z
    · exact (distinct_winners p S hp hS v distinct.1 distinct.2.1 distinct.2.2).subset
    have a (x y : X) (hne : x≠y) : p y * S x y ≤ p x * S y y := by
      have u := (Finset.mem_filter.mp (repeats x y hne)).2 1
      simpa [exact,Obs.out,Obs.left,Obs.right] using u
    have z (x : X) (y : X) (hne : x≠y) : 0 < dist K x y := met.1.2.1 x y hne
    obtain ⟨x,y,t⟩ := v
    change ¬(x≠y ∧ x≠t ∧ y≠t) at distinct
    by_cases e : y=t
    · subst t
      by_cases h : x=y
      · subst x
        rw [(all_equal p S (dist K) y).2]
        exact Finset.subset_univ _
      rw [forced_pair _ met.1 x y h]
      exact Finset.singleton_subset_iff.mpr (repeats x y h)
    by_cases h : x=y
    · subst y
      have m : distanceWinners (dist K) ⟨x,x,t⟩ = {2} := by
        ext i; fin_cases i <;> simp [distanceWinners,Obs.left,Obs.right,Fin.forall_fin_succ,
          met.1.1,(z x t e).le,not_le.mpr (z x t e)]
      rw [m,Finset.singleton_subset_iff]
      have u := a t x (Ne.symm e)
      rw [symm t x] at u
      simp [likelihoodWinners,exact,Obs.out,Obs.left,Obs.right,Fin.forall_fin_succ,u]
    have g : x=t := by by_contra neq;exact distinct ⟨h,neq,e⟩
    subst t
    have m : distanceWinners (dist K) ⟨x,y,x⟩ = {1} := by
      ext i; fin_cases i <;> simp [distanceWinners,Obs.left,Obs.right,Fin.forall_fin_succ,
        met.1.1,(z x y h).le,not_le.mpr (z x y h),(z y x e).le,not_le.mpr (z y x e)]
    rw [m,Finset.singleton_subset_iff]
    have u := a y x e
    simp [likelihoodWinners,exact,Obs.out,Obs.left,Obs.right,Fin.forall_fin_succ,symm x y,u]
end DriftDistance
