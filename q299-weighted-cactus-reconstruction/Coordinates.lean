module
public import Circumference

@[expose] public section
namespace WeightedSunlet

/-- Coordinates lie in [0,C). The two arcs between them have lengths |x-y|
and C-|x-y|. The source paths include the two external pendant segments. -/
def arc (C x y : ℝ) := min |x-y| (C-|x-y|)
def low (C x y p q : ℝ) := p+q+arc C x y
def high (C x y p q : ℝ) := p+q+max |x-y| (C-|x-y|)

theorem sum_row (C x y p q : ℝ) :
    low C x y p q + high C x y p q = 2*(p+q)+C := by
  unfold low high arc; have := min_add_max |x-y| (C-|x-y|); linarith

theorem difference_row (C x y p q : ℝ) :
    high C x y p q - low C x y p q = delta C |x-y| := by
  unfold high low arc delta
  by_cases small : |x-y|≤C-|x-y|
  · rw [min_eq_left small,max_eq_right small,abs_of_nonneg (by linarith : 0≤C-2*|x-y|)];ring
  · rw [min_eq_right (by linarith),max_eq_left (by linarith),abs_of_nonpos (by linarith : C-2*|x-y|≤0)];ring

theorem read_arc (C x y p q : ℝ) :
    (C-(high C x y p q-low C x y p q))/2 = arc C x y := by
  have s := sum_row C x y p q;unfold low at s ⊢;linarith

theorem read_pendant (C u v w s t z : ℝ)
    (uv : s=2*(u+v)+C) (uw : t=2*(u+w)+C) (vw : z=2*(v+w)+C) :
    (s+t-z-C)/4=u := by linarith

theorem read_external_arm (C u v sum : ℝ) (h : sum=2*(u+v)+C) :
    (sum-C)/2-v=u := by linarith

theorem at_zero (C x : ℝ) (x0 : 0≤x) : arc C 0 x = min x (C-x) := by
  simp [arc,abs_of_nonneg x0]

theorem zero_ambiguity {C x y : ℝ} (xp : 0≤x) (yp : 0≤y)
    (eq : arc C 0 x = arc C 0 y) : x=y ∨ x+y=C := by
  rw [at_zero _ _ xp,at_zero _ _ yp] at eq
  simp only [min_def] at eq; split_ifs at eq <;> first | left;linarith | right;linarith

theorem side_from_landmark {C a x y : ℝ} (apos : 0<a) (landmark : 2*a<C)
    (hx : 0≤x ∧ x<C) (hy : 0≤y ∧ y<C)
    (first : arc C 0 x = arc C 0 y) (second : arc C a x = arc C a y) : x=y := by
  rcases zero_ambiguity hx.1 hy.1 first with h|h
  · exact h
  · unfold arc at second
    rw [abs_eq_max_neg,abs_eq_max_neg] at second
    simp only [max_def,min_def] at second
    split_ifs at second <;> linarith [hx.1,hx.2,hy.1,hy.2]

/-- The full normalized coordinate/arm record is unique. The two input
realizations use four physical circle gaps (in possibly different orders)
and are oriented at the same reference and non-antipodal landmark. -/
theorem weighted_records {I : Type*} (obs : Fin 4 → Triple) {C K : ℝ}
    (one : FourRealization obs C) (two : FourRealization obs K) (p q u v : I → ℝ)
    (root mark : I) (x0 : p root=0) (y0 : q root=0)
    (points : ∀ i, 0≤p i ∧ p i<C) (others : ∀ i, 0≤q i ∧ q i<K)
    (positive : 0<p mark ∧ 0<q mark) (land : 2*p mark<C ∧ 2*q mark<K)
    (room : ∀ i : I, ∃ j k : I, i≠j ∧ i≠k ∧ j≠k)
    (lo : ∀ i j, i≠j → low C (p i) (p j) (u i) (u j) = low K (q i) (q j) (v i) (v j))
    (hi : ∀ i j, i≠j → high C (p i) (p j) (u i) (u j) = high K (q i) (q j) (v i) (v j)) :
    C=K ∧ p=q ∧ u=v := by
  have eqC := circumference_unique one two;subst K
  have metric (i j : I) : arc C (p i) (p j)=arc C (q i) (q j) := by
    by_cases eq : i=j
    · subst j;simp [arc]
    · rw [←read_arc C (p i) (p j) (u i) (u j),←read_arc C (q i) (q j) (v i) (v j),lo i j eq,hi i j eq]
  have pivot := metric root mark
  rw [x0,y0,at_zero _ _ (others mark).1,at_zero _ _ (points mark).1,
      min_eq_left (by linarith [land.1] : p mark≤C-p mark),
      min_eq_left (by linarith [land.2] : q mark≤C-q mark)] at pivot
  refine ⟨rfl,funext (fun i => ?_),funext (fun i => ?_)⟩
  · apply side_from_landmark positive.1 land.1 (points i) (others i)
    · simpa only [x0,y0] using metric root i
    · simpa only [←pivot] using metric mark i
  · have pair (a b : I) (ab : a≠b) : u a+u b=v a+v b := by
      have t := sum_row C (p a) (p b) (u a) (u b)
      have s := sum_row C (q a) (q b) (v a) (v b)
      rw [lo a b ab,hi a b ab] at t;linarith
    obtain ⟨j,k,ij,ik,jk⟩ := room i
    linarith [pair i j ij,pair i k ik,pair j k jk]

/-- An exact positive three-port ambiguity. The unordered pair of path
lengths is the same even when multiplicity is retained. -/
theorem three_port_ambiguity :
    ∃ (C K : ℝ) (p q u v : Fin 3 → ℝ), C≠K ∧
      (∀ i, 0<u i ∧ 0<v i ∧ 0≤p i ∧ p i<C ∧ 0≤q i ∧ q i<K) ∧
      Function.Injective p ∧ Function.Injective q ∧
      (∀ i j, i≠j → low C (p i) (p j) (u i) (u j) = low K (q i) (q j) (v i) (v j) ∧
                      high C (p i) (p j) (u i) (u j) = high K (q i) (q j) (v i) (v j)) := by
  refine ⟨9,5,![0,7/2,13/2],![0,7/2,9/2],fun _=>1,fun _=>2,by norm_num,?_,?_,?_,?_⟩
  · intro i;fin_cases i <;> norm_num
  · intro i j eq;fin_cases i <;> fin_cases j <;> norm_num at *
  · intro i j eq;fin_cases i <;> fin_cases j <;> norm_num at *
  · intro i j ne;fin_cases i <;> fin_cases j <;> norm_num [low,high,arc,min_def,max_def,abs_of_nonpos] at *

end WeightedSunlet
