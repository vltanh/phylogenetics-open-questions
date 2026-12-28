module

public import BoundaryTrees.Connectors

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {f A B L R Z : Spectrum} {s j k t : Character}

lemma starMatch.min_bound (a : starMatch f A B L R Z) (b : Base f A B)
    (sum : j+k+t = 0) : f j = f t * f k ∨ f k = f t * f j := by
  have p := a.pairs b
  have v := a.2.2.2 j k t sum
  have w := a.2.2.2 k j t (by rw [add_comm k j]; exact sum)
  have r : f j * f k * leftPair f A B t * rightPair f A B t =
      f t * threePort f A B j k t * threePort f A B k j t := by
    rw [v,w,← p.lr,← p.lr,← p.lr,← p.lz,← p.rz]
    ring
  have m : A t * B t * ((f j - f t * f k) * (f k - f t * f j)) = 0 := by
    simp only [leftPair,rightPair,threePort] at r
    linear_combination r
  simpa only [mul_eq_zero,sub_eq_zero] using
    (mul_eq_zero.mp m).resolve_left (mul_pos (b.posA t) (b.posB t)).ne'

lemma starMatch.cross (a : starMatch f A B L R Z) (b : Base f A B)
    (sum : s + j + k = 0) (one : f s = 1) (eq : f j = f k) (lt : f j < 1) :
    A j * B k = A k * B j := by
  have p := a.pairs b
  have w := a.2.2.2 j k s (by rw [add_comm _ s,← add_assoc];exact sum)
  have u := (p.at_one one).2.2
  have v : L j * R k * Z s = L k * R k * Z s := by
    rw [← w,p.lr,u,threePort,eq];ring
  exact (p.ratio b eq lt).mp (mul_right_cancel₀ (p.right.2 k).ne'
    (mul_right_cancel₀ (p.tip.2 s).ne' v))

lemma starMatch.criterion (a : starMatch f A B L R Z) (b : Base f A B) :
    localCriterion f A B := by
  by_cases all : f = identity
  · exact .inl all
  have lt : ∃ t, f t < 1 := by
    by_contra! le
    exact all (funext fun t => le_antisymm (b.bound t) (le t))
  obtain ⟨v,hv⟩ := lt
  obtain ⟨t,_,small⟩ := exists_min_image univ f univ_nonempty
  have low : f t < 1 := lt_of_le_of_lt (small v (mem_univ _)) hv
  have tn : t ≠ 0 := by rintro rfl; exact low.ne b.ref.1
  obtain ⟨j,k,jn,kn,tj,tk,jk⟩ := nz_chars t tn
  have eq {x y} (e : f x = f t * f y) : f y = 1 ∧ f t = f x := by
    have h : 1 ≤ f y := (mul_le_mul_iff_right₀ (b.ref.2 t)).mp (by
      rw [mul_one,← e];exact small x (mem_univ _))
    have d := le_antisymm (b.bound _) h
    exact ⟨d,by rw [e,d,mul_one]⟩
  right
  rcases a.min_bound b (sum_chars j k t jn kn tn jk tj.symm tk.symm) with r|r
  · obtain ⟨o,e⟩ := eq r
    exact ⟨k,t,j,kn,tn,jn,tk.symm,jk.symm,tj,o,e,low,
      a.cross b (sum_chars k t j kn tn jn tk.symm jk.symm tj) o e low⟩
  obtain ⟨o,e⟩ := eq r
  exact ⟨j,t,k,jn,tn,kn,tj.symm,jk,tk,o,e,low,
    a.cross b (sum_chars j t k jn tn kn tj.symm jk tk) o e low⟩

end
end BoundaryTrees
