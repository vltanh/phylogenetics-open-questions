module

public import IndexSpectra.Construct

@[expose] public section

namespace IndexSpectra
theorem build_correct (n k : Nat) (h : Admissible n k) : Fits (build n k) n k := by
  induction n using IndexSpectra.strong_induction_on generalizing k with
  | h n ih =>
    rcases h with ⟨rfl,rfl⟩|⟨hn,hw,hk,he⟩
    · rw [build, ite_eq_left (by decide)]
      exact ⟨rfl,rfl,rfl⟩
    by_cases hn2 : n = 2
    · have eq : k=0 := by omega
      subst n k
      rw [build, ite_eq_right (by decide), ite_eq_left rfl]
      simp [Fits, symmetry, rogers, leaves, ShapeEq]
    rw [build, ite_eq_right (by omega), ite_eq_right hn2]
    have large : 3≤n := by omega
    let m := n/2
    by_cases even : n%2=0
    · have en : n=2*m := by dsimp [m]; omega
      have hm : 2≤m := by omega
      have wm : weight n=weight m := by rw [en,weight_even]
      by_cases low : k+2≤m
      · have adm : Admissible m k := Or.inr ⟨by omega,by omega,low,by simpa [wm] using he⟩
        have r := double_fits (ih m (by omega) k adm)
        rw [ite_eq_left ⟨even,low⟩]
        rw [← en] at r
        exact r
      · have km : m-1≤k := by omega
        rw [ite_eq_right (fun h => low h.2), ite_eq_right (fun h => h.1 even)]
        by_cases four : n=4
        · have w : weight n=1 := by rw [four]; exact (weight_even 2).trans ((weight_even 1).trans weight_one)
          have eq : k=2 := by omega
          rw [four,eq]
          have h3 : Admissible 3 1 := by decide +kernel
          exact attach_fits (ih 3 (by omega) 1 h3) (by omega)
        have wlt := weight_lt (m-1) (by omega)
        have wp := weight_pos (m-1) (by omega)
        have prev : n-1=2*(m-1)+1 := by omega
        have wprev : weight (n-1)=weight (m-1)+1 := by rw [prev,weight_odd]
        have adm : Admissible (n-1) (k-1) :=
          Or.inr ⟨by omega,by omega,by omega,by intro _; omega⟩
        have r := attach_fits (ih (n-1) (by omega) (k-1) adm) (by omega)
        simpa only [show n-1+1=n by omega, show k-1+1=k by omega] using r
    · have en : n=2*m+1 := by dsimp [m]; omega
      rw [ite_eq_right (fun h => even h.1)]
      by_cases three : n = 3
      · have w : weight n = 2 := by rw [three]; exact (weight_odd 1).trans (congrArg (·+1) weight_one)
        have eq : k=1 := by omega
        rw [three, eq, ite_eq_right (by omega)]
        exact attach_fits (ih 2 (by omega) 0 (by decide +kernel)) (by omega)
      have hm : 2≤m := by omega
      have wm : weight n=weight m+1 := by rw [en,weight_odd]
      have wp := weight_pos m (by omega)
      have kp : 1≤k := by omega
      have prev : n-1=2*m := by omega
      have wprev : weight (n-1)=weight m := by rw [prev,weight_even]
      by_cases gap : k=2 ∧ weight (n-1)=1
      · have wz : weight m=1 := by omega
        have adm : Admissible m 0 := Or.inr ⟨hm,by omega,hm,by omega⟩
        have r0 := ih m (by omega) 0 adm
        have r1 := attach_fits r0 hm
        rw [ite_eq_left ⟨even,gap⟩]
        have r2 := join_fits r0 r1 (by omega : m≠m+1)
        simpa only [show m+(m+1)=n by omega, show 0+(0+1)+1=k by omega] using r2
      · rw [ite_eq_right (fun h => gap h.2)]
        have adm : Admissible (n-1) (k-1) :=
          Or.inr ⟨by omega,by omega,by omega,by intro ho; omega⟩
        have r := attach_fits (ih (n-1) (by omega) (k-1) adm) (by omega)
        simpa only [show n-1+1=n by omega, show k-1+1=k by omega] using r

theorem admissible_realized (n k : Nat) (h : Admissible n k) : Realizes n k :=
  ⟨build n k,build_correct n k h⟩

/-- Exact spectrum of Rogers' index. -/
theorem rogers_spectrum (n k : Nat) :
    (∃ t : Tree, leaves t=n ∧ rogers t=k) ↔ Admissible n k := by
  constructor
  · rintro ⟨t,rfl,rfl⟩
    exact rogers_admissible t
  · intro h
    obtain ⟨t,hn,hj,_⟩ := admissible_realized n k h
    exact ⟨t,hn,hj⟩

/-- Exact spectrum of the symmetry-nodes index. -/
theorem symmetry_spectrum (n k : Nat) :
    (∃ t : Tree, leaves t=n ∧ symmetry t=k) ↔ Admissible n k := by
  constructor
  · rintro ⟨t,rfl,rfl⟩
    exact symmetry_admissible t
  · intro h
    obtain ⟨t,hn,_,hs⟩ := admissible_realized n k h
    exact ⟨t,hn,hs⟩

/-- The two sets of attained values coincide at every leaf count. -/
theorem spectra_equal (n : Nat) : spectrum rogers n = spectrum symmetry n := by
  funext k
  exact propext ((rogers_spectrum n k).trans (symmetry_spectrum n k).symm)

/-- In particular, the numbers of distinct values are identical. -/
theorem spectrum_card_equal (n : Nat) : spectrumCount rogers n = spectrumCount symmetry n := by
  unfold spectrumCount
  apply congrArg List.length
  apply List.filter_congr
  intro k _
  have h := propext ((rogers_spectrum n k).trans (symmetry_spectrum n k).symm)
  exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p)) h

/-- Every integer-valued statistic between the two indices has the same spectrum. -/
theorem intermediate_spectrum (index : Tree → Nat)
    (lower : ∀ t, rogers t ≤ index t) (upper : ∀ t, index t ≤ symmetry t)
    (n k : Nat) :
    (∃ t : Tree, leaves t=n ∧ index t=k) ↔ Admissible n k := by
  constructor
  · rintro ⟨t,rfl,rfl⟩
    by_cases h : leaves t=1
    · have e := one_leaf h
      subst t
      have u := upper .leaf
      simp only [symmetry] at u
      exact Or.inl ⟨rfl,by omega⟩
    · have p := leaves_pos t
      have w := weight_rogers t
      have l := lower t
      have u := Nat.le_trans (upper t) (symmetry_upper t)
      refine Or.inr ⟨by omega,by omega,by omega,?_⟩
      intro one
      have nz : rogers t≠0 := by
        intro z
        have sz := zero_symmetry t z
        have hi := upper t
        omega
      have jo : rogers t=1 := by omega
      rw [one_weight_two t jo]
      decide
  · intro h
    obtain ⟨t,nt,jt,st⟩ := admissible_realized n k h
    have l := lower t
    have u := upper t
    exact ⟨t,nt,by omega⟩

end IndexSpectra
