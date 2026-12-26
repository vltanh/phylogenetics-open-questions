import ClockMixture.Algebra

namespace ClockMixture

lemma moment_pos (s : Shape) {p : Edges} (hp : Positive p) (S : Finset (Fin 6)) :
    0 < moment s p S := by
  rcases hp with ⟨hpend,hl,hl',hc,hc',hr,hr'⟩
  have hprod : 0<∏ i ∈ S, p.pendant i := by
    apply Finset.prod_pos
    intro i hi
    exact (hpend i).1
  exact mul_pos (mul_pos (mul_pos hprod (pow_pos hl _)) (pow_pos hc _)) (pow_pos hr _)

/-- Disjoint even subsets on opposite sides of the middle edge have disjoint parity paths. -/
theorem four_factor (s : Shape) (p : Edges) (i j : Fin 3) :
    four s p i j=leftVec s p i*rightVec s p j := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [four,leftVec,rightVec,leftPair,rightPair,moment,parity,
      leftCut,rightCut,middleCut,Finset.prod_insert,Finset.prod_singleton] <;> ring

lemma dataM_factor (w : ℝ) (s t : Shape) (p q : Edges) :
    dataM w s t p q=outerMix w (leftVec s p) (leftVec t q) (rightVec s p) (rightVec t q) := by
  funext i j
  simp only [dataM,outerMix,four_factor]

lemma left_clock (s : Shape) (p : Edges) (hc : Clock s p) : UVec (leftVec s p) := by
  simpa [UVec,leftVec,leftPair,pair] using hc 0 1 2 (by decide) (by decide)

lemma right_clock (s : Shape) (p : Edges) (hc : Clock s p) : UVec (rightVec s p) := by
  simpa [UVec,rightVec,rightPair,pair] using
    ultra_reverse (hc 3 4 5 (by decide) (by decide))

/-- Four path-product identities, one for each possible change of the rooted triple. -/
theorem crossed_quartets (p : Edges) :
    pair crossed0 p 0 1*pair crossed0 p 2 5 = cross crossed0 p*pair crossed0 p 1 2 ∧
    pair crossed1 p 0 2*pair crossed1 p 1 5 = cross crossed1 p*pair crossed1 p 1 2 ∧
    pair crossed0 p 3 5*pair crossed0 p 0 4 = cross crossed0 p*pair crossed0 p 3 4 ∧
    pair crossed1 p 4 5*pair crossed1 p 0 3 = cross crossed1 p*pair crossed1 p 3 4 := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [pair,cross,crossed0,crossed1,moment,parity,leftCut,rightCut,middleCut,
      Finset.prod_insert,Finset.prod_singleton] <;> ring


lemma crossed0_left {p : Edges} (hp : Positive p) (hc : Clock crossed0 p)
    (h : Peak0 (leftVec crossed0 p)) : cross crossed0 p=leftVec crossed0 p 0 := by
  rcases h with ⟨he,ht⟩
  change pair crossed0 p 0 2=pair crossed0 p 1 2 at he
  change pair crossed0 p 1 2 < pair crossed0 p 0 1 at ht
  have hu := hc 0 2 5 (by decide) (by decide)
  rw [he] at hu
  exact wrong_quartet (moment_pos crossed0 hp _) (moment_pos crossed0 hp _) ht hu
    (crossed_quartets p).1

lemma crossed1_left {p : Edges} (hp : Positive p) (hc : Clock crossed1 p)
    (h : Peak1 (leftVec crossed1 p)) : cross crossed1 p=leftVec crossed1 p 1 := by
  rcases h with ⟨he,ht⟩
  change pair crossed1 p 0 1=pair crossed1 p 1 2 at he
  change pair crossed1 p 1 2 < pair crossed1 p 0 2 at ht
  have hu := hc 0 1 5 (by decide) (by decide)
  rw [he] at hu
  exact wrong_quartet (moment_pos crossed1 hp _) (moment_pos crossed1 hp _) ht hu
    (crossed_quartets p).2.1

lemma crossed0_right {p : Edges} (hp : Positive p) (hc : Clock crossed0 p)
    (h : Peak1 (rightVec crossed0 p)) : cross crossed0 p=rightVec crossed0 p 1 := by
  rcases h with ⟨he,ht⟩
  change pair crossed0 p 4 5=pair crossed0 p 3 4 at he
  change pair crossed0 p 3 4 < pair crossed0 p 3 5 at ht
  have hu := ultra_reverse (hc 0 4 5 (by decide) (by decide))
  rw [he] at hu
  exact wrong_quartet (moment_pos crossed0 hp _) (moment_pos crossed0 hp _) ht hu
    (crossed_quartets p).2.2.1

lemma crossed1_right {p : Edges} (hp : Positive p) (hc : Clock crossed1 p)
    (h : Peak0 (rightVec crossed1 p)) : cross crossed1 p=rightVec crossed1 p 0 := by
  rcases h with ⟨he,ht⟩
  change pair crossed1 p 3 5=pair crossed1 p 3 4 at he
  change pair crossed1 p 3 4 < pair crossed1 p 4 5 at ht
  have hu := ultra_reverse (hc 0 3 5 (by decide) (by decide))
  rw [he] at hu
  exact wrong_quartet (moment_pos crossed1 hp _) (moment_pos crossed1 hp _) ht hu
    (crossed_quartets p).2.2.2

/-- No positive two-class clock CFN mixture on the crossed pair passes the certificate. -/
theorem crossed_certificate_impossible {w : ℝ} {p q : Edges}
    (hw : 0 < w) (hw' : w < 1) (hp : Positive p) (hq : Positive q)
    (hcp : Clock crossed0 p) (hcq : Clock crossed1 q) :
    ¬Certificate (dataL w crossed0 crossed1 p q) (dataR w crossed0 crossed1 p q)
      (dataM w crossed0 crossed1 p q) (dataZ w crossed0 crossed1 p q) := by
  intro hh
  rcases hh with ⟨hL0,hL1,hR0,hR1,hs,hzL,hzR⟩
  rw [dataM_factor] at hs
  rcases matching_of_score hw hw'
      (left_clock _ _ hcp) (left_clock _ _ hcq)
      (right_clock _ _ hcp) (right_clock _ _ hcq) hL0 hL1 hR0 hR1 hs with
    ⟨hxp,hyp,hup,hvp⟩ | ⟨hxp,hyp,hup,hvp⟩
  · have hpx := crossed0_left hp hcp hxp
    have hqy := crossed1_left hq hcq hyp
    have hlarge := mix_strict hw hw' hxp.2 hyp.2
    change mix w (cross crossed0 p) (cross crossed1 q) <
      mix w (leftVec crossed0 p 2) (leftVec crossed1 q 2) at hzL
    rw [hpx,hqy] at hzL
    exact (not_lt_of_gt hlarge) hzL
  · have hpx := crossed0_right hp hcp hup
    have hqy := crossed1_right hq hcq hvp
    have hlarge := mix_strict hw hw' hup.2 hvp.2
    change mix w (cross crossed0 p) (cross crossed1 q) <
      mix w (rightVec crossed0 p 2) (rightVec crossed1 q 2) at hzR
    rw [hpx,hqy] at hzR
    exact (not_lt_of_gt hlarge) hzR

end ClockMixture
