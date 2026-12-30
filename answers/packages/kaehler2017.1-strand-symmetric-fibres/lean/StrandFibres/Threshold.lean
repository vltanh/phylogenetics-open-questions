module

public import StrandFibres.Views
public import StrandFibres.FourState

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

/-- `lem:collision` Asymmetry of a positive DNA vector is equivalent to simple complement ratios. -/
theorem dna_simple (p : DNA → ℝ) (hp : ∀ i, 0 < p i) :
    CompositionallyAsymmetric p ↔ Simple complement p := by
  rw [← not_iff_not,← collision_iff_not_asymmetric p hp]
  constructor
  · intro h hs
    obtain ⟨σ,_,_,ha,i,hi⟩ := collision_involution p h
    exact hi (hs _ _ (by simpa only [mul_comm] using ha i))
  · intro h
    unfold Simple at h
    push Not at h
    obtain ⟨i,j,he,hne⟩ := h
    have ht (x y : DNA) (hxy : p x * p x = p y * p y) : p x = p y := by
      have hm : (p x + p y) * (p x - p y) = 0 := by linear_combination hxy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (add_pos (hp x) (hp y)).ne')
    unfold Collision
    fin_cases i <;> fin_cases j <;>
      norm_num [complement,Equiv.swap_apply_def] at he hne <;>
      first
      | exact Or.inl (ht 0 3 (by linear_combination he))
      | exact Or.inl (ht 0 3 (by linear_combination -he))
      | exact Or.inr (Or.inl (ht 1 2 (by linear_combination he)))
      | exact Or.inr (Or.inl (ht 1 2 (by linear_combination -he)))
      | exact Or.inr (Or.inr (Or.inl (by linear_combination he)))
      | exact Or.inr (Or.inr (Or.inl (by linear_combination -he)))
      | exact Or.inr (Or.inr (Or.inr (by linear_combination he)))
      | exact Or.inr (Or.inr (Or.inr (by linear_combination -he)))

/-- `thm:criterion` The DNA root criterion is necessary and sufficient for identifiability in the interior. -/
theorem interior_criterion (M : Model DNA) (hM : Interior complement M) :
    (∀ N, Interior complement N → observation M = observation N → Relabelled M N) ↔
      CompositionallyAsymmetric M.root := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨σ,m,_,hm,good,_,ne,_⟩ := exceptional_family M hM
      ((collision_iff_not_asymmetric _ hM.1.1).mpr hn)
    obtain ⟨t,ht,_⟩ := small_parameter_exists m 1 hm.1 zero_lt_one
    obtain ⟨hN,he⟩ := good t ht
    obtain ⟨ρ,hp,hA,hB⟩ := h _ hN (funext (fun j => funext (he j))).symm
    apply ne t ht
    refine ⟨ρ.symm,fun i => ?_,fun i j => ?_,fun i j => ?_⟩
    · simpa using (hp (ρ.symm i)).symm
    · simpa using (hA (ρ.symm i) j).symm
    · simpa using (hB (ρ.symm i) j).symm
  · intro hs N hN he
    obtain ⟨hp,ha,hb,sa,sb,_,ib⟩ := hM
    obtain ⟨hq,hd,hf,sd,sf,id',_⟩ := hN
    obtain ⟨ρ,hρ,h₁,h₂⟩ := identify_pair complement M.root N.root M.left M.right N.left N.right
      hq.1 ((dna_simple M.root hp.1).mp hs) ha.2 ⟨hb.2,ib,fun i j => (hb.1 i j).le⟩
      ⟨hd.2,id',fun i j => (hd.1 i j).le⟩ hf.2 sa sb sd sf he
    exact ⟨ρ,fun i => (hρ i).1,h₁,h₂⟩

end StrandFibres
