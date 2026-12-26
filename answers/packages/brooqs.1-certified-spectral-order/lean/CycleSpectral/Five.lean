module

public import CycleSpectral.Angles
public import CycleSpectral.Basis
public import CycleSpectral.Rows

public import Brooqs.Arasti2026.Consistency.FiveCycle.Continuation

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

open Brooqs Phylogenetics

private lemma five_parent (p : Parameters 5) (j : ℕ) (r s : Fin 5) :
    parentMatrix p j r s =
      parentTerm p j r s 0 1 2 3 +
      (parentTerm p j r s 0 1 2 4 +
      (parentTerm p j r s 0 1 3 4 +
      (parentTerm p j r s 0 2 3 4 +
        parentTerm p j r s 1 2 3 4))) := by
  let U : Finset (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
    {(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,2,3,4),(1,2,3,4)}
  have hu : U = univ.filter (fun z => z.1 < z.2.1 ∧ z.2.1 < z.2.2.1 ∧ z.2.2.1 < z.2.2.2) := by
    ext z
    simp only [U,mem_filter,mem_insert,mem_singleton,mem_univ,true_and]
    revert z
    decide +kernel
  let f := fun z : Fin 5 × Fin 5 × Fin 5 × Fin 5 =>
    parentTerm p j r s z.1 z.2.1 z.2.2.1 z.2.2.2
  have hs : ∑ z ∈ U, f z = parentMatrix p j r s := by
    rw [hu]
    refine (sum_subset (filter_subset _ _) ?_).trans ?_
    · intro z _ hn
      simp only [mem_filter,mem_univ,true_and] at hn
      simp [f,parentTerm,hn]
    simp only [Fintype.sum_prod_type]
    rfl
  rw [← hs]
  simp [U, f]

set_option maxHeartbeats 2000000 in
theorem five_eq (p : Parameters 5) :
    populationF p = fiveF p.inheritance (p.survival 0) (p.survival 1) (p.survival 2) := by
  ext i j
  simp only [populationF,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,five_parent]
  fin_cases i <;> fin_cases j <;>
    simp +decide [parentTerm,samePair,Fin.prod_univ_succ,fiveF] <;> ring

private theorem five_of_convex (F : Matrix (Fin 5) (Fin 5) ℝ) (hs : F.IsSymm)
    (hρ : ∀ i, ∑ j, F i j = 4)
    (hz : (sortedEigenvalues (laplacian F)).getD 0 0 = 0 ∧
      0 < (sortedEigenvalues (laplacian F)).getD 1 0)
    (hc : SpectrallyConvex F) : ∃ (plane : TwoPlane F) (δ η : ℝ),
      0 < δ ∧ 0 < η ∧ Separated plane δ ∧ HasMargin (points plane) (Equiv.refl _) η := by
  obtain ⟨a,ha⟩ := Spectrum.exists_basis hs hz
  obtain ⟨⟨_,_,hg,hg',_⟩,h⟩ := hc
  let P := a.pair (F := F) (by decide) (fun x _ => lap_eq hρ x)
  have hpair : IsSpectralPair F P.u P.v := by
    refine ⟨hg,hg',?_,?_,P.ortho,?_,?_⟩
    · intro hu
      have he := P.unit_u
      simp [dot,hu] at he
    · intro hv
      have he := P.unit_v
      simp [dot,hv] at he
    · rw [← ha]; exact a.eig ⟨1,by decide⟩
    rw [← ha]; exact a.eig ⟨2,by decide⟩
  let w := fun i => |pentArea₁ P.u P.v i|
  have hw (i : Fin 5) : 0 < w i := by
    apply abs_pos.mpr
    rcases pentGood_iff.mp (h _ _ hpair) with hpos | hneg
    · exact (hpos i).1.ne'
    · exact (hneg i).1.ne
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image univ w univ_nonempty
  refine ⟨P,a.val 3 - a.val 2,w j,sub_pos.mpr (by rw [ha,ha];exact hg'),hw j,
    a.sep _ _, angular_iff.mpr ?_,?_⟩
  case refine_2 =>
    intro i
    have hi : rotateIndex i 1 = i+1 := by revert i; decide
    rw [hi]
    exact hj i (mem_univ _)
  obtain ⟨hn,hi,hsort⟩ := pentGood_spectral (Equiv.refl _) P.centered_u P.centered_v (h _ _ hpair)
  obtain ⟨τ,hτ⟩ := exists_perm_strictMono hi
  exact ⟨fun i => complexPoint_ne.mp (mk_ne_zero_iff.mpr (hn i)),τ, hsort _ hτ,hτ⟩

theorem five_margin (p : Parameters 5) (hp : Positive p) :
    ∃ (plane : TwoPlane (populationF p)) (δ η : ℝ),
      0 < δ ∧ 0 < η ∧ Separated plane δ ∧ HasMargin (points plane) (Equiv.refl _) η := by
  have he : FiveParams p.inheritance (p.survival 0) (p.survival 1) (p.survival 2) :=
    ⟨hp.1,hp.2.1,(hp.2.2 0).1,(hp.2.2 0).2,(hp.2.2 1).1,(hp.2.2 1).2,hp.2.2 2⟩
  apply five_of_convex _ (symmetric p)
  · intro i
    rw [constant_rows]
    norm_num [Nat.choose]
  · rw [five_eq]; exact fiveF_gap he
  rw [five_eq]; exact spectrallyConvex_fiveF he

theorem five_recovery (p : Parameters 5) (hp : Positive p) :
    Recovers (populationF p) (Equiv.refl _) := by
  obtain ⟨P,δ,_,hd,_,hs,hm⟩ := five_margin p hp
  exact ⟨P,δ,hd,hs,hm.1⟩

theorem reflected_five_recovery (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    Recovers (populationF (reflectedFive a b)) (Equiv.refl _) := by
  apply five_recovery
  refine ⟨by norm_num [reflectedFive],by norm_num [reflectedFive],?_⟩
  intro i
  simp only [reflectedFive]
  split_ifs <;> constructor <;> linarith

theorem binary_replay_population :
    Recovers (populationF binaryReplay) (Equiv.refl _) := by
  apply five_recovery
  refine ⟨by norm_num [binaryReplay],by norm_num [binaryReplay],?_⟩
  intro i
  simp only [binaryReplay]
  split_ifs <;> norm_num

end CycleSpectral
