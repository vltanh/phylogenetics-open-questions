module
public import ParsimonyTies.Bayes
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

theorem priority_min (C : Finset (Graph n)) (ne : C.Nonempty)
    (rank : Graph n → ℕ) (inj : Set.InjOn rank (↑C : Set (Graph n))) (x : DataSet n r k) :
    ∃ T ∈ C, priorityChoice C rank x T ∧ ∀ U ∈ C, U ≠ T →
      indexOf rank (C.sup rank+1) T x < indexOf rank (C.sup rank+1) U x := by
  obtain ⟨V,hv,lo⟩ := exists_min_image C (fun U => score U x) ne
  let S := C.filter fun U => score U x = score V x
  obtain ⟨T,ht,bestRank⟩ := exists_min_image S rank ⟨V,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨mem,eq⟩ := mem_filter.mp ht
  have mins : minimumScore C x T := ⟨mem,fun U hu => eq.le.trans (lo U hu)⟩
  have tie (U) (u : minimumScore C x U) : rank T ≤ rank U :=
    bestRank U (mem_filter.mpr ⟨u.1,le_antisymm (u.2 _ hv) (lo U u.1)⟩)
  refine ⟨T,mem,⟨mins,tie⟩,?_⟩
  intro U hu diff
  unfold indexOf
  rcases (mins.2 U hu).eq_or_lt with e|lt
  · rw [e]
    exact Nat.add_lt_add_left (lt_of_le_of_ne
      (tie U ⟨hu,fun i hi => e.symm.le.trans (mins.2 i hi)⟩)
      (fun h => diff (inj hu mem h.symm))) _
  have k := Nat.mul_le_mul_left (C.sup rank+1) (show score T x + 1 ≤ score U x from lt)
  rw [Nat.mul_add,Nat.mul_one] at k
  have := le_sup (f := rank) mem
  omega

theorem priority_unique (hr : 2 ≤ r) (C : Finset (Graph n)) (rank : Graph n → ℕ)
    (hRank : Set.InjOn rank (↑C : Set (Graph n))) (D F : Rule n r k)
    (hD : stochastic C D) (hChoice : ∀ x T, D x T = 1 ↔ priorityChoice C rank x T)
    (hF : stochastic C F)
    (dom : ∀ T ∈ C, ∀ q, legal r T q → correct D T q ≤ correct F T q) : F = D := by
  obtain ⟨q,hq,hu,half,sep⟩ := choose_prior n k hr
  let L := C.sup rank + 1
  have pos : 0 < L := Nat.succ_pos _
  refine unique_Bayes hD (fun T => q^rank T) (fun _ _ => by positivity)
    (fun _ _ => q^L) ?_ ?_ hF dom
  · intro T _ e _
    have rp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have le : q^L ≤ q := (pow_le_pow_of_le_one hq.le hu.le (show 1 ≤ L from pos)).trans_eq (pow_one q)
    refine ⟨by positivity, le.trans_lt ((lt_div_iff₀ rp).mpr ?_)⟩
    linarith
  intro x
  obtain ⟨T,mem,d,least⟩ := priority_min C (hD.live x) rank hRank x
  exact ⟨T,mem,(hChoice _ _).mpr d,fun U hu' ne =>
    posterior_order hr q hq hu half sep L pos rank T U x (least U hu' ne)⟩

theorem priority_admissible {n r k : ℕ} (_hn : 3 ≤ n) (hr : 2 ≤ r) (_hk : 1 ≤ k)
    (C : Finset (Graph n)) (_hC : representsTrees C) (rank : Graph n → ℕ)
    (hRank : Set.InjOn rank (↑C : Set (Graph n))) (D : Rule n r k)
    (hD : stochastic C D) (hChoice : ∀ x T, D x T = 1 ↔ priorityChoice C rank x T) :
    admissible C D := by
  intro F hF dom
  rw [priority_unique hr C rank hRank D F hD hChoice hF dom]
  exact fun _ _ _ _ => rfl

end ParsimonyTies
