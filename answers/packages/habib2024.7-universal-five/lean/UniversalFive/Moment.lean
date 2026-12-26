module
public import UniversalFive.Insertion
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n k : ℕ} {T S P : Profile n} {X : Finset (Fin n)}

theorem count_large (hk : 4 ≤ k) : 1 < unrootedCount k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [unrootedCount]
  | succ m hm ih =>
    rw [uc_step (by omega)]
    exact ih.trans_le (Nat.le_mul_of_pos_right _ (by omega))

theorem counts (ht : binary T) (h : 2 ≤ k) (_kn : k ≤ n) :
    (∑ P ∈ bag T ∅ univ, ((univ.powersetCard k).filter fun A =>
        trim P A = trim T A).card) * unrootedCount k =
      n.choose k * unrootedCount n := by
  let H := (univ : Finset (Fin n)).powersetCard k
  let G := bag T ∅ univ
  have eq (A : Finset (Fin n)) : (G.filter fun P => trim P A = trim T A) = bag T A univ := by
    ext P
    rw [mem_filter,in_bag,in_bag]
    constructor
    · rintro ⟨⟨R,t,_,rfl⟩,w⟩
      rw [trim_trim (subset_univ _)] at w
      exact ⟨R,t,w,rfl⟩
    rintro ⟨R,t,e,rfl⟩
    exact ⟨⟨R,t,by funext i j k l; simp [trim],rfl⟩,(trim_trim (subset_univ _) R).trans e⟩
  have size (A) (ha : A ∈ H) :
      (∑ P ∈ G, if trim P A = trim T A then 1 else 0 : ℕ) * unrootedCount k =
        unrootedCount n := by
    have z := (mem_powersetCard.mp ha).2
    have w := card_extension ht (subset_univ A) (show 2 ≤ A.card by omega)
    rw [z,card_univ,Fintype.card_fin] at w
    rw [← card_filter,eq]
    exact w
  simp only [card_filter]
  rw [sum_comm,sum_mul,sum_congr rfl size]
  simp [H]

/-- The host itself contributes every possible agreement. -/
theorem incidence {n k : ℕ} (hk : 4 ≤ k) (h : hasHost k n) :
    (unrootedCount n - 1 + n.choose k) * unrootedCount k ≤ n.choose k * unrootedCount n := by
  obtain ⟨kn,T,ht⟩ := h
  let H := (univ : Finset (Fin n)).powersetCard k
  let G := bag T ∅ univ
  let w (P : Profile n) := (H.filter fun A => trim P A = trim T A).card
  have ge (P) (hp : P ∈ G) : 1 ≤ w P := by
    obtain ⟨S,hs,_,rfl⟩ := in_bag.mp hp
    obtain ⟨f,hf⟩ := ht.2 S hs
    let A := univ.image f
    apply card_pos.mpr
    refine ⟨A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩⟩
    · simp [A,card_image_of_injective _ f.injective]
    rw [trim_trim (subset_univ _)]
    apply (trim_eq hs ht.1).mpr
    intro i j l m a b c d
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    obtain ⟨l,_,rfl⟩ := mem_image.mp c
    obtain ⟨m,_,rfl⟩ := mem_image.mp d
    exact (hf i j l m).mpr
  have self : trim T univ ∈ G := in_bag.mpr ⟨T,ht.1,rfl,rfl⟩
  have eq : w (trim T univ) = n.choose k := by
    unfold w
    have f : (H.filter fun A => trim (trim T univ) A = trim T A) = H :=
      filter_true_of_mem (fun A _ => trim_trim (subset_univ _) T)
    rw [f]
    simp [H]
  have mass : G.card = unrootedCount n := bag_total ht.1 (by omega)
  rw [← counts ht.1 (by omega : 2 ≤ k) kn]
  apply Nat.mul_le_mul_right
  change _ ≤ ∑ P ∈ G, w P
  rw [← sum_erase_add _ w self,eq,← mass,← card_erase_of_mem self]
  have bound : ∑ _P ∈ G.erase (trim T univ), 1 ≤
      ∑ P ∈ G.erase (trim T univ), w P := sum_le_sum fun P e => ge P (mem_erase.mp e).2
  simpa using Nat.add_le_add_right bound (n.choose k)

theorem counting_lower {n k : ℕ} (hk : 4 ≤ k) (h : hasHost k n) :
    unrootedCount k < Nat.choose n k := by
  have kn := h.1
  have big := count_large hk
  have more := count_large (hk.trans kn)
  have w := incidence hk h
  have u : unrootedCount k ≤ n.choose k := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < unrootedCount n)
    have le := Nat.choose_pos kn
    rw [mul_comm]
    exact le_trans (Nat.mul_le_mul_right _ (by omega : unrootedCount n ≤
      unrootedCount n - 1 + n.choose k)) w
  by_contra! bad
  have v := Nat.mul_lt_mul_of_pos_right (by omega : unrootedCount n <
      unrootedCount n - 1 + n.choose k) (by omega : 0 < unrootedCount k)
  exact (not_le.mpr v) (w.trans (by rw [mul_comm]; gcongr))

end UniversalFive
