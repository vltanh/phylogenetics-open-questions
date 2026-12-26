module
public import FixedTaxonLikelihood.PruningDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

lemma key_value {n r : ℕ} (s : Fin n → Fin r) (i : Fin n) :
    s (patternKey s i) = s i := by
  have h : (univ.filter fun j => s j = s i).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact (mem_filter.mp (min'_mem _ h)).2

lemma key_eq {n r : ℕ} (s : Fin n → Fin r) (i j : Fin n) :
    patternKey s i = patternKey s j ↔ s i = s j := by
  constructor
  · intro h
    exact (key_value s i).symm.trans ((congrArg s h).trans (key_value s j))
  · intro h
    unfold patternKey
    simp only [h]

/-- `lem:pack` The least representatives classify exactly the equality patterns. -/
theorem equality_key {n r : ℕ} (s t : Fin n → Fin r) :
    patternKey s = patternKey t ↔ ∀ i j, s i = s j ↔ t i = t j := by
  constructor
  · intro h i j
    rw [← key_eq, ← key_eq t, h]
  · intro h
    ext i
    unfold patternKey
    simp only [h]

def slot {n r : ℕ} (s : Fin n → Fin r) (a : Fin r) : Option (Fin n) :=
  if h : a ∈ univ.image s then
    some (patternKey s (mem_image.mp h).choose)
  else none

lemma slot_eq {n r : ℕ} (s : Fin n → Fin r) (a : Fin r) (i : Fin n) :
    slot s a = some (patternKey s i) ↔ a = s i := by
  by_cases h : a ∈ univ.image s
  · simp only [slot, dite_eq_left h, Option.some.injEq, key_eq, (mem_image.mp h).choose_spec.2]
  · simp only [slot, dite_eq_right h, reduceCtorEq]
    exact iff_of_false (fun h' => h') (fun he => h (mem_image.mpr ⟨i,mem_univ _,he.symm⟩))

lemma sum_slot {n r d : ℕ} (s : Fin n → Fin r) (v : Option (Fin n) → Poly d) :
    ∑ a, v (slot s a) = pooled r (patternKey s) v := by
  let A := univ.image (patternKey s)
  have hi : Set.InjOn s (↑A : Set (Fin n)) := by
    intro i hi j hj h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    exact (key_eq s x y).mpr (by simpa only [key_value] using h)
  have him : A.image s = univ.image s := by
    simp only [A, image_image, Function.comp_def, key_value]
  rw [← sum_add_sum_compl (A.image s)]
  unfold pooled
  dsimp only
  congr 1
  · rw [sum_image hi]
    refine sum_congr rfl fun i ih => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp ih
    rw [key_value s j, (slot_eq s _ j).mpr rfl]
  · calc
      _ = ∑ _a ∈ (A.image s)ᶜ, v none := by
        refine sum_congr rfl fun a ha => ?_
        have hn : a ∉ univ.image s := him ▸ mem_compl.mp ha
        simp [slot,hn]
      _ = _ := by simp [card_compl, card_image_iff.mpr hi, nsmul_eq_mul, A]

lemma pruning_packed {d n r : ℕ} (T : Plan d n) (s : Fin n → Fin r) (a : Fin r) :
    pruning s T a = packed r (patternKey s) T (slot s a) := by
  induction T generalizing a with
  | tip e i => simp [packed,pruning,channel,slot_eq]
  | fork T U ht hu => simp only [pruning,packed,ht,hu]
  | edge e T ht =>
    simp only [pruning,packed,channel,ht,add_mul,sum_add_distrib,← mul_sum,sum_slot]
    simp [ite_mul]

/-- `lem:pack` The grouped calculation agrees with full polynomial pruning. -/
theorem packed_site {d n r : ℕ} (T : Plan d n) (s : Fin n → Fin r) :
    site T s = packedSite r T (patternKey s) := by
  simp only [site,packedSite,pruning_packed,sum_slot]

/-- `lem:pack` Counts from each equality class may be pooled before exponentiation. -/
theorem packed_likelihood {d n r m : ℕ} (T : Plan d n) (data : Fin m → Fin n → Fin r)
    (c : Counts m) (x : Parameters d) :
    likelihood (fun i => site T (data i)) c x =
      ∏ k ∈ univ.image (fun i => patternKey (data i)),
        eval₂ (algebraMap ℚ ℝ) x (packedSite r T k) ^ tally data c k := by
  let key := fun i => patternKey (data i)
  unfold likelihood
  rw [← prod_fiberwise_of_maps_to (g := key) (t := univ.image key)
    (fun i hi => mem_image_of_mem key hi)]
  refine prod_congr rfl fun k _ => ?_
  unfold tally
  rw [← Finset.prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i hi => ?_
  have h : patternKey (data i) = k := (mem_filter.mp hi).2
  simp only [probability, packed_site, h]

end FixedTaxonLikelihoodProof
