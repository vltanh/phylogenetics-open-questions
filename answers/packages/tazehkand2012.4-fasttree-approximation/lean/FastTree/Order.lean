module

public import FastTree.Defs

@[expose] public section

namespace FastTree

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] in
theorem pair_symm (x y : V) (h : x ≠ y) : pair x y h = pair y x h.symm := by
  apply Subtype.ext
  by_cases hxy : x < y
  · simp [pair, hxy, not_lt.mpr hxy.le]
  · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hxy) h.symm
    simp [pair, hxy, hyx]

theorem time_symm (r : Ranking V) (x y : V) : time r x y = time r y x := by
  by_cases hxy : x = y
  · subst y; rfl
  · simp [time, hxy, Ne.symm hxy, pair_symm x y hxy]

theorem time_lt (r : Ranking V) {x y : V} (h : x ≠ y) :
    time r x y < Fintype.card (Edge V) := by
  simp [time, h]

omit [Fintype V] in
theorem pair_endpoints {x y : V} (h : x ≠ y) (e : Edge V) :
    pair x y h = e ↔ (x = e.val.1 ∧ y = e.val.2) ∨ (x = e.val.2 ∧ y = e.val.1) := by
  constructor
  · intro he
    have hv := congrArg Subtype.val he
    by_cases hxy : x < y
    · left
      have hp : (x, y) = e.val := by simpa [pair, hxy] using hv
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    · right
      have hpair : (y, x) = e.val := by simpa [pair, hxy] using hv
      exact ⟨(congrArg Prod.snd hpair), (congrArg Prod.fst hpair)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · apply Subtype.ext
      simp [pair, e.property]
    · rw [pair_symm]
      apply Subtype.ext
      simp [pair, e.property]

theorem time_edge (r : Ranking V) (e : Edge V) :
    time r e.val.1 e.val.2 = (r e).val := by
  have hne := ne_of_lt e.property
  have he : pair e.val.1 e.val.2 hne = e :=
    (pair_endpoints hne e).mpr (Or.inl ⟨rfl, rfl⟩)
  simp [time, hne, he]

omit [Fintype V] in
theorem edge_weight (W : V → V → ℤ) (hs : ∀ x y, W x y = W y x)
    (x y : V) (h : x ≠ y) : W (pair x y h).val.1 (pair x y h).val.2 = W x y := by
  by_cases hxy : x < y
  · simp [pair, hxy]
  · simp [pair, hxy, hs y x]

/-- Every symmetric finite pair-weight function admits an actual complete sorted
edge permutation. The integer key resolves ties with a bijective finite label. -/
theorem sorted_exists (W : V → V → ℤ) (hs : ∀ x y, W x y = W y x) :
    ∃ r : Ranking V, Sorted W r := by
  classical
  let M := Fintype.card (Edge V)
  let label := Fintype.equivFin (Edge V)
  let w (e : Edge V) := W e.val.1 e.val.2
  let key (e : Edge V) : ℤ := -w e * M + (label e).val
  have strict {e f : Edge V} (h : w f < w e) : key e < key f := by
    have he : ((label e).val : ℤ) < M := by exact_mod_cast (label e).isLt
    have hf : (0 : ℤ) ≤ (label f).val := by positivity
    have hm : (0 : ℤ) ≤ M := by positivity
    have hw : w f + 1 ≤ w e := by omega
    dsimp only [key]
    nlinarith
  have inj : Function.Injective key := by
    intro e f h
    obtain hef | heq | hfe := lt_trichotomy (w e) (w f)
    · exact False.elim ((strict hef).ne h.symm)
    · apply label.injective
      apply Fin.ext
      have : ((label e).val : ℤ) = (label f).val := by
        dsimp only [key] at h
        rw [heq] at h
        linarith
      exact_mod_cast this
    · exact False.elim ((strict hfe).ne h)
  let S := univ.image key
  let f (e : Edge V) : S := ⟨key e, mem_image_of_mem _ (mem_univ _)⟩
  have onto : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨e, _, he⟩ := mem_image.mp hu
    exact ⟨e, Subtype.ext he⟩
  let e := Equiv.ofBijective f ⟨fun x y h => inj (congrArg Subtype.val h), onto⟩
  have size : S.card = M := by simp [S, card_image_of_injective _ inj, M]
  let rank := (S.orderIsoOfFin size).symm
  let r : Ranking V := e.trans rank.toEquiv
  refine ⟨r, ?_⟩
  intro x y u v hxy huv hW
  have hw : w (pair u v huv) < w (pair x y hxy) := by
    simpa [w, edge_weight W hs] using hW
  have h := rank.strictMono (show e (pair x y hxy) < e (pair u v huv) from strict hw)
  simpa [time, hxy, huv, r] using h

omit [LinearOrder V] in
theorem closeness_symm (R : V → V → V → Prop)
    (hs : ∀ x y z, R x y z ↔ R y x z) (x y : V) :
    closeness R x y = closeness R y x := by
  classical
  have hp : positive R x y = positive R y x := by
    unfold positive
    apply sum_congr rfl
    intro z _
    simp [hs x y z]
  unfold closeness
  rw [hp]
  unfold positive
  ring

end FastTree
