module

public import LocalEdges

@[expose] public section

namespace CaterpillarProjection

open Finset

variable {V : Type*} [LinearOrder V]

abbrev EdgeCoordinate (V : Type*) := {s : Finset V // s.card = 2}
abbrev TripleArray (V : Type*) := V → V → V → ℚ

/-- Use zero on repeated-label coordinates so the array stores just the actual triples. -/
def nullSpace (V : Type*) : Submodule ℚ (TripleArray V) where
  carrier := {H | Annihilates H ∧ ∀ a b c, ¬ [a,b,c].Nodup → H a b c = 0}
  zero_mem' := by
    refine ⟨⟨fun _ _ _ => rfl, ?_, ?_⟩,fun _ _ _ _ => rfl⟩ <;> intros <;> simp
  add_mem' := by
    rintro H G ⟨h,z⟩ ⟨g,y⟩
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro a b c
      exact congrArg₂ (· + ·) (h.sym a b c) (g.sym a b c)
    · intro a b c nd
      simp only [Pi.add_apply]
      linarith [h.three a b c nd,g.three a b c nd]
    · intro a b c d nd
      simp only [Pi.add_apply]
      linarith [h.four a b c d nd,g.four a b c d nd]
    · intro a b c nd
      simp [z a b c nd,y a b c nd]
  smul_mem' := by
    rintro k H ⟨h,z⟩
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro a b c
      exact congrArg (k * ·) (h.sym a b c)
    · intro a b c nd
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, h.three a b c nd, mul_zero]
    · intro a b c d nd
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, h.four a b c d nd, mul_zero]
    · intro a b c nd
      simp [z a b c nd]

def edgeRead (w : EdgeCoordinate V → ℚ) (a b : V) : ℚ :=
  if h : a=b then 0 else (if a<b then (1:ℚ) else -1) * w ⟨{a,b},Finset.card_pair h⟩

theorem read_anti (w : EdgeCoordinate V → ℚ) (a b : V) : edgeRead w a b = -edgeRead w b a := by
  rcases lt_trichotomy a b with h|rfl|h
  · simp [edgeRead,h.ne,h.ne',h,not_lt_of_gt h,Finset.pair_comm b a]
  · simp [edgeRead]
  · simp [edgeRead,h.ne,h.ne',h,not_lt_of_gt h,Finset.pair_comm b a]

omit [LinearOrder V] in
private theorem nodup_swap (a b c : V) : [a,b,c].Nodup ↔ [a,c,b].Nodup := by
  simp [List.nodup_cons]; tauto

def edgeArray (w : EdgeCoordinate V → ℚ) (a b c : V) : ℚ :=
  if [a,b,c].Nodup then edgeRead w a b + edgeRead w a c else 0

theorem array_mem (w : EdgeCoordinate V → ℚ) : edgeArray w ∈ nullSpace V := by
  have symm (a b c : V) : edgeArray w a b c = edgeArray w a c b := by
    by_cases h : [a,b,c].Nodup <;> simp [edgeArray,← nodup_swap a b c,h,add_comm]
  constructor
  · refine ⟨symm,?_,?_⟩
    · intro a b c h
      have h' : [b,a,c].Nodup ∧ [c,a,b].Nodup := by simp_all [List.nodup_cons] ; aesop
      simp only [edgeArray,h,h'.1,h'.2,ite_true]
      exact (potentials_annihilate _ (read_anti w)).three _ _ _ h
    · intro a b c d h
      have h' : [a,c,d].Nodup ∧ [b,c,d].Nodup ∧ [c,a,b].Nodup ∧ [d,a,b].Nodup := by
        simp_all [List.nodup_cons] ; aesop
      simp only [edgeArray,h'.1,h'.2.1,h'.2.2.1,h'.2.2.2,ite_true]
      exact (potentials_annihilate _ (read_anti w)).four _ _ _ _ h
  · intro a b c hd
    simp [edgeArray,hd]

def edgeMap : (EdgeCoordinate V → ℚ) →ₗ[ℚ] nullSpace V where
  toFun w := ⟨edgeArray w, array_mem w⟩
  map_add' x y := by
    ext a b c
    simp only [Submodule.coe_add,Pi.add_apply,edgeArray,edgeRead]
    split_ifs <;> ring
  map_smul' k x := by
    ext a b c
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,edgeArray,edgeRead]
    split_ifs <;> ring

private theorem helpers [Fintype V] (n : 4 ≤ Fintype.card V) (a b : V) (h : a ≠ b) :
    ∃ c d, [a,b,c,d].Nodup := by
  have card : 1 < ((univ : Finset V) \ {a,b}).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair h]
    omega
  obtain ⟨c,hc,d,hd,hcd⟩ := one_lt_card.mp card
  simp at hc hd
  exact ⟨c,d,by simp_all [List.nodup_cons] ; aesop⟩

private theorem fourth_label [Fintype V] (n : 4 ≤ Fintype.card V) (a b c : V)
    (nd : [a,b,c].Nodup) : ∃ d, [a,b,c,d].Nodup := by
  simp [List.nodup_cons] at nd
  have card : 0 < ((univ : Finset V) \ {a,b,c}).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have : ({a,b,c} : Finset V).card = 3 := by simp [nd.1.1, nd.1.2, nd.2]
    omega
  obtain ⟨d,hd⟩ := Finset.card_pos.mp card
  simp at hd
  exact ⟨d, by simp_all [List.nodup_cons] ; aesop⟩

theorem edgeMap_bijective [Fintype V] (n : 4 ≤ Fintype.card V) :
    Function.Bijective (edgeMap (V := V)) := by
  constructor
  · intro x y eq
    have coincide (a b c : V) (h : [a,b,c].Nodup) :
        edgeRead x a b + edgeRead x a c = edgeRead y a b + edgeRead y a c := by
      have z := congrArg (fun f : nullSpace V => f.val a b c) eq
      simpa [edgeMap,edgeArray,h] using z
    funext e
    obtain ⟨s,hs⟩ := e
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hs
    have z := edge_injectivity _ _ (helpers n) coincide a b hab
    by_cases lt : a<b <;> simpa [edgeRead,hab,lt] using z
  · rintro ⟨H,h,zero⟩
    obtain ⟨u,anti,rep⟩ := all_edge_potentials H h (helpers n) (fourth_label n)
    have nonempty (s : EdgeCoordinate V) : s.val.Nonempty := card_pos.mp (by rw [s.property]; decide)
    let w (s : EdgeCoordinate V) := u (s.val.min' (nonempty s)) (s.val.max' (nonempty s))
    have compatible (a b : V) (hn : a ≠ b) : edgeRead w a b = u a b := by
      by_cases lt : a<b
      · simp [w,edgeRead,hn,lt,min_eq_left lt.le,max_eq_right lt.le]
      · have le := le_of_not_gt lt
        simp [w,edgeRead,hn,lt,min_eq_right le,max_eq_left le]
        exact (anti a b).symm
    refine ⟨w,?_⟩
    ext a b c
    change edgeArray w a b c = H a b c
    by_cases hd : [a,b,c].Nodup
    · have hn : a ≠ b ∧ a ≠ c := by simpa [List.nodup_cons] using (List.nodup_cons.mp hd).1
      simp [edgeArray,hd,compatible a b hn.1,compatible a c hn.2,rep a b c hd]
    · simp [edgeArray,hd,zero a b c hd]

/-- For every n≥4, the rational dimension of the array space given by the
triple and four-point annihilator equations is exactly n choose 2. -/
theorem annihilator_dimension [Fintype V] (n : 4 ≤ Fintype.card V) :
    Module.finrank ℚ (nullSpace V) = (Fintype.card V).choose 2 := by
  let e := LinearEquiv.ofBijective (edgeMap (V := V)) (edgeMap_bijective n)
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_finset_len]

end CaterpillarProjection
