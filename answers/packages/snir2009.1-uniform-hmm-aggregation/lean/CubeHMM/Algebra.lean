module

public import CubeHMM.Defs

@[expose] public section

namespace CubeHMM

variable {I A Q : Type*}

@[simp] theorem xor_zero (x : Cube I) : xorCube x zeroCube = x := by
  funext i
  cases hx : x i <;> simp [xorCube, zeroCube, hx]

@[simp] theorem zero_xor (x : Cube I) : xorCube zeroCube x = x := by
  funext i
  cases hx : x i <;> simp [xorCube, zeroCube, hx]

theorem xor_comm (x y : Cube I) : xorCube x y = xorCube y x := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [xorCube, hx, hy]

theorem xor_assoc (x y z : Cube I) :
    xorCube (xorCube x y) z = xorCube x (xorCube y z) := by
  funext i
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp [xorCube, hx, hy, hz]

@[simp] theorem xor_self (x : Cube I) : xorCube x x = zeroCube := by
  funext i
  cases hx : x i <;> simp [xorCube, zeroCube, hx]

@[simp] theorem xor_cancel (x y : Cube I) : xorCube x (xorCube x y) = y := by
  rw [← xor_assoc, xor_self, zero_xor]

theorem xor_recenter (x y z : Cube I) :
    xorCube y (xorCube x z) = xorCube z (xorCube x y) := by
  funext i
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp [xorCube, hx, hy, hz]

variable [DecidableEq I]

@[simp] theorem mask_empty : (mask (∅ : Finset I)) = zeroCube := by
  funext i
  simp [mask, zeroCube]

theorem mask_insert (i : I) (s : Finset I) (hi : i ∉ s) :
    mask (insert i s) = xorCube (mask s) (bit i) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [mask, bit, xorCube, hi]
  · by_cases hjs : j ∈ s <;> simp [mask, bit, xorCube, hji, hjs]

theorem mask_all [Fintype I] (z : Cube I) :
    mask (Finset.univ.filter fun i => z i = true) = z := by
  funext i
  cases hz : z i <;> simp [mask, hz]

theorem flip_translate (i : I) (x z : Cube I) :
    xorCube (flip i x) z = xorCube x (xorCube (bit i) z) := by
  exact xor_assoc x (bit i) z

/-- The generators suffice: compatible fibers are invariant under every translation. -/
theorem translate_compatible [Fintype I] {q : Cube I → Q}
    (hq : EventCompatible q flip) (z : Cube I) {x y : Cube I}
    (hxy : q x = q y) : q (xorCube x z) = q (xorCube y z) := by
  have hm : ∀ s : Finset I,
      q (xorCube x (mask s)) = q (xorCube y (mask s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hxy
    | @insert i s hi ih =>
        simpa only [mask_insert i s hi, flip, xor_assoc] using
          hq i (xorCube x (mask s)) (xorCube y (mask s)) ih
  simpa only [mask_all] using hm (Finset.univ.filter fun i => z i = true)

/-- Symmetric-coordinate classification: all fibers are cosets of the zero fiber. -/
theorem flip_iff_cosets [Fintype I] (q : Cube I → Q) :
    EventCompatible q flip ↔
      ∀ x y, q x = q y ↔ Period q (xorCube x y) := by
  constructor
  · intro hq x y
    constructor
    · intro hxy z
      have h := translate_compatible hq (xorCube x z) hxy
      rw [xor_cancel, xor_recenter] at h
      exact h.symm
    · intro hp
      have h := hp x
      rw [xor_cancel] at h
      exact h.symm
  · intro hc i x y hxy
    apply (hc (flip i x) (flip i y)).2
    have hh : xorCube (flip i x) (flip i y) = xorCube x y := by
      funext j
      by_cases hji : j = i
      · subst j
        cases x i <;> cases y i <;> simp [flip, xorCube, bit]
      · simp [flip, xorCube, bit, hji]
    rw [hh]
    exact (hc x y).1 hxy

omit [DecidableEq I] in
theorem periods_closed (E : Cube I → A) :
    Period E zeroCube ∧
      ∀ a b, Period E a → Period E b → Period E (xorCube a b) := by
  constructor
  · intro x
    simp
  · intro a b ha hb x
    rw [← xor_assoc]
    exact (hb (xorCube x a)).trans (ha x)

theorem profile_compatible (E : Cube I → A) :
    EventCompatible (Profile E) flip := by
  intro i x y hxy
  funext z
  have h := congrFun hxy (xorCube (bit i) z)
  simpa only [Profile, flip_translate] using h

omit [DecidableEq I] in
theorem profile_refines (E : Cube I → A) {x y : Cube I}
    (hxy : Profile E x = Profile E y) : E x = E y := by
  have h := congrFun hxy zeroCube
  simpa only [Profile, xor_zero] using h

omit [DecidableEq I] in
theorem profile_cosets (E : Cube I → A) (x y : Cube I) :
    Profile E x = Profile E y ↔ Period E (xorCube x y) := by
  constructor
  · intro h z
    have hz := congrFun h (xorCube x z)
    change E (xorCube x (xorCube x z)) = E (xorCube y (xorCube x z)) at hz
    rw [xor_cancel, xor_recenter] at hz
    exact hz.symm
  · intro hp
    funext z
    have h := hp (xorCube x z)
    have hx : xorCube (xorCube x z) (xorCube x y) = xorCube y z := by
      funext i
      cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp [xorCube, hx, hy, hz]
    rw [hx] at h
    exact h.symm

/-- Coarsest symmetric-coordinate quotient retaining every emission signature. -/
theorem profile_coarsest [Fintype I] (E : Cube I → A) (q : Cube I → Q)
    (hq : EventCompatible q flip)
    (he : ∀ x y, q x = q y → E x = E y) :
    ∀ x y, q x = q y → Profile E x = Profile E y := by
  intro x y hxy
  funext z
  exact he _ _ (translate_compatible hq z hxy)

@[simp] theorem put_self (i : I) (x : Cube I) : put i (x i) x = x := by
  funext j
  by_cases hji : j = i <;> simp [put, hji]

theorem flip_eq_put (i : I) (x : Cube I) : flip i x = put i (!(x i)) x := by
  funext j
  by_cases hji : j = i
  · subst j
    cases hx : x i <;> simp [flip, xorCube, bit, put, hx]
  · simp [flip, xorCube, bit, put, hji]

@[simp] theorem patch_empty (z x : Cube I) : patch ∅ z x = x := by
  funext j
  simp [patch]

theorem patch_insert (i : I) (s : Finset I) (z x : Cube I) :
    patch (insert i s) z x = put i (z i) (patch s z x) := by
  funext j
  by_cases hji : j = i <;> simp [patch, put, hji]

theorem patch_erase [Fintype I] (i : I) (z x : Cube I) :
    patch (Finset.univ.erase i) z x = put i (x i) z := by
  funext j
  by_cases hji : j = i <;> simp [patch, put, hji]

theorem patch_compatible {q : Cube I → Q} (hq : EventCompatible q putEvents)
    (s : Finset I) (z : Cube I) {x y : Cube I} (hxy : q x = q y) :
    q (patch s z x) = q (patch s z y) := by
  induction s using Finset.induction_on with
  | empty => simpa using hxy
  | @insert i s hi ih =>
      simpa only [patch_insert, putEvents] using
        hq (i, z i) (patch s z x) (patch s z y) ih

theorem equal_puts_inessential {q : Cube I → Q} (i : I)
    (h : ∀ z, q (put i false z) = q (put i true z)) : ¬ Essential q i := by
  rintro ⟨z, hz⟩
  apply hz
  rw [flip_eq_put]
  cases hb : z i with
  | false =>
      have h0 : put i false z = z := by simpa only [hb] using put_self i z
      simpa only [hb, Bool.not_false] using (h z).symm.trans (congrArg q h0)
  | true =>
      have h1 : put i true z = z := by simpa only [hb] using put_self i z
      simpa only [hb, Bool.not_true] using (h z).trans (congrArg q h1)

theorem pair_collapse_inessential [Fintype I] {q : Cube I → Q}
    (hq : EventCompatible q putEvents) {x y : Cube I}
    (hxy : q x = q y) (i : I) (hd : x i ≠ y i) : ¬ Essential q i := by
  classical
  have hc : ∀ z, q (put i (x i) z) = q (put i (y i) z) := by
    intro z
    simpa only [patch_erase] using
      patch_compatible hq (Finset.univ.erase i) z hxy
  apply equal_puts_inessential i
  intro z
  cases hx : x i <;> cases hy : y i
  · exact False.elim (hd (hx.trans hy.symm))
  · simpa only [hx, hy] using hc z
  · simpa only [hx, hy] using (hc z).symm
  · exact False.elim (hd (hx.trans hy.symm))

theorem inessential_mask {q : Cube I → Q} (s : Finset I) (x : Cube I)
    (h : ∀ i ∈ s, ¬ Essential q i) : q (xorCube x (mask s)) = q x := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro h; simp
  | @insert i s hi ih =>
      intro h
      have hs : ∀ j ∈ s, ¬ Essential q j := by
        intro j hj
        exact h j (Finset.mem_insert_of_mem hj)
      have hf : q (flip i (xorCube x (mask s))) = q (xorCube x (mask s)) := by
        by_contra hn
        exact h i (Finset.mem_insert_self i s) ⟨_, hn⟩
      simpa only [mask_insert i s hi, flip, xor_assoc] using hf.trans (ih hs)

/-- Every function depends only on its essential coordinates. -/
theorem essential_agreement [Fintype I] (q : Cube I → Q) (x y : Cube I)
    (h : ∀ i, Essential q i → x i = y i) : q x = q y := by
  let z := xorCube x y
  let s := Finset.univ.filter fun i => z i = true
  have hs : ∀ i ∈ s, ¬ Essential q i := by
    intro i hi he
    have ht : z i = true := (Finset.mem_filter.mp hi).2
    have heq := h i he
    have hf : z i = false := by
      dsimp [z, xorCube]
      rw [heq]
      cases y i <;> rfl
    rw [hf] at ht
    contradiction
  have hm := inessential_mask s x hs
  have hmask : mask s = z := mask_all z
  rw [hmask] at hm
  change q (xorCube x (xorCube x y)) = q x at hm
  rw [xor_cancel] at hm
  exact hm.symm

/-- Direction-specific coordinate classification: fibers are coordinate cylinders. -/
theorem put_iff_coordinates [Fintype I] (q : Cube I → Q) :
    EventCompatible q putEvents ↔
      ∀ x y, q x = q y ↔ ∀ i, Essential q i → x i = y i := by
  classical
  constructor
  · intro hq x y
    constructor
    · intro hxy i hi
      by_contra hd
      exact pair_collapse_inessential hq hxy i hd hi
    · exact essential_agreement q x y
  · intro hc ib x y hxy
    apply (hc _ _).2
    intro i hi
    by_cases hid : i = ib.1
    · simp [putEvents, put, hid]
    · simp only [putEvents, put, hid, ite_false]
      exact (hc x y).1 hxy i hi

/-- The coarsest permitted directed-coordinate quotient must retain every
emission-essential coordinate. -/
theorem essential_coarsest [Fintype I] (E : Cube I → A) (q : Cube I → Q)
    (hq : EventCompatible q putEvents)
    (he : ∀ x y, q x = q y → E x = E y) :
    ∀ x y, q x = q y → ∀ i, Essential E i → x i = y i := by
  classical
  intro x y hxy i hi
  by_contra hd
  have hqi := pair_collapse_inessential hq hxy i hd
  rcases hi with ⟨z, hz⟩
  apply hz
  apply he
  by_contra hn
  exact hqi ⟨z, hn⟩

theorem coordinates_compatible (s : Finset I) :
    EventCompatible (coordinateMap s) putEvents := by
  intro ib x y hxy
  funext j
  change (if j.val = ib.1 then ib.2 else x j.val) =
    (if j.val = ib.1 then ib.2 else y j.val)
  have hj : x j.val = y j.val := congrFun hxy j
  rw [hj]

/-- Existence and minimality of the directed-coordinate compression, with the
essential set given explicitly. -/
theorem coordinates_minimal [Fintype I] (E : Cube I → A) (s : Finset I)
    (hs : ∀ i, Essential E i ↔ i ∈ s) :
    EventCompatible (coordinateMap s) putEvents ∧
    (∀ x y, coordinateMap s x = coordinateMap s y → E x = E y) ∧
    (∀ (q : Cube I → Q), EventCompatible q putEvents →
      (∀ x y, q x = q y → E x = E y) →
      ∀ x y, q x = q y → coordinateMap s x = coordinateMap s y) := by
  refine ⟨coordinates_compatible s, ?_, ?_⟩
  · intro x y hxy
    apply essential_agreement E x y
    intro i hi
    exact congrFun hxy ⟨i, (hs i).1 hi⟩
  · intro q hq he x y hxy
    funext i
    exact essential_coarsest E q hq he x y hxy i.val ((hs i.val).2 i.property)

/-- Any predicate containing one cube vertex and closed under flips contains all. -/
theorem flip_induction [Fintype I] (P : Cube I → Prop) (a : Cube I)
    (ha : P a) (hc : ∀ i x, P x → P (flip i x)) : ∀ x, P x := by
  intro x
  have hm : ∀ s : Finset I, P (xorCube a (mask s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ha
    | @insert i s hi ih =>
        simpa only [mask_insert i s hi, flip, xor_assoc] using hc i _ ih
  have h := hm (Finset.univ.filter fun i => xorCube a x i = true)
  rw [mask_all, xor_cancel] at h
  exact h

/-- For freely fitted source-specific rates only the discrete and constant
partitions are uniformly compatible on the full switching cube. -/
theorem source_iff_trivial [Fintype I] (q : Cube I → Q) :
    EventCompatible q sourceEvents ↔
      Function.Injective q ∨ ∀ x y, q x = q y := by
  classical
  constructor
  · intro hq
    by_cases hinj : Function.Injective q
    · exact Or.inl hinj
    · right
      have hp : ∃ a b, q a = q b ∧ a ≠ b := by
        unfold Function.Injective at hinj
        push Not at hinj
        exact hinj
      rcases hp with ⟨a, b, hab, hne⟩
      have hc : ∀ i z, q z = q a → q (flip i z) = q a := by
        intro i z hz
        by_cases hza : z = a
        · subst z
          have h := hq (a, i) a b hab
          have h' : q (flip i a) = q b := by
            simpa only [sourceEvents, sourceMove, ite_true,
              ite_eq_right (Ne.symm hne)] using h
          exact h'.trans hab.symm
        · have h := hq (z, i) z a hz
          simpa only [sourceEvents, sourceMove, ite_true,
            ite_eq_right (Ne.symm hza)] using h
      have hall := flip_induction (fun z => q z = q a) a rfl hc
      intro x y
      exact (hall x).trans (hall y).symm
  · rintro (hi | hc) ai x y hxy
    · rw [hi hxy]
    · exact hc _ _

theorem stacked_display_table :
    stackedDisplay (twoBits false false) =
      some (.join (.join (.join (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)) ∧
    stackedDisplay (twoBits true false) =
      some (.join (.join (.leaf 0) (.join (.leaf 1) (.leaf 3))) (.leaf 2)) ∧
    stackedDisplay (twoBits false true) =
      some (.join (.join (.leaf 0) (.leaf 1)) (.join (.leaf 2) (.leaf 3))) ∧
    stackedDisplay (twoBits true true) =
      some (.join (.join (.leaf 0) (.leaf 1)) (.join (.leaf 2) (.leaf 3))) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem stacked_display_not_compatible :
    ¬ EventCompatible stackedDisplay flip := by
  intro h
  have he : stackedDisplay (twoBits false true) =
      stackedDisplay (twoBits true true) := rfl
  have hn : stackedDisplay (flip 1 (twoBits false true)) ≠
      stackedDisplay (flip 1 (twoBits true true)) := by decide
  exact hn (h 1 _ _ he)

theorem sameTree_invariants {a b : LeafTree} (h : SameTree a b) :
    leafSet a = leafSet b ∧ clades a = clades b := by
  induction h with
  | refl t => exact ⟨rfl, rfl⟩
  | swap a b =>
      constructor <;> simp [leafSet, clades, Finset.union_comm]
  | join_congr ha hb iha ihb =>
      constructor <;> simp [leafSet, clades, iha.1, ihb.1, iha.2, ihb.2]
  | symm h ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans ha hb iha ihb => exact ⟨iha.1.trans ihb.1, iha.2.trans ihb.2⟩

theorem stacked_clades_table :
    stackedClades (twoBits false false) =
      {({0, 3} : Finset (Fin 4)), {0, 1, 3}, Finset.univ} ∧
    stackedClades (twoBits true false) =
      {({1, 3} : Finset (Fin 4)), {0, 1, 3}, Finset.univ} ∧
    stackedClades (twoBits false true) =
      {({0, 1} : Finset (Fin 4)), {2, 3}, Finset.univ} ∧
    stackedClades (twoBits true true) =
      {({0, 1} : Finset (Fin 4)), {2, 3}, Finset.univ} := by
  decide

theorem stacked_clades_not_compatible :
    ¬ EventCompatible stackedClades flip := by
  intro h
  have he : stackedClades (twoBits false true) =
      stackedClades (twoBits true true) := rfl
  have hn : stackedClades (flip 1 (twoBits false true)) ≠
      stackedClades (flip 1 (twoBits true true)) := by decide
  exact hn (h 1 _ _ he)

end CubeHMM
