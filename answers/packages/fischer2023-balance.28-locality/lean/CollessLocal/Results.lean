module
public import CollessLocal.Defs
public noncomputable section
namespace CollessLocal
open Finset
attribute [local instance] Classical.propDecidable

private theorem sum_one_exception {R : Type*} [AddCommMonoid R] {d : ℕ}
    (j : Fin d) (a b : R) :
    (∑ z : Fin d, if z = j then a else b) = a + (d - 1) • b := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hconst : (∑ z ∈ Finset.univ.erase j, if z = j then a else b) =
      ∑ _z ∈ Finset.univ.erase j, b := by
    apply Finset.sum_congr rfl
    intro z hz
    exact ite_eq_right (Finset.mem_erase.mp hz).1
  rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
  simp [add_comm]

theorem comb_statistics (d i : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) :
    leaves (comb d i) = 1+i*(d-1) ∧
    size f (comb d i) = (leaves (comb d i):ℝ)*f 0 + (i:ℝ)*f d := by
  -- Induct over the distinguished child, separating index zero from the d-1 leaves.
  induction i with
  | zero => simp [comb, leaves, size]
  | succ i ih =>
    obtain ⟨hn,hs⟩ := ih
    have hd0 : 0 < d := by omega
    let j : Fin d := ⟨0,hd0⟩
    have htest (z : Fin d) : z.val = 0 ↔ z=j := by simp [j, Fin.ext_iff]
    have hleaves (z : Fin d) : leaves (if z = j then comb d i else .leaf) =
        if z = j then leaves (comb d i) else 1 := by by_cases hz : z = j <;> simp [hz, leaves]
    have hsize (z : Fin d) : size f (if z = j then comb d i else .leaf) =
        if z = j then size f (comb d i) else f 0 := by by_cases hz : z = j <;> simp [hz, size]
    simp only [comb, htest, size, leaves, hleaves, hsize, sum_one_exception]
    constructor
    · simp [hn, Nat.succ_mul, Nat.add_assoc]
    · rw [hs]
      simp only [nsmul_eq_mul, mul_one, Nat.cast_id, Nat.cast_add, Nat.cast_succ]
      ring

theorem parent_defect (D : Dissim) (f : ℕ → ℝ) (r : ℕ) (i : Fin r)
    (s : Fin r → Tree) (t u : Tree) :
    defect D f (.wrap r i s .hole) t u =
      D (List.ofFn fun j => size f (Function.update s i u j)) -
      D (List.ofFn fun j => size f (Function.update s i t j)) := by
  classical
  have hsum (u : Tree) :
      (∑ j, score D f (Function.update s i u j)) =
      (∑ j ∈ (Finset.univ.erase i), score D f (s j)) + score D f u := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Function.update, (Finset.mem_erase.mp hj).1]
    · simp
  simp only [defect, fill, score, hsum]
  ring

private theorem defect_wrap (D : Dissim) (f : ℕ → ℝ) (r : ℕ) (i : Fin r)
    (s : Fin r → Tree) (ctx : Context) (t u : Tree) :
    defect D f (.wrap r i s ctx) t u =
      defect D f ctx t u +
        defect D f (.wrap r i s .hole) (fill ctx t) (fill ctx u) := by
  simp only [defect, fill]
  ring

theorem duplicate_test (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ)
    (ha : degrees A) (hd : faithful D) (hl : locality A D f) : homogeneous A f := by
  intro t u ht hu he
  obtain ⟨r, hr⟩ := ha.1
  have hr₂ := ha.2 r hr
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hji : j ≠ i := by
    intro h
    exact (by decide : 1 ≠ 0) (congrArg Fin.val h)
  let s : Fin r → Tree := fun _ => t
  have hc : admissible A (.wrap r i s .hole) := ⟨hr, fun _ _ => ht, trivial⟩
  have hdefect := hl _ t u hc ht hu he
  rw [parent_defect] at hdefect
  have htmem : size f t ∈ List.ofFn (fun k => size f (Function.update s i t k)) :=
    List.mem_ofFn.mpr ⟨i, by simp⟩
  have htzero : D (List.ofFn (fun k => size f (Function.update s i t k))) = 0 := by
    apply (hd.2.2 _ (List.ne_nil_of_mem htmem)).2
    intro x hx y hy
    rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
    rcases List.mem_ofFn.mp hy with ⟨l, rfl⟩
    have updates : Function.update s i t = s := by simp [s]
    rw [updates]
  have humem : size f u ∈ List.ofFn (fun k => size f (Function.update s i u k)) :=
    List.mem_ofFn.mpr ⟨i, by simp⟩
  have htmem' : size f t ∈ List.ofFn (fun k => size f (Function.update s i u k)) :=
    List.mem_ofFn.mpr ⟨j, by simp [Function.update_of_ne hji, s]⟩
  have huzero : D (List.ofFn (fun k => size f (Function.update s i u k))) = 0 := by
    rwa [htzero, sub_zero] at hdefect
  exact (hd.2.2 _ (List.ne_nil_of_mem humem)).1 huzero _ htmem' _ humem

theorem size_substitution (f : ℕ → ℝ) (ctx : Context) (t u : Tree)
    (h : size f t = size f u) : size f (fill ctx t) = size f (fill ctx u) := by
  induction ctx with
  | hole => exact h
  | wrap d i s inner ih =>
    simp only [fill, size]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : j=i
    · subst j; simpa [Function.update] using ih
    · simp [Function.update, e]

theorem leaf_size_formula (A : Set ℕ) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ d ∈ A, f d = ((d:ℝ)-1)*c) (t : Tree) (ht : good A t) :
    size f t = (leaves t:ℝ)*f 0 + ((leaves t:ℝ)-1)*c := by
  induction t with
  | leaf => simp [size, leaves]
  | node d s ih =>
    obtain ⟨hd,hs⟩ := ht
    simp only [size, leaves, Nat.cast_sum, hf d hd]
    simp_rw [fun i => ih i (hs i)]
    simp [Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring

private theorem defect_eq_zero_of_size (D : Dissim) (f : ℕ → ℝ) (ctx : Context)
    (t u : Tree) (H : size f t = size f u) : defect D f ctx t u = 0 := by
  induction ctx with
  | hole => simp [defect, fill]
  | wrap d i s inner ih =>
    have hsize := size_substitution f inner t u H
    have hvec : (fun j => size f (Function.update s i (fill inner t) j)) =
                (fun j => size f (Function.update s i (fill inner u) j)) := by
      funext j
      by_cases e : j=i
      · subst j; simpa using hsize
      · simp [Function.update, e]
    have hp := parent_defect D f d i s (fill inner t) (fill inner u)
    rw [hvec, sub_self] at hp
    simp only [defect, fill] at hp ih ⊢
    linarith

theorem homogeneous_local (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ)
    (hh : homogeneous A f) : locality A D f := by
  intro ctx t u _ ht hu he
  exact defect_eq_zero_of_size D f ctx t u (hh t u ht hu he)

private theorem comb_good {A : Set ℕ} {d : ℕ} (n : ℕ) (hd : d ∈ A) :
    good A (comb d n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨hd, ?_⟩
    intro i
    by_cases hi : i.val = 0 <;> simp [hi, ih, good]

theorem comb_ratio (A : Set ℕ) (f : ℕ → ℝ) (hh : homogeneous A f)
    (p q : ℕ) (hp : p ∈ A) (hq : q ∈ A) (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) :
    ((q:ℝ)-1)*f p = ((p:ℝ)-1)*f q := by
  have e₁ := comb_statistics p (q-1) hp2 f
  have e₂ := comb_statistics q (p-1) hq2 f
  have hn : leaves (comb p (q-1)) = leaves (comb q (p-1)) := by
    rw [e₁.1,e₂.1, Nat.mul_comm (q-1) (p-1)]
  have hs := hh _ _ (comb_good _ hp) (comb_good _ hq) hn
  rw [e₁.2,e₂.2,hn] at hs
  simp [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_sub (by omega : 1 ≤ q)] at hs
  linarith

theorem locality_iff (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ)
    (ha : degrees A) (hd : faithful D) (hf : ∀ d, 0 ≤ f d) :
    locality A D f ↔ proportional A f := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := ha.1
    have hp2 := ha.2 p hp
    have hreal : (1:ℝ) < p := by exact_mod_cast (show 1<p by omega)
    have hpos : 0 < (p:ℝ)-1 := by linarith
    refine ⟨f p / ((p:ℝ)-1), div_nonneg (hf p) hpos.le, ?_⟩
    intro q hq
    have e := comb_ratio A f (duplicate_test A D f ha hd h) p q hp hq hp2 (ha.2 q hq)
    field_simp
    linarith
  · rintro ⟨c,_,hc⟩
    apply homogeneous_local
    intro t u ht hu he
    rw [leaf_size_formula A f c hc t ht, leaf_size_formula A f c hc u hu, he]

private def uniform (d : ℕ) (t : Tree) : Tree := .node d fun _ => t

private theorem uniform_good {A : Set ℕ} {d : ℕ} {t : Tree}
    (hd : d ∈ A) (ht : good A t) : good A (uniform d t) :=
  ⟨hd, fun _ => ht⟩

private theorem uniform_leaves (d : ℕ) (t : Tree) :
    leaves (uniform d t) = d * leaves t := by simp [uniform, leaves]

private theorem ofFn_nonempty {α : Type*} {d : ℕ} (hd : 0 < d) (x : Fin d → α) :
    List.ofFn x ≠ [] :=
  List.ne_nil_of_mem (List.mem_ofFn.mpr ⟨⟨0, hd⟩, rfl⟩)

private theorem identical_ofFn {d : ℕ} {x : Fin d → ℝ} :
    identical (List.ofFn x) ↔ ∀ i j, x i = x j := by
  constructor
  · intro h i j
    exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · intro h a ha b hb
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
    rcases List.mem_ofFn.mp hb with ⟨j, rfl⟩
    exact h i j

private theorem uniform_zero (D : Dissim) (f : ℕ → ℝ) (hD : faithful D)
    (d : ℕ) (hd : 0 < d) (t : Tree) (ht : score D f t = 0) :
    score D f (uniform d t) = 0 := by
  have h := (hD.2.2 _ (ofFn_nonempty hd (fun _ => size f t))).2
    (identical_ofFn.mpr (fun _ _ => rfl))
  simpa [uniform, score, ht] using h

private theorem iso_root_arity {p q : ℕ} {s : Fin p → Tree} {t : Fin q → Tree}
    (h : Iso (.node p s) (.node q t)) : p = q := by
  cases h with
  | node perm _ => simpa using Fintype.card_congr perm

theorem graft_unsound (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ) (hd : faithful D)
    (ha : degrees A) (hl : locality A D f) (p q : ℕ)
    (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) : ¬ sound A D f := by
  intro hs
  have hp₂ := ha.2 p hp
  have hq₂ := ha.2 q hq
  let t := uniform p (uniform q .leaf)
  let u := uniform q (uniform p .leaf)
  have ht : good A t := uniform_good hp (uniform_good hq trivial)
  have hu : good A u := uniform_good hq (uniform_good hp trivial)
  have he : leaves t = leaves u := by simp [t, u, uniform_leaves, leaves, Nat.mul_comm]
  have hz (d e : ℕ) (hd' : 0 < d) (he' : 0 < e) :
      score D f (uniform d (uniform e .leaf)) = 0 :=
    uniform_zero D f hd d hd' _ (uniform_zero D f hd e he' _ rfl)
  have htz : score D f t = 0 := hz p q (by omega) (by omega)
  have huz : score D f u = 0 := hz q p (by omega) (by omega)
  let i : Fin p := ⟨0, by omega⟩
  let j : Fin p := ⟨1, by omega⟩
  have hji : j ≠ i := by
    intro h
    exact (by decide : 1 ≠ 0) (congrArg Fin.val h)
  let s : Fin p → Tree := fun _ => t
  let ctx : Context := .wrap p i s .hole
  have hc : admissible A ctx := ⟨hp, fun _ _ => ht, trivial⟩
  have dold : fill ctx t = uniform p t := by simp [ctx, s, fill, uniform]
  have zold : score D f (fill ctx t) = 0 := by
    rw [dold]
    exact uniform_zero D f hd p (by omega) t htz
  have znew : score D f (fill ctx u) = 0 := by
    simpa [defect, zold, htz, huz] using hl ctx t u hc ht hu he
  have hnew : good A (fill ctx u) := by
    refine ⟨hp, ?_⟩
    intro k
    by_cases hki : k = i
    · subst k
      simpa [ctx, fill] using hu
    · simpa [ctx, fill, Function.update_of_ne hki, s] using ht
  have hfull := (hs (fill ctx u) hnew).1 znew
  have hi : Iso u t := by
    have hchildren : ∀ k l, Iso (Function.update s i u k) (Function.update s i u l) := hfull.2
    simpa [Function.update_of_ne hji, s] using hchildren i j
  exact hne (iso_root_arity hi).symm

private theorem iso_leaves {t u : Tree} (h : Iso t u) : leaves t = leaves u := by
  induction h with
  | leaf => rfl
  | @node p q s t perm _ ih =>
    simp only [leaves]
    calc
      _ = ∑ i : Fin p, leaves (t (perm i)) := Finset.sum_congr rfl (fun i _ => ih i)
      _ = _ := Equiv.sum_comp perm (fun j => leaves (t j))

private theorem score_nonnegative {A : Set ℕ} (ha : degrees A) (D : Dissim)
    (hd : faithful D) (f : ℕ → ℝ) (t : Tree) (ht : good A t) : 0 ≤ score D f t := by
  induction t with
  | leaf => simp [score]
  | node d s ih =>
    have hpos : 0 < d := lt_of_lt_of_le (by decide) (ha.2 d ht.1)
    exact add_nonneg (Finset.sum_nonneg (fun i _ => ih i (ht.2 i)))
      (hd.2.1 _ (ofFn_nonempty hpos (fun i => size f (s i))))

private def perfectAt (r : ℕ) : Tree → ℕ → Prop
  | .leaf, h => h = 0
  | .node _ _, 0 => False
  | .node d s, h + 1 => d = r ∧ ∀ i, perfectAt r (s i) h

private theorem perfect_leaves {r h : ℕ} {t : Tree} (ht : perfectAt r t h) :
    leaves t = r ^ h := by
  induction t generalizing h with
  | leaf =>
    change h = 0 at ht
    simp [ht, leaves]
  | node d s ih =>
    cases h with
    | zero => exact ht.elim
    | succ h =>
      have hd : d = r := ht.1
      simp [leaves, fun i => ih i (ht.2 i), hd, pow_succ, Nat.mul_comm]

private theorem perfect_iso {r h : ℕ} {t u : Tree}
    (ht : perfectAt r t h) (hu : perfectAt r u h) : Iso t u := by
  induction h generalizing t u with
  | zero =>
    cases t with
    | leaf =>
      cases u with
      | leaf => exact .leaf
      | node => exact hu.elim
    | node => exact ht.elim
  | succ h ih =>
    cases t with
    | leaf => exact (Nat.succ_ne_zero h ht).elim
    | node d s =>
      cases u with
      | leaf => exact (Nat.succ_ne_zero h hu).elim
      | node e w =>
        have hd : d = r := ht.1
        have he : e = r := hu.1
        subst d
        subst e
        exact .node (Equiv.refl _) (fun i => ih (ht.2 i) (hu.2 i))

private theorem perfect_fully {r h : ℕ} {t : Tree} (ht : perfectAt r t h) : fully t := by
  induction t generalizing h with
  | leaf => trivial
  | node d s ih =>
    cases h with
    | zero => exact ht.elim
    | succ h =>
      exact ⟨fun i => ih i (ht.2 i), fun i j => perfect_iso (ht.2 i) (ht.2 j)⟩

theorem pure_arity (r : ℕ) (hr : 2 ≤ r) (D : Dissim) (hd : faithful D)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    locality {r} D f ∧ (sound {r} D f ↔ 0 < f 0 + f r / ((r:ℝ)-1)) := by
  have hr₀ : 0 < r := by omega
  have hr' : 0 < (r : ℝ) - 1 := by
    have h : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
    linarith
  have ha : degrees ({r} : Set ℕ) :=
    ⟨⟨r, by simp⟩, fun d h => (Set.mem_singleton_iff.mp h).symm ▸ hr⟩
  let c := f r / ((r : ℝ) - 1)
  have hc : 0 ≤ c := div_nonneg (hf r) hr'.le
  have hprop : ∀ d ∈ ({r} : Set ℕ), f d = ((d : ℝ) - 1) * c := by
    intro d h
    have h' := Set.mem_singleton_iff.mp h
    subst d
    dsimp [c]
    field_simp
  have hsize (t : Tree) (ht : good {r} t) :
      size f t = (leaves t : ℝ) * (f 0 + c) - c := by
    rw [leaf_size_formula _ _ _ hprop _ ht]
    ring
  change locality {r} D f ∧ (sound {r} D f ↔ 0 < f 0 + c)
  refine ⟨(locality_iff _ _ _ ha hd hf).2 ⟨c, hc, hprop⟩, ?_⟩
  constructor
  · intro hs
    by_contra! hslope
    have hf₀ : f 0 = 0 := by linarith [hf 0]
    have hc₀ : c = 0 := by linarith [hf 0]
    have hzero (t : Tree) (ht : good {r} t) : score D f t = 0 := by
      induction t with
      | leaf => rfl
      | node d s ih =>
        have hz (i : Fin d) : size f (s i) = 0 := by simp [hsize _ (ht.2 i), hf₀, hc₀]
        have hd₀ : 0 < d := lt_of_lt_of_le (by decide) (ha.2 d ht.1)
        have hD := (hd.2.2 _ (ofFn_nonempty hd₀ (fun i => size f (s i)))).2
          (identical_ofFn.mpr (fun i j => (hz i).trans (hz j).symm))
        simp only [score, fun i => ih i (ht.2 i), Finset.sum_const_zero, zero_add, hD]
    let i : Fin r := ⟨0, hr₀⟩
    let j : Fin r := ⟨1, by omega⟩
    have hji : j ≠ i := by
      intro h
      exact (by decide : 1 ≠ 0) (congrArg Fin.val h)
    let s : Fin r → Tree := Function.update (fun _ => .leaf) i (uniform r .leaf)
    have hstar : good ({r} : Set ℕ) (uniform r .leaf) := uniform_good (by simp) trivial
    have ht : good {r} (.node r s) := by
      refine ⟨by simp, ?_⟩
      intro k
      by_cases hki : k = i
      · subst k
        simpa [s] using hstar
      · simp [s, Function.update_of_ne hki, good]
    have hfull := (hs (.node r s) ht).1 (hzero _ ht)
    have hchildren : ∀ k l, Iso (s k) (s l) := hfull.2
    have hbad : Iso (uniform r .leaf) .leaf := by
      simpa [s, Function.update_of_ne hji] using hchildren i j
    cases hbad
  · intro hslope t ht
    constructor
    · intro hz
      have hp : ∃ h, perfectAt r t h := by
        induction t with
        | leaf => exact ⟨0, rfl⟩
        | node d s ih =>
          have hnode : d = r := Set.mem_singleton_iff.mp ht.1
          subst d
          let i₀ : Fin r := ⟨0, hr₀⟩
          have hs (i : Fin r) : good {r} (s i) := ht.2 i
          have hnn (i : Fin r) : 0 ≤ score D f (s i) :=
            score_nonnegative ha D hd f _ (hs i)
          have hlist := ofFn_nonempty hr₀ (fun i => size f (s i))
          have hDn := hd.2.1 _ hlist
          have hsum : 0 ≤ ∑ i, score D f (s i) := Finset.sum_nonneg (fun i _ => hnn i)
          simp only [score] at hz
          have hs₀ : ∑ i, score D f (s i) = 0 := by linarith
          have hD₀ : D (List.ofFn fun i => size f (s i)) = 0 := by linarith
          have hchild (i : Fin r) : score D f (s i) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).1 hs₀ i (Finset.mem_univ i)
          have hequal := identical_ofFn.mp ((hd.2.2 _ hlist).1 hD₀)
          obtain ⟨h₀, hh₀⟩ := ih i₀ (hs i₀) (hchild i₀)
          refine ⟨h₀ + 1, rfl, ?_⟩
          intro i
          obtain ⟨h, hh⟩ := ih i (hs i) (hchild i)
          have hleaf : leaves (s i) = leaves (s i₀) := by
            have hEq := hequal i i₀
            rw [hsize _ (hs i), hsize _ (hs i₀)] at hEq
            have hm : (leaves (s i) : ℝ) * (f 0 + c) =
                (leaves (s i₀) : ℝ) * (f 0 + c) := by linarith only [hEq]
            exact_mod_cast (mul_right_cancel₀ hslope.ne' hm)
          have hh' : h = h₀ := Nat.pow_right_injective hr
            ((perfect_leaves hh).symm.trans (hleaf.trans (perfect_leaves hh₀)))
          exact hh' ▸ hh
      exact perfect_fully hp.choose_spec
    · intro htFull
      induction t with
      | leaf => rfl
      | node d s ih =>
        have hd₀ : 0 < d := lt_of_lt_of_le (by decide) (ha.2 d ht.1)
        have hChild (i : Fin d) : score D f (s i) = 0 := ih i (ht.2 i) (htFull.1 i)
        have hsame (i j : Fin d) : size f (s i) = size f (s j) := by
          rw [hsize _ (ht.2 i), hsize _ (ht.2 j), iso_leaves (htFull.2 i j)]
        have hD := (hd.2.2 _ (ofFn_nonempty hd₀ (fun i => size f (s i)))).2
          (identical_ofFn.mpr hsame)
        simp only [score, hChild, Finset.sum_const_zero, zero_add, hD]

private theorem allDegrees_spec : degrees allDegrees :=
  ⟨⟨2, Nat.le_refl 2⟩, fun _ h => h⟩

private theorem leaves_pos {A : Set ℕ} (ha : degrees A) {t : Tree} (ht : good A t) :
    0 < leaves t := by
  induction t with
  | leaf => decide
  | node d s ih =>
    have hd := ha.2 d ht.1
    let i : Fin d := ⟨0, by omega⟩
    exact (ih i (ht.2 i)).trans_le
      (Finset.single_le_sum (fun j _ => Nat.zero_le (leaves (s j))) (Finset.mem_univ i))

private theorem fill_good {A : Set ℕ} {ctx : Context} (hctx : admissible A ctx)
    {t : Tree} (ht : good A t) : good A (fill ctx t) := by
  induction ctx with
  | hole => exact ht
  | wrap d i s inner ih =>
    refine ⟨hctx.1, ?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      simpa [Function.update_self] using ih hctx.2.2
    · simpa [Function.update_of_ne hj] using hctx.2.1 j hj

private theorem child_leaves_lt {A : Set ℕ} (ha : degrees A) {d : ℕ} {s : Fin d → Tree}
    (hd : d ∈ A) (hs : ∀ j, good A (s j)) (i : Fin d) :
    leaves (s i) < leaves (.node d s) := by
  have hd' := ha.2 d hd
  let j : Fin d := ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩
  have hj : j ≠ i := by
    intro h
    have hval := congrArg Fin.val h
    change (if i.val = 0 then 1 else 0) = i.val at hval
    split at hval <;> omega
  have hsingle : leaves (s j) ≤ ∑ k ∈ Finset.univ.erase i, leaves (s k) :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (leaves (s k))) (by simp [hj])
  have hpos := leaves_pos ha (hs j)
  simp only [leaves]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  omega

private theorem fill_leaves_ge {A : Set ℕ} (ha : degrees A) {ctx : Context}
    (hctx : admissible A ctx) {t : Tree} (ht : good A t) :
    leaves t ≤ leaves (fill ctx t) := by
  induction ctx with
  | hole => exact le_rfl
  | wrap d i s inner ih =>
    have hfg := fill_good hctx ht
    have hchildren : ∀ j, good A (Function.update s i (fill inner t) j) := hfg.2
    have hchild := child_leaves_lt ha hctx.1 hchildren i
    exact (ih hctx.2.2).trans (by simpa [fill] using hchild.le)

private theorem fill_leaves_lt {A : Set ℕ} (ha : degrees A) {ctx : Context}
    (hctx : admissible A ctx) (hne : ctx ≠ .hole) {t : Tree} (ht : good A t) :
    leaves t < leaves (fill ctx t) := by
  cases ctx with
  | hole => exact (hne rfl).elim
  | wrap d i s inner =>
    have hfg := fill_good hctx ht
    have hchildren : ∀ j, good A (Function.update s i (fill inner t) j) := hfg.2
    have hchild := child_leaves_lt ha hctx.1 hchildren i
    exact (fill_leaves_ge ha hctx.2.2 ht).trans_lt (by simpa [fill] using hchild)

private theorem good_below {A : Set ℕ} (ha : degrees A) {t : Tree} (ht : good A t)
    {k : ℕ} (hk : leaves t < k) : good {d | d ∈ A ∧ d < k} t := by
  induction t with
  | leaf => trivial
  | node d s ih =>
    have hdeg : d ≤ leaves (.node d s) := by
      calc
        d = ∑ _i : Fin d, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => leaves_pos ha (ht.2 i))
    exact ⟨⟨ht.1, hdeg.trans_lt hk⟩,
      fun i => ih i (ht.2 i) ((child_leaves_lt ha ht.1 ht.2 i).trans hk)⟩

private theorem no_small_violation (D : Dissim) (f : ℕ → ℝ) {k : ℕ}
    (hprop : ∀ d, 2 ≤ d → d < k → f d = ((d:ℝ)-1)*f 2)
    {n : ℕ} (hn : n ≤ k) : ¬ hasViolation D f n := by
  rintro ⟨ctx, t, u, hctx, ht, hu, he, htFill, hne⟩
  apply hne
  by_cases hhole : ctx = .hole
  · simp [hhole, defect, fill]
  have hlt : leaves t < k :=
    (fill_leaves_lt allDegrees_spec hctx hhole ht).trans_le (htFill ▸ hn)
  have hf : ∀ d ∈ {d | d ∈ allDegrees ∧ d < k}, f d = ((d:ℝ)-1)*f 2 :=
    fun d hd => hprop d hd.1 hd.2
  apply defect_eq_zero_of_size
  rw [leaf_size_formula _ _ _ hf _ (good_below allDegrees_spec ht hlt),
    leaf_size_formula _ _ _ hf _ (good_below allDegrees_spec hu (he ▸ hlt)), he]

private theorem firstMismatch_trees (f : ℕ → ℝ) {k : ℕ} (hk : firstMismatch f k) :
    ∃ t u, good allDegrees t ∧ good allDegrees u ∧
      leaves t = k ∧ leaves u = k ∧ size f t ≠ size f u := by
  have hk₂ : 2 ≤ k := by have := hk.1; omega
  have combStats := comb_statistics 2 (k - 1) (by decide) f
  have hc : leaves (comb 2 (k - 1)) = k := by omega
  refine ⟨star k, comb 2 (k - 1), uniform_good hk₂ (by trivial),
    comb_good (k - 1) (show 2 ∈ allDegrees from Nat.le_refl 2), ?_, hc, ?_⟩
  · simp [star, leaves]
  · have hne := hk.2.1
    intro he
    rw [combStats.2, hc] at he
    simp [star, size, nsmul_eq_mul] at he
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at he
    exact hne (by linarith)

private theorem binary_witness (D : Dissim) (f : ℕ → ℝ) (t u v : Tree)
    (ht : good allDegrees t) (hu : good allDegrees u) (hv : good allDegrees v)
    (he : leaves t = leaves u)
    (hD : D [size f u, size f v] ≠ D [size f t, size f v]) :
    hasViolation D f (leaves t + leaves v) := by
  let s : Fin 2 → Tree := fun _ => v
  let ctx : Context := .wrap 2 0 s .hole
  have hctx : admissible allDegrees ctx := ⟨Nat.le_refl 2, fun _ _ => hv, trivial⟩
  refine ⟨ctx, t, u, hctx, ht, hu, he, ?_, ?_⟩
  · simp [ctx, fill, leaves, Fin.sum_univ_two, s]
  · have hlist (a : Tree) :
        List.ofFn (fun j => size f (Function.update s 0 a j)) = [size f a, size f v] := by
      rw [List.ofFn_succ, List.ofFn_succ]
      change [size f (Function.update s 0 a 0), size f (Function.update s 0 a 1)] = _
      simp [s]
    simpa only [ctx, parent_defect, hlist, sub_ne_zero] using hD

set_option linter.unusedVariables false in
theorem first_bounds (D : Dissim) (hd : faithful D) (f : ℕ → ℝ)
    (hf : ∀ d, 0 ≤ f d) (k : ℕ) (hk : firstMismatch f k) :
    (∀ n ≤ k, ¬hasViolation D f n) ∧ hasViolation D f (2*k) := by
  refine ⟨fun n hn => no_small_violation D f hk.2.2 hn, ?_⟩
  obtain ⟨t, u, ht, hu, hn, hm, hne⟩ := firstMismatch_trees f hk
  have hD₀ := (hd.2.2 [size f t, size f t] (by simp)).2 (by simp [identical])
  have hD₁ : D [size f u, size f t] ≠ 0 := by
    intro h
    have hi := (hd.2.2 [size f u, size f t] (by simp)).1 h
    exact hne (hi _ (by simp) _ (by simp))
  have h := binary_witness D f t u t ht hu ht (hn.trans hm.symm)
    (by rwa [hD₀])
  simpa [hn, two_mul] using h

private theorem size_ge_leaves_mul (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (t : Tree) :
    (leaves t : ℝ) * f 0 ≤ size f t := by
  induction t with
  | leaf => simp [leaves, size]
  | node d s ih =>
    simp only [leaves, size, Nat.cast_sum, Finset.sum_mul]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ih i)
    linarith [hf d]

private theorem size_ge_leaf {A : Set ℕ} (ha : degrees A) (f : ℕ → ℝ)
    (hf : ∀ d, 0 ≤ f d) {t : Tree} (ht : good A t) : f 0 ≤ size f t := by
  have h : (1 : ℝ) ≤ (leaves t : ℝ) := by exact_mod_cast leaves_pos ha ht
  calc
    f 0 = 1 * f 0 := (one_mul _).symm
    _ ≤ (leaves t : ℝ) * f 0 := mul_le_mul_of_nonneg_right h (hf 0)
    _ ≤ size f t := size_ge_leaves_mul f hf t

private theorem mdm_pair_ge (x a : ℝ) (hx : a ≤ x) : mdm [x,a] = (x-a)/2 := by
  by_cases h : x ≤ a
  · rw [h.antisymm hx]
    simp [mdm]
  · norm_num [mdm, h, abs_of_nonpos (sub_nonpos.mpr hx)]

private theorem sampleVar_pair (x a : ℝ) : sampleVar [x,a] = (x-a)^2/2 := by
  norm_num [sampleVar, mean]
  ring

theorem first_standard (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (k : ℕ)
    (hk : firstMismatch f k) :
    ∀ D ∈ [mdm,sampleVar,sampleSD], hasViolation D f (k+1) ∧
      ∀ n < k+1, ¬hasViolation D f n := by
  obtain ⟨t, u, ht, hu, hn, hm, hne⟩ := firstMismatch_trees f hk
  have h₁ := size_ge_leaf allDegrees_spec f hf ht
  have h₂ := size_ge_leaf allDegrees_spec f hf hu
  have hmdm : mdm [size f u, f 0] ≠ mdm [size f t, f 0] := by
    rw [mdm_pair_ge _ _ h₁, mdm_pair_ge _ _ h₂]
    intro h
    exact hne (by linarith)
  have hvar : sampleVar [size f u, f 0] ≠ sampleVar [size f t, f 0] := by
    rw [sampleVar_pair, sampleVar_pair]
    intro h
    have hsq : (size f u - f 0) ^ 2 = (size f t - f 0) ^ 2 := by linarith
    rw [pow_two, pow_two, mul_self_inj_of_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)] at hsq
    exact hne (by linarith)
  have hsd : sampleSD [size f u, f 0] ≠ sampleSD [size f t, f 0] := by
    intro h
    apply hvar
    have hnon (x : ℝ) : 0 ≤ sampleVar [x, f 0] := by rw [sampleVar_pair]; positivity
    have hs := congrArg (fun z : ℝ => z * z) h
    change Real.sqrt (sampleVar [size f u, f 0]) * Real.sqrt (sampleVar [size f u, f 0]) =
      Real.sqrt (sampleVar [size f t, f 0]) * Real.sqrt (sampleVar [size f t, f 0]) at hs
    rwa [Real.mul_self_sqrt (hnon _), Real.mul_self_sqrt (hnon _)] at hs
  intro D hD
  have hneD : D [size f u, f 0] ≠ D [size f t, f 0] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with h | h | h <;> subst D <;> assumption
  have h := binary_witness D f t u .leaf ht hu trivial (hn.trans hm.symm) hneD
  exact ⟨by simpa [hn, leaves] using h, fun n hlt => no_small_violation D f hk.2.2 (by omega)⟩

private theorem discrete_faithful : faithful discreteD := by
  refine ⟨?_, fun xs _ => ?_, fun xs _ => ?_⟩
  · intro xs ys hp
    have hs : identical xs ↔ identical ys := by
      constructor
      · intro h x hx y hy
        exact h x (hp.mem_iff.mpr hx) y (hp.mem_iff.mpr hy)
      · intro h x hx y hy
        exact h x (hp.mem_iff.mp hx) y (hp.mem_iff.mp hy)
    simp [discreteD, hs]
  · unfold discreteD
    split <;> norm_num
  · unfold discreteD
    split <;> simp_all

private theorem stepWeight_nonnegative (k d : ℕ) : 0 ≤ stepWeight k d := by
  unfold stepWeight
  split <;> norm_num

private theorem stepWeight_small_size {k : ℕ} {t : Tree}
    (ht : good allDegrees t) (h : leaves t < k) : size (stepWeight k) t = leaves t := by
  have hf : ∀ d ∈ {d | d ∈ allDegrees ∧ d < k},
      stepWeight k d = ((d : ℝ) - 1) * 0 := by
    intro d hd
    have hd₂ : 2 ≤ d := hd.1
    have hdk : d < k := hd.2
    have hd₀ : d ≠ 0 := by omega
    simp [stepWeight, hd₀, hdk.ne]
  rw [leaf_size_formula _ _ _ hf _ (good_below allDegrees_spec ht h)]
  simp [stepWeight]

private theorem stepWeight_large_size {k : ℕ} {t : Tree}
    (h : k ≤ leaves t) : (k : ℝ) ≤ size (stepWeight k) t := by
  have hsize := size_ge_leaves_mul _ (stepWeight_nonnegative k) t
  simp [stepWeight] at hsize
  exact (by exact_mod_cast h : (k : ℝ) ≤ (leaves t : ℝ)).trans hsize

private theorem leaves_fill_eq {ctx : Context} {t u : Tree} (he : leaves t = leaves u) :
    leaves (fill ctx t) = leaves (fill ctx u) := by
  induction ctx with
  | hole => exact he
  | wrap d i s inner ih =>
    simp only [fill, leaves]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      simpa using ih
    · simp [Function.update_of_ne h]

private theorem discrete_below_twice (k : ℕ) (ctx : Context) (t u : Tree)
    (hctx : admissible allDegrees ctx) (ht : good allDegrees t)
    (he : leaves t = leaves u) (hk : k ≤ leaves t) (hbound : leaves (fill ctx t) < 2*k) :
    defect discreteD (stepWeight k) ctx t u = 0 := by
  induction ctx with
  | hole => simp [defect, fill]
  | wrap d i s inner ih =>
    let t' := fill inner t
    let u' := fill inner u
    let st := Function.update s i t'
    let su := Function.update s i u'
    have hd : 2 ≤ d := hctx.1
    have hit : k ≤ leaves t' := hk.trans (fill_leaves_ge allDegrees_spec hctx.2.2 ht)
    have hiu : k ≤ leaves u' := (leaves_fill_eq (ctx := inner) he) ▸ hit
    have hinner : leaves t' < 2*k := by
      have hfill : good allDegrees (.node d st) := fill_good hctx ht
      have hlt := child_leaves_lt allDegrees_spec hctx.1 hfill.2 i
      exact (by simpa [st] using hlt : leaves t' < leaves (.node d st)).trans hbound
    let j : Fin d := ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩
    have hj : j ≠ i := by
      intro h
      have hval := congrArg Fin.val h
      change (if i.val = 0 then 1 else 0) = i.val at hval
      split at hval <;> omega
    have hsingle : leaves (st j) ≤ ∑ a ∈ Finset.univ.erase i, leaves (st a) :=
      Finset.single_le_sum (fun a _ => Nat.zero_le (leaves (st a))) (by simp [hj])
    have htot : leaves (.node d st) = (∑ a ∈ Finset.univ.erase i, leaves (st a)) + leaves t' := by
      simp only [leaves]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp [st]
    have hambient : leaves (.node d st) < 2*k := hbound
    have hsmall : leaves (s j) < k := by
      have hstj : st j = s j := Function.update_of_ne hj ..
      rw [hstj] at hsingle
      omega
    have hsize := stepWeight_small_size (hctx.2.1 j hj) hsmall
    have hsmall' : (leaves (s j) : ℝ) < k := by exact_mod_cast hsmall
    have hunequal (branch : Tree) (hbranch : k ≤ leaves branch) :
        ¬ identical (List.ofFn fun a => size (stepWeight k) (Function.update s i branch a)) := by
      intro h
      have hsizeEq := identical_ofFn.mp h i j
      simp only [Function.update_self, Function.update_of_ne hj] at hsizeEq
      exact (not_le_of_gt (hsize ▸ hsmall')) (hsizeEq ▸ stepWeight_large_size hbranch)
    have hroot : defect discreteD (stepWeight k) (.wrap d i s .hole) t' u' = 0 := by
      rw [parent_defect]
      simp [discreteD, hunequal t' hit, hunequal u' hiu]
    rw [defect_wrap, ih hctx.2.2 hinner, hroot, add_zero]

theorem first_discrete (k : ℕ) (hk : 3 ≤ k) :
    hasViolation discreteD (stepWeight k) (2*k) ∧
      ∀ n < 2*k, ¬hasViolation discreteD (stepWeight k) n := by
  have h2k : 2 ≠ k := by omega
  have h2 : stepWeight k 2 = 0 := by simp [stepWeight, h2k]
  have hmiss : firstMismatch (stepWeight k) k := by
    refine ⟨hk, ?_, ?_⟩
    · rw [h2, mul_zero]
      simp [stepWeight]
    intro d hd hdk
    have hd₀ : d ≠ 0 := by omega
    rw [h2, mul_zero]
    simp [stepWeight, hd₀, hdk.ne]
  refine ⟨(first_bounds _ discrete_faithful _ (stepWeight_nonnegative k) _ hmiss).2, ?_⟩
  intro n hn
  rintro ⟨ctx, t, u, hctx, ht, hu, he, hfill, hcontra⟩
  apply hcontra
  by_cases h : leaves t < k
  · apply defect_eq_zero_of_size
    rw [stepWeight_small_size ht h, stepWeight_small_size hu (he ▸ h), he]
  · exact discrete_below_twice k ctx t u hctx ht he (by omega) (hfill ▸ hn)

private theorem sum_map_update {α R : Type*} [AddCommGroup R] {d : ℕ}
    (g : α → R) (x : Fin d → α) (i : Fin d) (v : α) :
    (∑ j, g (Function.update x i v j)) = (∑ j, g (x j)) + (g v - g (x i)) := by
  have hs : (∑ j ∈ Finset.univ.erase i, g (Function.update x i v j)) =
      ∑ j ∈ Finset.univ.erase i, g (x j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [← Finset.sum_erase_add _ (fun j => g (Function.update x i v j)) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => g (x j)) (Finset.mem_univ i), hs, Function.update_self]
  abel

private theorem sampleVar_expanded {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    sampleVar (List.ofFn x) =
      ((∑ i, (x i)^2) - (∑ i, x i)^2 / (d:ℝ)) / ((d:ℝ)-1) := by
  simp only [sampleVar, mean, List.length_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  congr 1
  set total : ℝ := ∑ i, x i
  have h (i : Fin d) : (x i - total / d)^2 =
      (x i)^2 - x i * (2 * (total / d)) + (total / d)^2 := by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem variance_update (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (i : Fin d) (δ : ℝ) :
    sampleVar (List.ofFn (Function.update x i (x i+δ))) - sampleVar (List.ofFn x) =
    (2*δ*(x i - mean (List.ofFn x)))/((d:ℝ)-1) + δ^2/d := by
  have hd₀ : 0 < d := by omega
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdR' : (d : ℝ) - 1 ≠ 0 := by linarith
  have hsum := sum_map_update id x i (x i + δ)
  have hsq := sum_map_update (fun y : ℝ => y ^ 2) x i (x i + δ)
  simp only [id_eq, add_sub_cancel_left] at hsum
  rw [sampleVar_expanded hd₀, sampleVar_expanded hd₀, hsum, hsq]
  simp only [mean, List.length_ofFn, List.sum_ofFn]
  field_simp
  ring

private def deviationSum (xs : List ℝ) (c : ℝ) : ℝ := (xs.map fun x => |x - c|).sum

private def medianOf (xs : List ℝ) : ℝ :=
  ((xs.mergeSort (fun a b => decide (a ≤ b)))[xs.length / 2]?).getD 0

private theorem deviation_append (xs ys : List ℝ) (c : ℝ) :
    deviationSum (xs ++ ys) c = deviationSum xs c + deviationSum ys c := by
  simp [deviationSum]

private theorem deviation_le_add (xs : List ℝ) (a b : ℝ) :
    deviationSum xs a ≤ deviationSum xs b + (xs.length : ℝ) * |b - a| := by
  induction xs with
  | nil => simp [deviationSum]
  | cons x xs ih =>
    have h := abs_sub_le x b a
    simp only [deviationSum, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at *
    linarith

private theorem deviation_left_shift (xs : List ℝ) (a b : ℝ) (hab : a ≤ b)
    (hx : ∀ x ∈ xs, x ≤ a) :
    deviationSum xs b = deviationSum xs a + (xs.length : ℝ) * (b - a) := by
  induction xs with
  | nil => simp [deviationSum]
  | cons x xs ih =>
    have hxa := hx x (by simp)
    have hb := ih (fun y hy => hx y (by simp [hy]))
    simp only [deviationSum, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    rw [abs_of_nonpos (sub_nonpos.mpr hxa), abs_of_nonpos (sub_nonpos.mpr (hxa.trans hab))]
    unfold deviationSum at hb
    linarith

private theorem deviation_right_shift (xs : List ℝ) (a b : ℝ) (hab : a ≤ b)
    (hx : ∀ x ∈ xs, b ≤ x) :
    deviationSum xs a = deviationSum xs b + (xs.length : ℝ) * (b - a) := by
  induction xs with
  | nil => simp [deviationSum]
  | cons x xs ih =>
    have hbx := hx x (by simp)
    have hb := ih (fun y hy => hx y (by simp [hy]))
    simp only [deviationSum, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    rw [abs_of_nonneg (sub_nonneg.mpr hbx), abs_of_nonneg (sub_nonneg.mpr (hab.trans hbx))]
    unfold deviationSum at hb
    linarith

private theorem median_minimizes (xs : List ℝ) (hne : xs ≠ []) (c : ℝ) :
    deviationSum xs (medianOf xs) ≤ deviationSum xs c := by
  let s := xs.mergeSort (fun x y => decide (x ≤ y))
  let k := xs.length / 2
  have hperm : s.Perm xs := List.mergeSort_perm _ _
  have hlen : s.length = xs.length := hperm.length_eq
  have hxlen : 0 < xs.length := List.length_pos_of_ne_nil hne
  have hk : k < s.length := by dsimp [k]; omega
  let m := s[k]'hk
  have hm : medianOf xs = m := by
    change (s[k]?).getD 0 = m
    rw [List.getElem?_eq_getElem hk]
    rfl
  have hval (a : ℝ) : deviationSum s a = deviationSum xs a :=
    (hperm.map (fun x => |x - a|)).sum_eq
  have hsort : s.Pairwise (fun x y : ℝ => x ≤ y) := List.pairwise_mergeSort' (· ≤ ·) xs
  have horder (i j : ℕ) (hi : i < s.length) (hj : j < s.length) (hij : i ≤ j) :
      s[i] ≤ s[j] := by
    rcases lt_or_eq_of_le hij with h | rfl
    · exact List.pairwise_iff_getElem.mp hsort i j hi hj h
    · rfl
  rw [hm, ← hval m, ← hval c]
  rcases le_total c m with hcm | hmc
  · let left := s.take k
    let right := s.drop k
    have hboth : left ++ right = s := List.take_append_drop _ _
    have hr : ∀ x ∈ right, m ≤ x := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_drop]
      exact horder k (k+j) hk _ (Nat.le_add_right _ _)
    have hcounts : left.length ≤ right.length := by
      simp only [left, right, List.length_take, List.length_drop, Nat.min_eq_left hk.le]
      dsimp [k]
      omega
    have hcounts' : (left.length : ℝ) ≤ right.length := by exact_mod_cast hcounts
    have hn := mul_nonneg (sub_nonneg.mpr hcounts') (sub_nonneg.mpr hcm)
    have hshift := deviation_right_shift right c m hcm hr
    have herror := deviation_le_add left m c
    rw [abs_sub_comm c m, abs_of_nonneg (sub_nonneg.mpr hcm)] at herror
    rw [← hboth, deviation_append, deviation_append]
    nlinarith only [hn, hshift, herror]
  · let left := s.take (k + 1)
    let right := s.drop (k + 1)
    have hboth : left ++ right = s := List.take_append_drop _ _
    have hl : ∀ x ∈ left, x ≤ m := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_take]
      have hj' : j ≤ k := by
        simp only [left, List.length_take] at hj
        omega
      exact horder j k _ hk hj'
    have hcounts : right.length ≤ left.length := by
      simp only [left, right, List.length_take, List.length_drop, Nat.min_eq_left hk]
      dsimp [k]
      omega
    have hcounts' : (right.length : ℝ) ≤ left.length := by exact_mod_cast hcounts
    have hn := mul_nonneg (sub_nonneg.mpr hcounts') (sub_nonneg.mpr hmc)
    have hshift := deviation_left_shift left m c hmc hl
    have herror := deviation_le_add right m c
    rw [abs_of_nonneg (sub_nonneg.mpr hmc)] at herror
    rw [← hboth, deviation_append, deviation_append]
    nlinarith only [hn, hshift, herror]

private theorem mdm_lipschitz (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (i : Fin d) (δ : ℝ) :
    |mdm (List.ofFn (Function.update x i (x i + δ))) - mdm (List.ofFn x)| ≤ |δ| / d := by
  have hd₀ : 0 < d := by omega
  let y := Function.update x i (x i + δ)
  let a := List.ofFn x
  let b := List.ofFn y
  have hden : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hlenA : a.length = d := List.length_ofFn
  have hlenB : b.length = d := List.length_ofFn
  have hupdate (c : ℝ) : deviationSum b c =
      deviationSum a c + (|x i + δ - c| - |x i - c|) := by
    simp only [deviationSum, a, b, y, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    exact sum_map_update (fun z => |z-c|) x i (x i + δ)
  have hdif (c : ℝ) : deviationSum b c ≤ deviationSum a c + |δ| ∧
      deviationSum a c ≤ deviationSum b c + |δ| := by
    have h₁ : |x i + δ - c| ≤ |x i - c| + |δ| := by
      rw [show x i + δ - c = (x i - c) + δ by ring]
      exact abs_add_le _ _
    have h₂ : |x i - c| ≤ |x i + δ - c| + |δ| := by
      calc
        |x i - c| = |(x i + δ - c) + (-δ)| := by ring_nf
        _ ≤ |x i + δ - c| + |δ| := by simpa using abs_add_le (x i + δ - c) (-δ)
    rw [hupdate c]
    exact ⟨by linarith, by linarith⟩
  have hmdmA : mdm a = deviationSum a (medianOf a) / d := by
    rw [← hlenA]
    rfl
  have hmdmB : mdm b = deviationSum b (medianOf b) / d := by
    rw [← hlenB]
    rfl
  have hab : mdm a ≤ mdm b + |δ| / d := by
    have h := (median_minimizes a (ofFn_nonempty hd₀ x) (medianOf b)).trans (hdif _).2
    simpa only [add_div, ← hmdmA, ← hmdmB] using div_le_div_of_nonneg_right h hden
  have hba : mdm b ≤ mdm a + |δ| / d := by
    have h := (median_minimizes b (ofFn_nonempty hd₀ y) (medianOf a)).trans (hdif _).1
    simpa only [add_div, ← hmdmA, ← hmdmB] using div_le_div_of_nonneg_right h hden
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def centered {d : ℕ} (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => x j - mean (List.ofFn x))

private theorem sampleSD_centered {d : ℕ} (x : Fin d → ℝ) :
    sampleSD (List.ofFn x) = ‖centered x‖ / Real.sqrt ((d : ℝ) - 1) := by
  simp only [sampleSD, sampleVar, List.length_ofFn, List.map_ofFn, List.sum_ofFn,
    Function.comp_def]
  rw [← show ‖centered x‖ ^ 2 = ∑ j, (x j - mean (List.ofFn x)) ^ 2 from
    EuclideanSpace.real_norm_sq_eq (centered x)]
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem sampleSD_lipschitz (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ)
    (i : Fin d) (δ : ℝ) :
    |sampleSD (List.ofFn (Function.update x i (x i + δ))) - sampleSD (List.ofFn x)| ≤
      |δ| / Real.sqrt d := by
  let y := Function.update x i (x i + δ)
  have hd₀ : 0 < d := by omega
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : 0 < (d : ℝ) - 1 := by linarith
  have hmean : mean (List.ofFn y) = mean (List.ofFn x) + δ / d := by
    have hsum := sum_map_update id x i (x i + δ)
    simp only [id_eq, add_sub_cancel_left] at hsum
    simp only [y, mean, List.length_ofFn, List.sum_ofFn, hsum, add_div]
  have hcomponent (j : Fin d) :
      (centered y - centered x) j = if j = i then δ - δ / d else -(δ / d) := by
    change (y j - mean (List.ofFn y)) - (x j - mean (List.ofFn x)) = _
    rw [hmean]
    by_cases hji : j = i
    · subst j
      simp only [y, Function.update_self, ite_true]
      ring
    · simp only [y, Function.update_of_ne hji, ite_eq_right hji]
      ring
  have hsq : ‖centered y - centered x‖ ^ 2 = δ^2 * ((d:ℝ)-1) / d := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hcomponent, apply_ite (fun z : ℝ => z ^ 2), sum_one_exception, nsmul_eq_mul,
      Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    field_simp
    ring
  have he : ‖centered y - centered x‖ = |δ| * Real.sqrt ((d : ℝ) - 1) / Real.sqrt d := by
    calc
      _ = Real.sqrt (‖centered y - centered x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = _ := by
        rw [hsq, Real.sqrt_div (mul_nonneg (sq_nonneg _) hnR.le), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq_eq_abs]
  change |sampleSD (List.ofFn y) - sampleSD (List.ofFn x)| ≤ _
  rw [sampleSD_centered, sampleSD_centered, ← sub_div, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_div_of_nonneg_right (abs_norm_sub_norm_le (centered y) (centered x))
    (Real.sqrt_nonneg _)).trans_eq
  rw [he]
  have hden : Real.sqrt ((d : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.2 hnR).ne'
  field_simp

theorem lipschitz_update (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (i : Fin d) (δ : ℝ) :
    let a := List.ofFn x
    let b := List.ofFn (Function.update x i (x i+δ))
    |mdm b-mdm a| ≤ |δ|/d ∧ |sampleSD b-sampleSD a| ≤ |δ|/Real.sqrt d := by
  exact ⟨mdm_lipschitz d hd x i δ, sampleSD_lipschitz d hd x i δ⟩

private theorem ofFn_first_exception {α : Type*} {r : ℕ} (i : Fin r) (hi : i.val = 0)
    (z a : α) :
    List.ofFn (fun j => if j = i then z else a) = z :: List.replicate (r - 1) a := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    have hi' : i = 0 := Fin.ext hi
    subst i
    simp [List.ofFn_succ]

private theorem mdm_first_exception (d : ℕ) (hd : 2 ≤ d) (a z : ℝ) (hz : a ≤ z) :
    mdm (z :: List.replicate (d - 1) a) = (z - a) / d := by
  by_cases h₂ : d = 2
  · subst d
    simpa using mdm_pair_ge z a hz
  let l := List.replicate (d - 1) a
  let s := l ++ [z]
  have hs : s.Pairwise (fun x y : ℝ => x ≤ y) := by
    simp [s, l, List.pairwise_append, hz]
  have hperm : ((z :: l).mergeSort (fun x y => decide (x ≤ y))).Perm s :=
    (List.mergeSort_perm _ _).trans (List.perm_append_singleton z l).symm
  have hsorted : (z :: l).mergeSort (fun x y => decide (x ≤ y)) = s := by
    exact hperm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_mergeSort' (· ≤ ·) (z :: l)) hs
  have hlength : (z :: l).length = d := by
    simp only [l, List.length_cons, List.length_replicate]
    omega
  have hi : d / 2 < l.length := by
    simp only [l, List.length_replicate]
    omega
  have hm : s[d / 2]? = some a := by
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    simp [l]
  change ((z :: l).map (fun x => |x -
    ((((z :: l).mergeSort (fun x y => decide (x ≤ y)))[(z :: l).length / 2]?).getD 0)|)).sum /
      ((z :: l).length : ℝ) = _
  simp [hlength, hsorted, hm, l, abs_of_nonneg (sub_nonneg.mpr hz)]

private theorem single_exception_tolls (r : ℕ) (hr : 2 ≤ r) (i : Fin r) (hi : i.val = 0)
    (a z : ℝ) (hz : a ≤ z) :
    let xs := List.ofFn (fun j => if j = i then z else a)
    mdm xs = (z - a) / r ∧ sampleSD xs = (z - a) / Real.sqrt r ∧
      sampleVar xs = (z - a)^2 / r := by
  dsimp only
  have hvar : sampleVar (List.ofFn (fun j => if j = i then z else a)) = (z - a)^2 / r := by
    have hr₀ : 0 < r := by omega
    have hr' : (r : ℝ) ≠ 0 := by positivity
    have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hr₁ : (r : ℝ) - 1 ≠ 0 := by linarith
    rw [sampleVar_expanded hr₀]
    simp_rw [apply_ite (fun x : ℝ => x ^ 2), sum_one_exception, nsmul_eq_mul,
      Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
    field_simp
    ring
  refine ⟨?_, ?_, hvar⟩
  · rw [ofFn_first_exception i hi]
    exact mdm_first_exception r hr a z hz
  · rw [sampleSD, hvar, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hz)]

private theorem size_update_leaf (r : ℕ) (i : Fin r) (f : ℕ → ℝ) (t : Tree) :
    (fun j => size f (Function.update (fun _ => Tree.leaf) i t j)) =
      fun j => if j = i then size f t else f 0 := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj, size]

private theorem size_fill_path (r h : ℕ) (hr : 0 < r) (f : ℕ → ℝ) (t : Tree) :
    size f (fill (path r hr h) t) =
      size f t + h * (f r + ((r : ℝ) - 1) * f 0) := by
  induction h with
  | zero => simp [path, fill]
  | succ h ih =>
    simp only [path, fill, size, size_update_leaf, sum_one_exception, nsmul_eq_mul,
      Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_succ]
    rw [ih]
    ring

theorem path_formula (r h : ℕ) (hr : 2 ≤ r) (f : ℕ → ℝ) (t u : Tree)
    (hx : f 0 ≤ size f t) (hδ : size f t ≤ size f u)
    (hα : 0 ≤ f r + ((r:ℝ)-1)*f 0) :
    let δ := size f u - size f t
    let α := f r + ((r:ℝ)-1)*f 0
    let ctx := path r (Nat.zero_lt_of_lt (show 1 < r from hr)) h
    defect mdm f ctx t u = h*δ/r ∧
      defect sampleSD f ctx t u = h*δ/Real.sqrt r ∧
      defect sampleVar f ctx t u =
        (h*(2*δ*(size f t-f 0)+δ^2)+α*δ*h*((h:ℝ)-1))/r := by
  dsimp only
  have hr₀ : 0 < r := by omega
  induction h with
  | zero => simp [path, defect, fill]
  | succ h ih =>
    let i : Fin r := ⟨0, hr₀⟩
    let ctx : Context := path r hr₀ h
    let α := f r + ((r : ℝ) - 1) * f 0
    have ht := size_fill_path r h hr₀ f t
    have hu := size_fill_path r h hr₀ f u
    have hgrowth : 0 ≤ (h : ℝ) * α := mul_nonneg (Nat.cast_nonneg _) hα
    have ht' : f 0 ≤ size f (fill ctx t) := by
      change f 0 ≤ size f (fill (path r hr₀ h) t)
      rw [ht]
      linarith
    have hu' : f 0 ≤ size f (fill ctx u) := by
      change f 0 ≤ size f (fill (path r hr₀ h) u)
      rw [hu]
      linarith
    have ⟨htm, hts, htv⟩ := single_exception_tolls r hr i rfl _ _ ht'
    have ⟨hum, hus, huv⟩ := single_exception_tolls r hr i rfl _ _ hu'
    have hstep (D : Dissim) :
        defect D f (path r hr₀ (h + 1)) t u = defect D f ctx t u +
          (D (List.ofFn fun j => if j = i then size f (fill ctx u) else f 0) -
            D (List.ofFn fun j => if j = i then size f (fill ctx t) else f 0)) := by
      rw [path, defect_wrap, parent_defect, size_update_leaf, size_update_leaf]
    obtain ⟨ihm, ihs, ihv⟩ := ih
    change defect mdm f (path r hr₀ (h + 1)) t u = _ ∧
      defect sampleSD f (path r hr₀ (h + 1)) t u = _ ∧
      defect sampleVar f (path r hr₀ (h + 1)) t u = _
    have ht'' : size f (fill ctx t) = size f t + h * α := ht
    have hu'' : size f (fill ctx u) = size f u + h * α := hu
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep, htm, hum, ihm, ht'', hu'', Nat.cast_succ]
      ring
    · rw [hstep, hts, hus, ihs, ht'', hu'', Nat.cast_succ]
      ring
    · rw [hstep, htv, huv, ihv, ht'', hu'', Nat.cast_succ]
      dsimp only [α]
      ring

private theorem size_fill_delta (f : ℕ → ℝ) (ctx : Context) (t u : Tree) :
    size f (fill ctx u) - size f (fill ctx t) = size f u - size f t := by
  induction ctx with
  | hole => rfl
  | wrap d i s inner ih =>
    simp only [fill, size]
    rw [sum_map_update (size f) s i (fill inner u), sum_map_update (size f) s i (fill inner t)]
    linarith only [ih]

private theorem size_upper {A : Set ℕ} (ha : degrees A) (f : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (h0 : f 0 ≤ M) (hweights : ∀ d ∈ A, f d ≤ M)
    (t : Tree) (ht : good A t) :
    size f t ≤ M * (2 * (leaves t : ℝ) - 1) := by
  induction t with
  | leaf => norm_num [size, leaves, h0]
  | node d s ih =>
    have hd : (2 : ℝ) ≤ d := by exact_mod_cast ha.2 d ht.1
    unfold size
    calc
      _ ≤ M + ∑ i, M * (2 * (leaves (s i) : ℝ) - 1) :=
        add_le_add (hweights d ht.1) (Finset.sum_le_sum (fun i _ => ih i (ht.2 i)))
      _ = M * (2 * (leaves (.node d s) : ℝ) + 1 - d) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [leaves, Nat.cast_sum, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hM

private theorem ancestor_toll_bounds (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ)
    (i : Fin d) (δ B : ℝ) (hB : ∀ j, 0 ≤ x j ∧ x j ≤ B) :
    let xs := List.ofFn x
    let ys := List.ofFn (Function.update x i (x i + δ))
    |mdm ys - mdm xs| ≤ |δ| ∧ |sampleSD ys - sampleSD xs| ≤ |δ| ∧
      |sampleVar ys - sampleVar xs| ≤ 2 * |δ| * B + δ^2 := by
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d : ℝ) := by linarith
  have hd₁ : (1 : ℝ) ≤ d := by linarith
  have hk₁ : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hs₁ : (1 : ℝ) ≤ Real.sqrt d := by
    simpa using Real.sqrt_le_sqrt hd₁
  have h := lipschitz_update d hd x i δ
  refine ⟨h.1.trans (div_le_self (abs_nonneg _) hd₁), h.2.trans (div_le_self (abs_nonneg _) hs₁), ?_⟩
  have hμ : 0 ≤ mean (List.ofFn x) ∧ mean (List.ofFn x) ≤ B := by
    simp only [mean, List.length_ofFn, List.sum_ofFn]
    refine ⟨div_nonneg (Finset.sum_nonneg (fun j _ => (hB j).1)) hd₀.le, ?_⟩
    apply (div_le_iff₀ hd₀).2
    calc
      _ ≤ ∑ _j : Fin d, B := Finset.sum_le_sum (fun j _ => (hB j).2)
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hdist : |x i - mean (List.ofFn x)| ≤ B :=
    abs_le.mpr ⟨by linarith [(hB i).1, hμ.2], by linarith [(hB i).2, hμ.1]⟩
  let a := 2 * δ * (x i - mean (List.ofFn x))
  rw [variance_update d hd x i δ]
  change |a / ((d : ℝ) - 1) + δ^2 / (d : ℝ)| ≤ _
  have h₁ : |a / ((d : ℝ) - 1)| ≤ 2 * |δ| * B := by
    rw [abs_div, abs_of_nonneg (by linarith : 0 ≤ (d : ℝ) - 1)]
    apply (div_le_self (abs_nonneg _) hk₁).trans
    rw [show |a| = 2 * |δ| * |x i - mean (List.ofFn x)| by simp [a, abs_mul]]
    exact mul_le_mul_of_nonneg_left hdist (mul_nonneg (by norm_num) (abs_nonneg _))
  have h₂ : |δ^2 / (d : ℝ)| ≤ δ^2 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hd₀.le)]
    exact div_le_self (sq_nonneg _) hd₁
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

private def contextDepth : Context → ℕ
  | .hole => 0
  | .wrap _ _ _ inner => contextDepth inner + 1

private theorem context_inner_leaves_lt {A : Set ℕ} (ha : degrees A) {d : ℕ}
    {i : Fin d} {s : Fin d → Tree} {ctx : Context}
    (hc : admissible A (.wrap d i s ctx)) {t : Tree} (ht : good A t) :
    leaves (fill ctx t) < leaves (fill (.wrap d i s ctx) t) := by
  have hgood := fill_good hc ht
  have h := child_leaves_lt ha hc.1 hgood.2 i
  simpa [fill] using h

private theorem context_depth_bound {A : Set ℕ} (ha : degrees A) (ctx : Context)
    (hc : admissible A ctx) {t : Tree} (ht : good A t) :
    contextDepth ctx ≤ leaves (fill ctx t) := by
  induction ctx with
  | hole => exact Nat.zero_le _
  | wrap d i s inner ih =>
    have hinner := context_inner_leaves_lt ha hc ht
    have hid := ih hc.2.2
    change contextDepth inner + 1 ≤ _
    omega

private theorem context_toll_bounds {A : Set ℕ} (ha : degrees A) (f : ℕ → ℝ)
    (hf : ∀ d, 0 ≤ f d) (M : ℝ) (hM : 0 ≤ M) (h0 : f 0 ≤ M)
    (hweights : ∀ d ∈ A, f d ≤ M) (t u : Tree) (ht : good A t) (n : ℕ)
    (ctx : Context) (hc : admissible A ctx) (hn : leaves (fill ctx t) ≤ n) :
    let δ := size f u - size f t
    |defect mdm f ctx t u| ≤ |δ| * contextDepth ctx ∧
    |defect sampleSD f ctx t u| ≤ |δ| * contextDepth ctx ∧
    |defect sampleVar f ctx t u| ≤
      (2 * |δ| * (2 * M * n) + δ^2) * contextDepth ctx := by
  dsimp only
  let δ := size f u - size f t
  induction ctx with
  | hole => simp [defect, fill, contextDepth]
  | wrap d i s inner ih =>
    let t' := fill inner t
    let u' := fill inner u
    let x : Fin d → ℝ := fun j => size f (Function.update s i t' j)
    let y : Fin d → ℝ := fun j => size f (Function.update s i u' j)
    have hg := fill_good hc ht
    have hgc (j : Fin d) : good A (Function.update s i t' j) := hg.2 j
    have hvec : y = Function.update x i (x i + δ) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [y, x, Function.update_self]
        have hδ : size f u' - size f t' = δ := size_fill_delta f inner t u
        linarith only [hδ]
      · simp [y, x, Function.update_of_ne hj]
    have hB (j : Fin d) : 0 ≤ x j ∧ x j ≤ 2 * M * n := by
      have hchild :=
        child_leaves_lt ha hc.1 hgc j
      have hle : leaves (Function.update s i t' j) ≤ n := hchild.le.trans hn
      have hle' : (leaves (Function.update s i t' j) : ℝ) ≤ n := by exact_mod_cast hle
      have hnon := (mul_nonneg (Nat.cast_nonneg (leaves (Function.update s i t' j))) (hf 0)).trans
        (size_ge_leaves_mul f hf (Function.update s i t' j))
      refine ⟨hnon, (size_upper ha f M hM h0 hweights _ (hgc j)).trans ?_⟩
      calc
        _ ≤ M * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hM
        _ = _ := by ring
    have hsmall := context_inner_leaves_lt ha hc ht
    obtain ⟨im, is, iv⟩ := ih hc.2.2 (hsmall.le.trans hn)
    obtain ⟨cm, cs, cv⟩ := ancestor_toll_bounds d (ha.2 d hc.1) x i δ (2 * M * n) hB
    have hdef (D : Dissim) :
        defect D f (.wrap d i s inner) t u =
          defect D f inner t u + (D (List.ofFn y) - D (List.ofFn x)) := by
      rw [defect_wrap, parent_defect]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdef, hvec]
      apply (abs_add_le _ _).trans
      simpa only [contextDepth, Nat.cast_succ, mul_add, mul_one] using add_le_add im cm
    · rw [hdef, hvec]
      apply (abs_add_le _ _).trans
      simpa only [contextDepth, Nat.cast_succ, mul_add, mul_one] using add_le_add is cs
    · rw [hdef, hvec]
      apply (abs_add_le _ _).trans
      simpa only [contextDepth, Nat.cast_succ, mul_add, mul_one] using add_le_add iv cv

set_option linter.unusedVariables false in
theorem growth_upper (A : Set ℕ) (ha : degrees A) (haFin : A.Finite)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (t u : Tree)
    (ht : good A t) (hu : good A u) (he : leaves t = leaves u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      (∀ x ∈ properDefects A mdm f t u n, x ≤ K*n) ∧
      (∀ x ∈ properDefects A sampleSD f t u n, x ≤ K*n) ∧
      (∀ x ∈ properDefects A sampleVar f t u n, x ≤ K*(n:ℝ)^2) := by
  let s := haFin.toFinset
  let M := f 0 + ∑ d ∈ s, f d
  let δ := size f u - size f t
  let K := |δ| + (2 * |δ| * (2 * M) + δ^2)
  have hsum : 0 ≤ ∑ d ∈ s, f d := Finset.sum_nonneg (fun d _ => hf d)
  have hM : 0 ≤ M := add_nonneg (hf 0) hsum
  have h0 : f 0 ≤ M := by dsimp [M]; linarith
  have hweights (d : ℕ) (hd : d ∈ A) : f d ≤ M := by
    have hd' : d ∈ s := haFin.mem_toFinset.mpr hd
    have h := Finset.single_le_sum (f := f) (fun e _ => hf e) hd'
    dsimp [M]
    linarith only [h, hf 0]
  have hKn : 0 ≤ 2 * |δ| * (2 * M) + δ^2 := by positivity
  have hK : 0 ≤ K := add_nonneg (abs_nonneg _) hKn
  have hK₁ : |δ| ≤ K := by dsimp [K]; linarith only [hKn]
  have hK₂ : 2 * |δ| * (2 * M) + δ^2 ≤ K := by dsimp [K]; linarith only [abs_nonneg δ]
  refine ⟨K, hK, fun n => ?_⟩
  have hbound (ctx : Context) (hc : admissible A ctx) (hn : leaves (fill ctx t) ≤ n) :
      |defect mdm f ctx t u| ≤ K*n ∧ |defect sampleSD f ctx t u| ≤ K*n ∧
        |defect sampleVar f ctx t u| ≤ K*(n:ℝ)^2 := by
    have hdepth : (contextDepth ctx : ℝ) ≤ n := by
      exact_mod_cast (context_depth_bound ha ctx hc ht).trans hn
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hn₁ : (1 : ℝ) ≤ n := by
      exact_mod_cast (leaves_pos ha (fill_good hc ht)).trans_le hn
    have hd₀ : 0 ≤ (contextDepth ctx : ℝ) := Nat.cast_nonneg _
    obtain ⟨hm, hs, hv⟩ := context_toll_bounds ha f hf M hM h0 hweights t u ht n ctx hc hn
    have hlin : |δ| * contextDepth ctx ≤ K*n := mul_le_mul hK₁ hdepth hd₀ hK
    refine ⟨hm.trans hlin, hs.trans hlin, hv.trans ?_⟩
    have hcoef : 0 ≤ 2 * |δ| * (2 * M * n) + δ^2 := by positivity
    have hN : (n : ℝ) ≤ (n : ℝ)^2 := by
      exact (by simpa [pow_two] using (mul_le_mul_of_nonneg_left hn₁ hn₀))
    have hsquare := mul_le_mul_of_nonneg_left hN (sq_nonneg δ)
    calc
      _ ≤ (2 * |δ| * (2 * M * n) + δ^2) * n :=
        mul_le_mul_of_nonneg_left hdepth hcoef
      _ ≤ (2 * |δ| * (2 * M) + δ^2) * (n:ℝ)^2 := by nlinarith only [hsquare]
      _ ≤ K * (n:ℝ)^2 := mul_le_mul_of_nonneg_right hK₂ (sq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨ctx, hc, hn, rfl⟩
    exact (hbound ctx hc hn).1
  · rintro x ⟨ctx, hc, hn, rfl⟩
    exact (hbound ctx hc hn).2.1
  · rintro x ⟨ctx, hc, hn, rfl⟩
    exact (hbound ctx hc hn).2.2

end CollessLocal
