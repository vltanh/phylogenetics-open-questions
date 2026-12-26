module

public import LongEdgeParsimony.Distance

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

def blocks {M b : ℕ} (L : Layout M b) (x : Bits b) : List (List (Signed M)) :=
  List.ofFn fun i : Fin b => [(L.guard i.castSucc, true), (L.locus i, x i)]

def corePost {M b : ℕ} (L : Layout M b) (x : Bits b) (k : ℕ) : List (Signed M) :=
  ((blocks L x).drop k).flatten ++ [(L.guard (Fin.last b), true)]

theorem coreDecomp {M b : ℕ} (L : Layout M b) (x : Bits b) (i : Fin b) :
    corePost L x i.val = (L.guard i.castSucc, true) ::
      (L.locus i, x i) :: corePost L x (i.val+1) := by
  have hi : i.val < (blocks L x).length := by simp [blocks]
  unfold corePost
  rw [List.drop_eq_getElem_cons hi]
  simp [blocks]

theorem core_front {M b : ℕ} (L : Layout M b) (x : Bits b) (i : Fin (b+1)) :
    ∃ t, corePost L x i.val = (L.guard i, true) :: t := by
  by_cases h : i.val < b
  · rw [coreDecomp L x ⟨i.val,h⟩]
    exact ⟨_, rfl⟩
  · have hi : i = Fin.last b := Fin.ext (by simp; omega)
    subst i
    unfold corePost
    rw [List.drop_eq_nil_of_le (by simp [blocks])]
    simp

theorem core_block {M b : ℕ} (L : Layout M b) (x : Bits b) (i : Fin b) :
    CoreWord L x = ((blocks L x).take i.val).flatten ++
      (L.guard i.castSucc, true) :: (L.locus i, x i) :: corePost L x (i.val+1) := by
  rw [← coreDecomp]
  unfold corePost
  rw [← List.append_assoc, ← List.flatten_append, List.take_append_drop]
  rfl

theorem chain_mono_left {M : ℕ} (x y : List (Signed M)) :
    chain x ⊆ chain (x ++ y) := by
  rw [chain_append]
  exact Subset.trans subset_union_left subset_union_left

theorem chain_mono_right {M : ℕ} (x y : List (Signed M)) :
    chain y ⊆ chain (x ++ y) := by
  rw [chain_append]
  exact Subset.trans subset_union_right subset_union_left

theorem core_feature {M b : ℕ} (L : Layout M b) (x : Bits b) (i : Fin b) (side : Bool) :
    Feature L i side (x i) ∈ chain (CoreWord L x) := by
  obtain ⟨t, ht⟩ := core_front L x i.succ
  rw [core_block L x i]
  apply chain_mono_right
  rw [show i.val+1 = i.succ.val by rfl, ht]
  cases side <;> simp [Feature, chain]

def guardEnd {M b : ℕ} (L : Layout M b) (i : Fin b) (a : Bool) : Extremity M :=
  (L.guard (if a then i.succ else i.castSucc), a)

def locusEnd {M b : ℕ} (L : Layout M b) (i : Fin b) (a c : Bool) : Extremity M :=
  (L.locus i, if a then !c else c)

theorem feature_form {M b : ℕ} (L : Layout M b) (i : Fin b) (a c : Bool) :
    Feature L i a c = {guardEnd L i a, locusEnd L i a c} := by
  cases a <;> simp [Feature, Joint, guardEnd, locusEnd]
  exact Finset.pair_comm _ _

theorem guard_ne_locus {M b : ℕ} (L : Layout M b) (i : Fin (b+1)) (j : Fin b) :
    L.guard i ≠ L.locus j := by
  intro h
  have he : (Sum.inl i : Fin (b+1) ⊕ Fin b) = Sum.inr j := L.distinct h
  contradiction

theorem guardEnd_ne {M b : ℕ} (L : Layout M b) (i j : Fin b) (a b' c : Bool) :
    guardEnd L i a ≠ locusEnd L j b' c :=
  fun h => guard_ne_locus L _ _ (congrArg Prod.fst h)

theorem feature_injective {M b : ℕ} (L : Layout M b) :
    Function.Injective (fun p : Fin b × Bool × Bool => Feature L p.1 p.2.1 p.2.2) := by
  rintro ⟨i,a,c⟩ ⟨j,u,v⟩ he
  change Feature L i a c = Feature L j u v at he
  have h₁ : guardEnd L i a = guardEnd L j u := by
    have hm : guardEnd L i a ∈ Feature L j u v := he ▸ (by simp [feature_form] :
      guardEnd L i a ∈ Feature L i a c)
    simpa only [feature_form, mem_insert, mem_singleton, guardEnd_ne, or_false] using hm
  have h₂ : locusEnd L i a c = locusEnd L j u v := by
    have hm : locusEnd L i a c ∈ Feature L j u v := he ▸ (by simp [feature_form] :
      locusEnd L i a c ∈ Feature L i a c)
    simpa only [feature_form, mem_insert, mem_singleton, Ne.symm (guardEnd_ne L j i u a c),
      false_or] using hm
  have ha : a = u := congrArg Prod.snd h₁
  have hi : i = j := by
    have hh : (Sum.inr i : Fin (b+1) ⊕ Fin b) = Sum.inr j :=
      L.distinct (congrArg Prod.fst h₂)
    exact Sum.inr.inj hh
  subst u
  subst j
  have hc := congrArg Prod.snd h₂
  cases a <;> simp [locusEnd] at hc <;> simp [hc]

theorem feature_at {M b : ℕ} (L : Layout M b) (x : Bits b) (g : Genome M)
    (hg : ∃ t, g.val = CoreWord L x ++ t)
    (i : Fin b) (a c : Bool) : Feature L i a c ∈ Adj g ↔ x i = c := by
  have hmem : Feature L i a (x i) ∈ Adj g := by
    obtain ⟨t, ht⟩ := hg
    rw [adj_circle, ht]
    exact mem_union_left _ (chain_mono_left _ _ (core_feature L x i a))
  constructor
  · intro h
    have hf : Feature L i a (x i) = Feature L i a c :=
      adjacent_unique g (x := guardEnd L i a) hmem h (by simp [feature_form]) (by simp [feature_form])
    have he : (i,a,x i) = (i,a,c) := feature_injective L hf
    simpa using he
  · rintro rfl
    exact hmem

private theorem core_flip_eq {M b : ℕ} (L : Layout M b) (x y : Bits b) (i : Fin b)
    (he : ∀ j, j ≠ i → x j = y j) :
    ((blocks L x).take i.val).flatten = ((blocks L y).take i.val).flatten ∧
    corePost L x (i.val+1) = corePost L y (i.val+1) := by
  constructor
  · congr 1
    apply List.ext_getElem (by simp [blocks])
    intro j hj hj'
    rw [List.getElem_take, List.getElem_take]
    simp only [blocks, List.getElem_ofFn]
    rw [he ⟨j, by simp [blocks] at hj; omega⟩ (by
      intro h
      have := congrArg Fin.val h
      simp [blocks] at hj
      simp only at this
      omega)]
  · unfold corePost
    congr 2
    apply List.ext_getElem (by simp [blocks])
    intro j hj hj'
    rw [List.getElem_drop, List.getElem_drop]
    simp only [blocks, List.getElem_ofFn]
    rw [he ⟨i.val+1+j, by simp [blocks] at hj; omega⟩ (by
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega)]

theorem core_flip {M b : ℕ} (L : Layout M b) (x y : Bits b) (i : Fin b)
    (he : ∀ j, j ≠ i → x j = y j) (hi : x i ≠ y i)
    (g h : Genome M) (t : List (Signed M))
    (hg : g.val = CoreWord L x ++ t) (hh : h.val = CoreWord L y ++ t) :
    Inversion g h := by
  have hf : (!(x i)) = y i := by cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hi ⊢
  obtain ⟨hpre, hpost⟩ := core_flip_eq L x y i he
  apply signed_segment g h (((blocks L x).take i.val).flatten ++ [(L.guard i.castSucc,true)])
    [(L.locus i, x i)] (corePost L x (i.val+1) ++ t) (by simp)
  · simp [hg, core_block L x i]
  · simp [hh, core_block L y i, ReverseSigned, hpre, hpost, hf]

def changes {b : ℕ} (x y : Bits b) : Finset (Fin b) :=
  univ.filter fun i => x i ≠ y i

theorem core_flip_walk {M b : ℕ} (L : Layout M b) (t : List (Signed M))
    (G : Bits b → Genome M) (hG : ∀ x, (G x).val = CoreWord L x ++ t)
    (x y : Bits b) : InversionWalk (G x) (G y) (changes x y).card := by
  suffices ∀ S : Finset (Fin b), ∀ x : Bits b, changes x y = S →
      InversionWalk (G x) (G y) S.card from this _ _ rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z hz
    have he : z = y := by
      funext i
      by_contra h
      have hi : i ∈ changes z y := by simp [changes,h]
      simp [hz] at hi
    rw [he, card_empty]
    exact .zero (circular_refl _)
  | @insert i S hi ih =>
    intro z hz
    have hne : z i ≠ y i := (mem_filter.mp
      (show i ∈ changes z y by rw [hz]; simp)).2
    let z' := Function.update z i (y i)
    have he : ∀ j, j ≠ i → z j = z' j := by
      intro j hj
      simp [z', hj]
    have hx : changes z' y = S := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [changes, z', hi]
      · have hmem : j ∈ changes z y ↔ j ∈ S := by simp [hz, hj]
        simpa [changes, z', hj] using hmem
    have hv := core_flip L z z' i he (by simpa [z'] using hne) _ _ t (hG _) (hG _)
    rw [card_insert_of_notMem hi]
    exact .step hv (ih z' hx)

theorem guarded_upper {M b : ℕ} (L : Layout M b) (t : List (Signed M))
    (G : Bits b → Genome M) (hG : ∀ x, (G x).val = CoreWord L x ++ t) (x y : Bits b) :
    IDistance (G x) (G y) ≤ (changes x y).card ∧
    BDistance (G x) (G y) ≤ 2 * (changes x y).card := by
  have h : IDistance (G x) (G y) ≤ (changes x y).card :=
    Nat.sInf_le (s := {d | InversionWalk (G x) (G y) d}) (core_flip_walk L t G hG x y)
  exact ⟨h, (breakpoint_le_inversion _ _).trans (Nat.mul_le_mul_left _ h)⟩

end LongEdgeParsimonyProof
