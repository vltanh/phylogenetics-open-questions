import Mathlib

noncomputable section

/-!
The leaf order is represented by natural numbers.  A laminar family admits a
decreasing parent map that keeps every clade, and every initial segment, connected.
The graph bridge uses Mathlib's genuine walk connectivity and tree predicate.
-/

namespace ApartmentGeodesics

def LaminarFamily (family : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ family, ∀ B ∈ family, ∀ v, v ∈ A → v ∈ B → A ⊆ B ∨ B ⊆ A

def EarlierCandidate (v : ℕ) (C : Finset ℕ) : Prop :=
  v ∈ C ∧ ∃ u ∈ C, u < v

theorem smallest_earlier_clade (family : Finset (Finset ℕ))
    (hlam : LaminarFamily family) (v : ℕ)
    (hex : ∃ C ∈ family, EarlierCandidate v C) :
    ∃ K ∈ family, EarlierCandidate v K ∧
      ∀ C ∈ family, EarlierCandidate v C → K ⊆ C := by
  classical
  let candidates := family.filter (EarlierCandidate v)
  have hne : candidates.Nonempty := by
    rcases hex with ⟨C, hC, hv⟩
    exact ⟨C, Finset.mem_filter.mpr ⟨hC, hv⟩⟩
  obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image candidates Finset.card hne
  have hKm := Finset.mem_filter.mp hK
  refine ⟨K, hKm.1, hKm.2, ?_⟩
  intro C hC hCv
  rcases hlam K hKm.1 C hC v hKm.2.1 hCv.1 with hKC | hCK
  · exact hKC
  · have hcard : K.card ≤ C.card := hmin C (Finset.mem_filter.mpr ⟨hC, hCv⟩)
    have heq : C = K := Finset.eq_of_subset_of_card_le hCK hcard
    simpa [heq]

theorem simultaneous_parent_choice (family : Finset (Finset ℕ))
    (hlam : LaminarFamily family) (U : Finset ℕ) (hU : U.Nonempty)
    (hUF : U ∈ family) (hsub : ∀ C ∈ family, C ⊆ U) :
    ∃ p : ℕ → ℕ,
      p (U.min' hU) = U.min' hU ∧
      (∀ v ∈ U, p v ∈ U) ∧
      (∀ v ∈ U, v ≠ U.min' hU → p v < v) ∧
      (∀ C ∈ family, ∀ v ∈ C, (∃ u ∈ C, u < v) → p v ∈ C) := by
  classical
  have choices : ∀ v : ℕ, ∃ u : ℕ,
      (v = U.min' hU → u = v) ∧
      (v ∈ U → u ∈ U) ∧
      (v ∈ U → v ≠ U.min' hU → u < v) ∧
      (∀ C ∈ family, v ∈ C → (∃ z ∈ C, z < v) → u ∈ C) := by
    intro v
    by_cases hex : ∃ C ∈ family, EarlierCandidate v C
    · obtain ⟨K, hK, hvK, hsmall⟩ := smallest_earlier_clade family hlam v hex
      have hKn : K.Nonempty := ⟨v, hvK.1⟩
      refine ⟨K.min' hKn, ?_, ?_, ?_, ?_⟩
      · intro hvroot
        obtain ⟨z, hz, hzv⟩ := hvK.2
        have hminU := U.min'_le z (hsub K hK hz)
        omega
      · intro hvU
        exact hsub K hK (K.min'_mem hKn)
      · intro hvU hvroot
        obtain ⟨z, hz, hzv⟩ := hvK.2
        exact lt_of_le_of_lt (K.min'_le z hz) hzv
      · intro C hC hvC hearlier
        exact hsmall C hC ⟨hvC, hearlier⟩ (K.min'_mem hKn)
    · refine ⟨v, fun _ => rfl, fun hv => hv, ?_, ?_⟩
      · intro hvU hvroot
        have hlt : U.min' hU < v := lt_of_le_of_ne (U.min'_le v hvU) (Ne.symm hvroot)
        exact (hex ⟨U, hUF, hvU, U.min' hU, U.min'_mem hU, hlt⟩).elim
      · intro C hC hvC hearlier
        exact (hex ⟨C, hC, hvC, hearlier⟩).elim
  choose p hp using choices
  exact ⟨p, (hp _).1 rfl,
    fun v hv => (hp v).2.1 hv,
    fun v hv hn => (hp v).2.2.1 hv hn,
    fun C hC v hv he => (hp v).2.2.2 C hC hv he⟩

def parentGraph (p : ℕ → ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ (p u = v ∨ p v = u)
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

inductive DecreasingPath (p : ℕ → ℕ) (C : Finset ℕ) : ℕ → ℕ → Prop
  | refl (v : ℕ) (hv : v ∈ C) : DecreasingPath p C v v
  | step {v z : ℕ} (hv : v ∈ C) (hdec : p v < v)
      (tail : DecreasingPath p C (p v) z) : DecreasingPath p C v z

theorem DecreasingPath.start_mem {p : ℕ → ℕ} {C : Finset ℕ} {v z : ℕ}
    (h : DecreasingPath p C v z) : v ∈ C := by
  cases h with
  | refl _ hv => exact hv
  | step hv _ _ => exact hv

theorem DecreasingPath.induced_reachable {p : ℕ → ℕ} {C : Finset ℕ} {v z : ℕ}
    (h : DecreasingPath p C v z) :
    ∀ (hv : v ∈ C) (hz : z ∈ C),
      ((parentGraph p).induce (↑C : Set ℕ)).Reachable ⟨v, hv⟩ ⟨z, hz⟩ := by
  induction h with
  | refl v hv =>
      intro hv' hz
      exact SimpleGraph.Reachable.refl _
  | @step v z hv hdec tail ih =>
      intro hv' hz
      have hpC := tail.start_mem
      have hadj : ((parentGraph p).induce (↑C : Set ℕ)).Adj
          ⟨v, hv'⟩ ⟨p v, hpC⟩ := ⟨Ne.symm (ne_of_lt hdec), Or.inl rfl⟩
      exact hadj.reachable.trans (ih hpC hz)

theorem decreasing_path_to_minimum (p : ℕ → ℕ) (C : Finset ℕ) (hC : C.Nonempty)
    (hp : ∀ v ∈ C, C.min' hC < v → p v ∈ C ∧ p v < v) :
    ∀ v ∈ C, DecreasingPath p C v (C.min' hC) := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
      intro hv
      by_cases heq : v = C.min' hC
      · subst v
        exact .refl _ (C.min'_mem hC)
      · have hlt : C.min' hC < v :=
          lt_of_le_of_ne (C.min'_le v hv) (Ne.symm heq)
        obtain ⟨hmem, hdec⟩ := hp v hv hlt
        exact .step hv hdec (ih (p v) hdec hmem)

theorem parent_clade_connected (p : ℕ → ℕ) (C : Finset ℕ) (hC : C.Nonempty)
    (hp : ∀ v ∈ C, C.min' hC < v → p v ∈ C ∧ p v < v) :
    ((parentGraph p).induce (↑C : Set ℕ)).Connected := by
  let root : {v : ℕ // v ∈ C} := ⟨C.min' hC, C.min'_mem hC⟩
  letI : Nonempty (↑(↑C : Set ℕ)) := ⟨root⟩
  refine ⟨?_⟩
  intro u v
  have hu := (decreasing_path_to_minimum p C hC hp u.val u.property).induced_reachable
    u.property (C.min'_mem hC)
  have hv := (decreasing_path_to_minimum p C hC hp v.val v.property).induced_reachable
    v.property (C.min'_mem hC)
  exact hu.trans hv.symm

theorem decreasing_parent_graph_isTree (p : ℕ → ℕ) (U : Finset ℕ)
    (hU : U.Nonempty) (hroot : p (U.min' hU) = U.min' hU)
    (hmem : ∀ v ∈ U, p v ∈ U)
    (hdec : ∀ v ∈ U, v ≠ U.min' hU → p v < v) :
    ((parentGraph p).induce (↑U : Set ℕ)).IsTree := by
  classical
  let V := {v : ℕ // v ∈ U}
  let H : SimpleGraph V := (parentGraph p).induce (↑U : Set ℕ)
  let root : V := ⟨U.min' hU, U.min'_mem hU⟩
  let pp : V → V := fun v => ⟨p v.val, hmem v.val v.property⟩
  let edgeOf : V → Sym2 V := fun v => s(pp v, v)
  let candidates : Finset V := Finset.univ.erase root
  have hpp : pp root = root := Subtype.ext hroot
  have hlt : ∀ v ∈ candidates, p v.val < v.val := by
    intro v hv
    have hn : v ≠ root := (Finset.mem_erase.mp hv).1
    exact hdec v.val v.property (fun he => hn (Subtype.ext he))
  have hedges : H.edgeFinset = candidates.image edgeOf := by
    ext e
    refine Sym2.inductionOn e ?_
    intro a b
    constructor
    · intro he
      have hab : H.Adj a b := by
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      change a.val ≠ b.val ∧ (p a.val = b.val ∨ p b.val = a.val) at hab
      rcases hab.2 with hpa | hpb
      · have hpab : pp a = b := Subtype.ext hpa
        have har : a ≠ root := by
          rintro rfl
          exact hab.1 (congrArg Subtype.val (hpp.symm.trans hpab))
        refine Finset.mem_image.mpr ⟨a, by simp [candidates, har], ?_⟩
        change s(pp a, a) = s(a, b)
        exact (congrArg (fun z : V => s(z, a)) hpab).trans Sym2.eq_swap
      · have hpba : pp b = a := Subtype.ext hpb
        have hbr : b ≠ root := by
          rintro rfl
          exact hab.1 (congrArg Subtype.val (hpp.symm.trans hpba)).symm
        refine Finset.mem_image.mpr ⟨b, by simp [candidates, hbr], ?_⟩
        change s(pp b, b) = s(a, b)
        exact congrArg (fun z : V => s(z, b)) hpba
    · intro he
      obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp he
      rw [← hev]
      have hadj : H.Adj (pp v) v := ⟨ne_of_lt (hlt v hv), Or.inr rfl⟩
      simpa only [edgeOf, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hadj
  have hinj : Set.InjOn edgeOf (↑candidates : Set V) := by
    intro v hv w hw heq
    change s(pp v, v) = s(pp w, w) at heq
    rcases Sym2.eq_iff.mp heq with he | he
    · exact he.2
    · have hvlt := hlt v hv
      have hwlt := hlt w hw
      have he1 : p v.val = w.val := congrArg Subtype.val he.1
      have he2 : v.val = p w.val := congrArg Subtype.val he.2
      omega
  have hcard : H.edgeFinset.card + 1 = Fintype.card V := by
    rw [hedges, Finset.card_image_of_injOn hinj]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
    simp only [candidates, Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ]
    omega
  have hc : H.Connected := parent_clade_connected p U hU (by
    intro v hv hvroot
    exact ⟨hmem v hv, hdec v hv (ne_of_gt hvroot)⟩)
  apply (SimpleGraph.isTree_iff_connected_and_card).mpr
  refine ⟨hc, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  convert hcard using 1 <;> congr 2 <;> exact Subsingleton.elim _ _

theorem caterpillar_common_tree (family : Finset (Finset ℕ))
    (hlam : LaminarFamily family) (U : Finset ℕ) (hU : U.Nonempty)
    (hUF : U ∈ family) (hsub : ∀ C ∈ family, C ⊆ U) :
    ∃ p : ℕ → ℕ,
      ((parentGraph p).induce (↑U : Set ℕ)).IsTree ∧
      (∀ C ∈ family, C.Nonempty →
        ((parentGraph p).induce (↑C : Set ℕ)).Connected) ∧
      (∀ j : ℕ, U.min' hU ≤ j →
        ((parentGraph p).induce (↑(U.filter (fun v => v ≤ j)) : Set ℕ)).Connected) := by
  classical
  obtain ⟨p, hroot, hmem, hdec, hstay⟩ :=
    simultaneous_parent_choice family hlam U hU hUF hsub
  refine ⟨p, decreasing_parent_graph_isTree p U hU hroot hmem hdec, ?_, ?_⟩
  · intro C hC hCn
    apply parent_clade_connected p C hCn
    intro v hv hvmin
    have hrootle : U.min' hU ≤ C.min' hCn :=
      U.min'_le _ (hsub C hC (C.min'_mem hCn))
    have hvne : v ≠ U.min' hU := by omega
    exact ⟨hstay C hC v hv ⟨C.min' hCn, C.min'_mem hCn, hvmin⟩,
      hdec v (hsub C hC hv) hvne⟩
  · intro j hj
    let C := U.filter (fun v => v ≤ j)
    have hCn : C.Nonempty :=
      ⟨U.min' hU, Finset.mem_filter.mpr ⟨U.min'_mem hU, hj⟩⟩
    apply parent_clade_connected p C hCn
    intro v hv hvmin
    obtain ⟨hvU, hvj⟩ := Finset.mem_filter.mp hv
    have hrootle : U.min' hU ≤ C.min' hCn :=
      U.min'_le _ (Finset.mem_filter.mp (C.min'_mem hCn)).1
    have hvne : v ≠ U.min' hU := by omega
    have hpv := hdec v hvU hvne
    exact ⟨Finset.mem_filter.mpr ⟨hmem v hvU, by omega⟩, hpv⟩

end ApartmentGeodesics

end
