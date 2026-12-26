module

public import RestrictedLCA.Fork

@[expose] public noncomputable section

open RestrictedLCA
open scoped Classical

namespace RestrictedLCAProof

theorem private_tip {V : Type} [PartialOrder V] [Finite V] (tree : TreePaths V)
    (u : V) : ∃ x : V, IsMin x ∧ x ≤ u ∧ ∀ v, x ≤ v → v ≤ u ∨ u ≤ v := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    by_cases hm : IsMin u
    · exact ⟨u, hm, le_rfl, fun _ h => Or.inr h⟩
    obtain ⟨t, ht, hc⟩ := tree u hm
    obtain ⟨x, hx, hx', hv⟩ := ih t ht
    refine ⟨x, hx, hx'.trans ht.le, fun v h => ?_⟩
    rcases hv v h with h' | h'
    · exact .inl (h'.trans ht.le)
    rcases h'.eq_or_lt with he | hs
    · exact .inl (he.symm.trans_le ht.le)
    · exact .inr (hc v hs)

theorem private_clusters {V : Type} [PartialOrder V] [Finite V] (tree : TreePaths V) :
    Private (Set.range (fun u : V => {x : V | IsMin x ∧ x ≤ u})) := by
  rintro _ ⟨u, rfl⟩
  obtain ⟨x, hx, hx', h⟩ := private_tip tree u
  refine ⟨x, ⟨hx, hx'⟩, ?_⟩
  rintro _ ⟨v, rfl⟩ h'
  rcases h v h'.2 with hle | hle
  · exact .inr (fun _ hz => ⟨hz.1, hz.2.trans hle⟩)
  · exact .inl (fun _ hz => ⟨hz.1, hz.2.trans hle⟩)

theorem private_child {X : Type} [Finite X] (C : Set (Set X))
    (priv : Private C) (singles : ∀ x, ({x} : Set X) ∈ C)
    (A : Set X) (ha : A ∈ C) (ha' : ¬A.Subsingleton) :
    ∃ B ∈ C, B ⊂ A ∧ ∀ D ∈ C, B ⊂ D → A ⊆ D := by
  obtain ⟨x, hx, h⟩ := priv A ha
  have hs : {x} ⊂ A := by
    refine ⟨Set.singleton_subset_iff.mpr hx, fun he => ?_⟩
    exact ha' (fun a ha b hb => (Set.mem_singleton_iff.mp (he ha)).trans (Set.mem_singleton_iff.mp (he hb)).symm)
  obtain ⟨B, ⟨hb, hb', hx'⟩, hmax⟩ :=
    (Set.toFinite {D | D ∈ C ∧ D ⊂ A ∧ x ∈ D}).exists_maximal
      ⟨{x}, singles x, hs, Set.mem_singleton _⟩
  refine ⟨B, hb, hb', fun D hd hbd => ?_⟩
  have hxd := hbd.1 hx'
  rcases h D hd hxd with had | hda
  · exact had
  by_contra hn
  exact hbd.2 (hmax ⟨hd, ⟨hda, hn⟩, hxd⟩ hbd.1)

theorem private_size {X : Type} [Finite X] (C : Set (Set X)) (priv : Private C) :
    C.ncard ≤ Nat.card X ^ 2 := by
  have empty : Nonempty X ∨ C = ∅ := by
    by_cases he : C.Nonempty
    · obtain ⟨a, ha⟩ := he
      exact .inl ⟨(priv a ha).choose⟩
    · exact .inr (Set.not_nonempty_iff_eq_empty.mp he)
  rcases empty with h | h
  · let f : Set X → X := fun a => if ha : a ∈ C then (priv a ha).choose else h.some
    have hf (a : Set X) (ha : a ∈ C) :
        f a ∈ a ∧ ∀ b ∈ C, f a ∈ b → a ⊆ b ∨ b ⊆ a := by
      simp only [f, dite_eq_left ha]
      exact (priv a ha).choose_spec
    let T := (Set.univ : Set X) ×ˢ Set.Icc 1 (Nat.card X)
    have hT : T.ncard = Nat.card X ^ 2 := by
      simp [T, Set.ncard_prod, Set.ncard_univ, Set.ncard_Icc_nat, sq]
    rw [← hT]
    refine Set.ncard_le_ncard_of_injOn (fun a => (f a, a.ncard)) ?_ ?_
    · intro a ha
      exact ⟨Set.mem_univ _, (Set.ncard_pos).mpr ⟨_, (hf a ha).1⟩, Set.ncard_le_card _⟩
    · intro a ha b hb he
      have hei := congrArg Prod.fst he
      have hc : a.ncard = b.ncard := congrArg Prod.snd he
      have hm : f a ∈ b := (show f a = f b from hei).symm ▸ (hf b hb).1
      rcases (hf a ha).2 b hb hm with hab | hba
      · exact Set.eq_of_subset_of_ncard_le hab hc.ge
      · exact (Set.eq_of_subset_of_ncard_le hba hc.le).symm
  · simp [h]

lemma upper_cluster {X : Type} [Finite X] (C : Set (Set X)) (U W : Set X)
    (hw : W ∈ C) (hsub : W ⊂ U) :
    ∃ M ∈ C, M ⊂ U ∧ W ⊆ M ∧ ∀ D ∈ C, D ⊂ U → M ⊆ D → D ⊆ M := by
  obtain ⟨M, ⟨hm, hm', hwm⟩, hmax⟩ :=
    (Set.toFinite {D | D ∈ C ∧ D ⊂ U ∧ W ⊆ D}).exists_maximal ⟨W, hw, hsub, Set.Subset.rfl⟩
  exact ⟨M, hm, hm', hwm, fun _ hd hd' hmd =>
    hmax ⟨hd, hd', hwm.trans hmd⟩ hmd⟩

theorem normal_cover {X : Type} [Finite X] (C : Set (Set X)) (U : Set X) (a b : X)
    (ha : {a} ∈ C) (hb : {b} ∈ C) (ha' : {a} ⊂ U) (hb' : {b} ⊂ U)
    (priv : Private C)
    (twin : ∀ x ∈ U, ∃ y ∈ U, y ≠ x ∧ ∃ D ∈ C, D ⊂ U ∧ x ∈ D ∧ y ∈ D)
    (shield : ∀ x ∈ U, x ≠ a → x ≠ b → ∃ W ∈ C, x ∈ W ∧ ¬W ⊆ U ∧
      ∀ y ∈ U, y ∈ W → y = x) :
    ∃ A B, TwoCover C U A B := by
  obtain ⟨A, hA, hA', haa, ma⟩ := upper_cluster C U _ ha ha'
  obtain ⟨B, hB, hB', hbb, mb⟩ := upper_cluster C U _ hb hb'
  refine ⟨A, B, hA, hB, hA', hB', ?_⟩
  intro W hw hw'
  obtain ⟨M, hm, hm', hwm, mm⟩ := upper_cluster C U W hw hw'
  obtain ⟨x, hx, hpriv⟩ := priv M hm
  by_cases hxa : x = a
  · subst x
    rcases hpriv A hA (Set.singleton_subset_iff.mp haa) with h | h
    · exact .inl (hwm.trans h)
    · exact .inl (hwm.trans (ma M hm hm' h))
  by_cases hxb : x = b
  · subst x
    rcases hpriv B hB (Set.singleton_subset_iff.mp hbb) with h | h
    · exact .inr (hwm.trans h)
    · exact .inr (hwm.trans (mb M hm hm' h))
  obtain ⟨Z, hz, hxz, hzu, one⟩ := shield x (hm'.1 hx) hxa hxb
  have hzm := (hpriv Z hz hxz).resolve_right (fun h => hzu (h.trans hm'.1))
  have he (y : X) (hy : y ∈ M) := one y (hm'.1 hy) (hzm hy)
  obtain ⟨y, _, hy, D, hd, hd', hxd, hyd⟩ := twin x (hm'.1 hx)
  have hmd : M ⊆ D := fun z hz' => (he z hz').symm ▸ hxd
  exact (hy (he y (mm D hd hd' hmd hyd))).elim

theorem outside_marker {X : Type} (C : Set (Set X)) (U W Q : Set X) (x o : X)
    (hu : U ∈ C) (hw : ClusterJoin C x o W) (huq : U ⊂ Q)
    (hy : ∀ y ∈ U, y ≠ x → ∃ D, ClusterJoin C y o D ∧ W ⊂ D)
    (a : X) (ha : a ∈ U) (haq : ClusterJoin C a o Q) :
    W ∈ C ∧ x ∈ W ∧ ¬W ⊆ U ∧ ∀ y ∈ U, y ∈ W → y = x := by
  refine ⟨hw.1, Set.singleton_subset_iff.mp hw.2.1, ?_, ?_⟩
  · intro hwu
    exact huq.2 (haq.2.2.2 U hu (Set.singleton_subset_iff.mpr ha)
      (Set.Subset.trans hw.2.2.1 hwu))
  · intro y hyu hyw
    by_contra h
    obtain ⟨D, hd, hwd⟩ := hy y hyu h
    exact hwd.2 (hd.2.2.2 W hw.1 (Set.singleton_subset_iff.mpr hyw) hw.2.2.1)

theorem strict_gate {V : Type} [PartialOrder V] (C : Set V) (U A B : V)
    (fork : Fork C U A B) (x y z w p q r : V) (a b c d : Bool)
    (hx : Side A B x a) (hy : Side A B y b) (hz : Side A B z c) (hw : Side A B w d)
    (hxy : JoinAt C x y p) (hzw : JoinAt C z w q) (hxz : JoinAt C x z r)
    (hp : ¬p < q) (hq : ¬q < p) (hr : ¬p < r) : boolEquality a b c d := by
  have h1 := join_colour fork hxy a b hx hy
  have h2 := join_colour fork hzw c d hz hw
  have h3 := join_colour fork hxz a c hx hz
  have hv : (p ≤ A ∨ p ≤ B) → p < U :=
    Or.rec (fun h => h.trans_lt fork.2.2.1) (fun h => h.trans_lt fork.2.2.2.1)
  have hu : (q ≤ A ∨ q ≤ B) → q < U :=
    Or.rec (fun h => h.trans_lt fork.2.2.1) (fun h => h.trans_lt fork.2.2.2.1)
  unfold boolEquality
  grind

theorem top_test {V : Type} [PartialOrder V] (C : Set V) (U p x y : V)
    (hu : U ∈ C) (hx : x ≤ U) (hy : y ≤ U) (hp : JoinAt C x y p) :
    (¬p < U) ↔ p = U := by
  exact (hp.2.2.2 U hu hx hy).eq_or_lt.elim
    (fun h => by simp [h]) (fun h => by simp [h,h.ne])

end RestrictedLCAProof
