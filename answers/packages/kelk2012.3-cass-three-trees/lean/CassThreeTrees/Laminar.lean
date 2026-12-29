module

public import CassThreeTrees.Defs
public import CassThreeTrees.Verified

@[expose] public section
namespace CassThreeTrees

section

open Finset

theorem proper_inputs : ∀ a ∈ wanted, a < 256 ∧
    (∃ i j : Taxon, i ≠ j ∧ holds a i ∧ holds a j) ∧ ∃ i, ¬holds a i := by
  have h : (wanted.all fun a => decide (a < 256 ∧
      (∃ i j : Fin 8, i ≠ j ∧ a.testBit i.val = true ∧ a.testBit j.val = true) ∧
      ∃ i : Fin 8, ¬a.testBit i.val = true)) = true := by decide +kernel
  intro a ha
  simpa only [decide_eq_true_eq,holds] using List.all_eq_true.mp h a ha

theorem ext_mask {a b : Cluster} (ha : a < 256) (hb : b < 256)
    (h : ∀ i, holds a i ↔ holds b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · exact Bool.eq_iff_iff.mpr (h ⟨i,hi⟩)
  · have hpow : 256 ≤ 2^i := Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hpow), Nat.testBit_lt_two_pow (hb.trans_le hpow)]

theorem not_nested {a b : Cluster} (ha : a < 256) (hb : b < 256)
    (h : compatible a b = false) : ¬Nested (holds a) (holds b) := by
  have hi : a &&& b < 256 := lt_of_le_of_lt Nat.and_le_left ha
  have hbit (i : Taxon) : holds (a &&& b) i ↔ holds a i ∧ holds b i := by
    simp [holds,Nat.testBit_and]
  simp only [compatible,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
  rintro (hd|hs|hs)
  · apply h.1.1
    apply ext_mask hi (by decide)
    intro i
    rw [hbit]
    simp [holds] at hd ⊢
    exact fun hi => hd i hi
  · exact h.1.2 (ext_mask hi ha fun i => (hbit i).trans
      ⟨And.left,fun hi => ⟨hi,hs i hi⟩⟩)
  · exact h.2 (ext_mask hi hb fun i => (hbit i).trans
      ⟨And.right,fun hi => ⟨hs i hi,hi⟩⟩)

private theorem encode_side (D : Taxon → Prop) : ∃ a < 256, holds a = D := by
  classical
  have aux (xs : List Taxon) : ∃ a < 256, ∀ i, holds a i ↔ i ∈ xs := by
    induction xs with
    | nil => exact ⟨0,by decide,by simp [holds]⟩
    | cons x xs ih =>
      obtain ⟨a,ha,hh⟩ := ih
      refine ⟨2^x.val ||| a, Nat.or_lt_two_pow (n := 8) ?_ ha, ?_⟩
      · exact Nat.pow_lt_pow_right (by decide) x.isLt
      · intro i
        have hh' := hh i
        simp [holds] at hh'
        simp [holds,Nat.testBit_or,Nat.testBit_two_pow,hh',Fin.val_inj, @eq_comm _ x i]
  obtain ⟨a,ha,h⟩ := aux ((List.finRange 8).filter (fun i => decide (D i)))
  exact ⟨a,ha,funext fun i => propext (by simpa using h i)⟩

theorem small_side (D : Taxon → Prop) (h : ∀ a ∈ wanted, Nested D (holds a)) :
    TrivialSide D := by
  obtain ⟨a,ha,rfl⟩ := encode_side D
  have ht : a ∈ 0 :: taxa :: atoms := by
    by_contra hn
    obtain ⟨b,hb,hc⟩ := separating_input ⟨a,ha⟩ hn
    exact not_nested ha (proper_inputs b hb).1 hc (h b hb)
  have cert : ((0 :: taxa :: atoms).all fun c =>
    decide ((∃ x : Fin 8, ∀ i : Fin 8, c.testBit i.val = true → i = x) ∨
    ∀ i : Fin 8, c.testBit i.val = true)) = true := by decide +kernel
  simpa only [decide_eq_true_eq,holds,TrivialSide] using List.all_eq_true.mp cert a ht

theorem single_tangled_component :
    (∀ c ∈ wanted, Relation.ReflTransGen incompatibilityStep 3 c) ∧
    wanted.foldl Nat.lor 0 = taxa ∧
    (∀ D, (∀ a ∈ wanted, Nested D (holds a)) → TrivialSide D) :=
  ⟨incompatibility_paths, connected_input.2, small_side⟩

end

end CassThreeTrees
