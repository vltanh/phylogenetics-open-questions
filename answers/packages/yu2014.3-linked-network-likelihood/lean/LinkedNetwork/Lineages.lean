module

public import LinkedNetwork.Genome

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b : ℕ} {S : State n} {i j k : Fin n} {D : Scheme n b}

lemma minimum {α : Type} (tag : Fin n → α) (i : Fin n) :
    ∃! j, (∀ k, tag k = tag j → j ≤ k) ∧ tag i = tag j := by
  let A := univ.filter fun k => tag k = tag i
  have hn : A.Nonempty := ⟨i, by simp [A]⟩
  let j := A.min' hn
  have h : tag j = tag i := (mem_filter.mp (A.min'_mem hn)).2
  have least : ∀ k, tag k = tag j → j ≤ k :=
    fun k hk => A.min'_le k (mem_filter.mpr ⟨mem_univ _,hk.trans h⟩)
  exact ⟨j, ⟨least,h.symm⟩, fun l hl =>
    le_antisymm (hl.1 j (h.trans hl.2)) (least l (hl.2.symm.trans h.symm))⟩

/-- `lem:representatives` Each token has a unique lineage representative and a unique site representative. -/
theorem Proof.representatives {n b : ℕ} (D : Scheme n b) (S : State n) (i : Fin n) :
    (∃! j, leader S j ∧ same S j i) ∧ (∃! j, anchor D S j ∧ segment D S j i) := by
  constructor
  · simpa only [leader, same, Prod.mk.injEq] using
      minimum (fun k => (S.family k, S.place k)) i
  · simpa only [anchor, segment, same, Prod.mk.injEq, and_assoc] using
      minimum (fun k => ((S.family k, S.place k), D.pos k)) i

lemma fresh_disjoint (S : State n) (i : Fin n) : S.family i ≠ fresh S :=
  ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (mem_univ i)))

/-- `lem:cuts` Within a lineage a cut identifies exactly the tokens on each side. -/
theorem Proof.cut_partition {n b : ℕ} (D : Scheme n b) (S : State n) (g : Fin b)
    (i j k : Fin n) (hj : same S i j) (hk : same S i k) :
    (same (cut D S i g) j k ↔ (g.castSucc < D.pos j ↔ g.castSucc < D.pos k)) ∧
    (∀ l, ¬same S i l → (cut D S i g).family l = S.family l) := by
  constructor
  · simp only [same, cut, hk.2, hj.2, and_true]
    simp only [same] at hj hk
    simp only [hk, hj, true_and]
    split_ifs <;> simp_all [fresh_disjoint, Ne.symm (fresh_disjoint S _)]
    omega
  · intro l hl
    simp only [cut, hl, false_and, ite_false]

/-- `lem:fusion` An eligible coalescence combines exactly the selected lineages, including disjoint segments. -/
theorem Proof.fusion {n : ℕ} (f : Place → Prop) (S : State n)
    (i j : Fin n) (h : eligible f S i j) (k : Fin n) :
    same (fuse S i j) i k ↔ same S i k ∨ same S j k := by
  obtain ⟨_,_,_,_,e⟩ := h
  change ((if same S j k then S.family i else S.family k) =
    (if same S j i then S.family i else S.family i) ∧ S.place k = S.place i) ↔ _
  rw [ite_self]
  by_cases a : same S j k
  · rw [ite_eq_left a]
    exact iff_of_true ⟨rfl,a.2.trans e⟩ (Or.inr a)
  · rw [ite_eq_right a]
    exact (or_iff_left a).symm

end
end LinkedNetwork
