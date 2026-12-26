module

public import OrdinalLCA.Compact

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

theorem phylo_order {X P : Type} [Fintype X] (Q : Problem X P) {n : ℕ}
    (E : Edges n) (label : X ↪ Fin n) (h : network Q E label) (hg : phylo E) :
    n ≤ 2 * (Fintype.card X + branchMass E) - 1 := by
  obtain ⟨r, hr⟩ := h.2.1
  have root : indegree E r = 0 := by
    apply card_eq_zero.mpr
    refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
    exact (h.1 v r (mem_filter.mp hv).2).not_ge ((hr v).le h.1)
  have hleaves : (univ.filter (fun v => outdegree E v = 0)).card = Fintype.card X := by
    have he : univ.filter (fun v => outdegree E v = 0) = univ.image label := by
      ext v
      simp [h.2.2.1]
    rw [he, card_image_of_injective _ label.injective, card_univ]
  have hlo (v : Fin n) :
      2 ≤ outdegree E v + 2 * (if outdegree E v = 0 then 1 else 0) + (indegree E v - 1) := by
    have := hg v
    split <;> omega
  have hhi (v : Fin n) : indegree E v + (if v = r then 1 else 0) ≤ 1 + (indegree E v - 1) := by
    split
    · subst v; simp [root]
    omega
  have hs := sum_le_sum (s := univ) fun v _ => hlo v
  have ht := sum_le_sum (s := univ) fun v _ => hhi v
  have hand : ∑ v, indegree E v = ∑ v, outdegree E v := by
    simp only [indegree, outdegree, card_filter]
    rw [sum_comm]
  simp only [sum_add_distrib, ← mul_sum, ← card_filter, hand, hleaves, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, filter_eq', mem_univ, ite_true, card_singleton] at hs ht
  unfold branchMass
  omega

lemma crude {n : ℕ} (E : Edges n) : branchMass E ≤ n ^ 2 := by
  calc
    _ ≤ ∑ _v : Fin n, n := by
      refine sum_le_sum fun v _ => (Nat.sub_le _ _).trans ?_
      exact (card_filter_le _ _).trans (by simp)
    _ = _ := by simp [sq]

theorem finite_budget {X P : Type} [Fintype X] [Nonempty X] [Fintype P]
    (Q : Problem X P) (budget : ℕ) : feasible Q budget ↔ bounded Q budget := by
  constructor
  · rintro ⟨n, E, label, h, hg, hb⟩
    have fit {m : ℕ} (G : Edges m) (l : X ↪ Fin m) (hs : network Q G l)
        (hp : phylo G) (he : branchMass G ≤ min budget (modelSize X P ^ 2)) :
        bounded Q budget := by
      have hi := (phylo_order Q G l hs hp).trans
        (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left he _)) 1)
      exact ⟨⟨m, Nat.lt_succ_of_le hi⟩, G, l, hs, hp, he.trans (min_le_left _ _)⟩
    rcases le_total budget (modelSize X P ^ 2) with hle | hle
    · exact fit E label h hg (le_min hb (hb.trans hle))
    obtain ⟨m, G, l, hm, hs, hp⟩ := compact_network Q E label h
    have he := (crude G).trans (Nat.pow_le_pow_left hm 2)
    exact fit G l hs hp (le_min (he.trans hle) he)
  · rintro ⟨m, G, l, h, hp, hb⟩
    exact ⟨m.val, G, l, h, hp, hb⟩

theorem minimum_excess {X P : Type} [Fintype X] [Nonempty X] [Fintype P]
    (Q : Problem X P) {n : ℕ} (E : Edges n) (label : X ↪ Fin n) (h : network Q E label) :
    ∃ b ≤ modelSize X P ^ 2, bounded Q b ∧ ∀ k, feasible Q k ↔ b ≤ k := by
  obtain ⟨m, G, l, hm, hs, hp⟩ := compact_network Q E label h
  have ex : ∃ b, feasible Q b := ⟨branchMass G, m, G, l, hs, hp, le_rfl⟩
  have hmin := Nat.find_spec ex
  refine ⟨Nat.find ex, ?_, (finite_budget Q _).mp hmin, ?_⟩
  · exact (Nat.find_min' ex (show feasible Q (branchMass G) from ⟨m, G, l, hs, hp, le_rfl⟩)).trans
      ((crude G).trans (Nat.pow_le_pow_left hm 2))
  · intro k
    refine ⟨Nat.find_min' ex, ?_⟩
    intro hle
    obtain ⟨n', E', l', h', hg', hb'⟩ := hmin
    exact ⟨n', E', l', h', hg', hb'.trans hle⟩

end OrdinalLCA
