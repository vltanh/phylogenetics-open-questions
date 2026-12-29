module

public import GeneratorEnumeration.Defs

@[expose] public noncomputable section

namespace GeneratorEnumeration

open scoped Classical BigOperators

private theorem sum_list_degrees {α β : Type*} [Fintype β] [DecidableEq β]
    (es : List α) (dst : α → β) :
    (∑ v : β, (es.filter (fun e => decide (dst e = v))).length) = es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have step (v : β) : ((e :: es).filter (fun a => decide (dst a = v))).length =
        (es.filter (fun a => decide (dst a = v))).length + if dst e = v then 1 else 0 := by
      by_cases h : dst e = v <;> simp [h]
    simp [step, Finset.sum_add_distrib, ih]

theorem degree_balance (G : Core) :
    (∑ v : Fin G.size, indeg G v) = ∑ v : Fin G.size, outdeg G v := by
  have hin : (∑ v : Fin G.size, indeg G v) = G.arcs.length := by
    simpa [indeg] using sum_list_degrees G.arcs Prod.snd
  have hout : (∑ v : Fin G.size, outdeg G v) = G.arcs.length := by
    simpa [outdeg] using sum_list_degrees G.arcs Prod.fst
  exact hin.trans hout.symm

theorem exact_vertex_count {n : ℕ} {N : Net n}
    (hD : netDegrees N.core) (hN : Function.Injective N.leaf)
    (hL : Finset.univ.image N.leaf = leafVertices N.core) :
    N.core.size + 1 = 2*n + 2*rank N.core + (hybridSinks N.core).card := by
  let G := N.core
  let s := (Finset.univ.filter (fun v : Fin G.size => outdeg G v = 2)).card
  let z := (hybridSinks G).card
  have hcardL : (leafVertices G).card = n := by
    change (leafVertices N.core).card = n
    rw [← hL, Finset.card_image_of_injective _ hN, Finset.card_univ, Fintype.card_fin]
  have local_counts (v : Fin G.size) :
      ((if indeg G v = 1 ∧ outdeg G v = 0 then 1 else 0) +
          (if outdeg G v = 2 then 1 else 0) + (if indeg G v = 2 then 1 else 0) = 1) ∧
      (indeg G v + (if v = G.root then 1 else 0) = 1 + (if indeg G v = 2 then 1 else 0)) ∧
      (outdeg G v + (if indeg G v = 2 ∧ outdeg G v = 0 then 1 else 0) =
        (if outdeg G v = 2 then 2 else 0) + (if indeg G v = 2 then 1 else 0)) := by
    have hDG : netDegrees G := hD
    by_cases hr : v = G.root
    · subst v
      simp [hDG.1, hDG.2.1]
    · rcases hDG.2.2.2 v hr with ⟨hin, hout | hout⟩ | ⟨hin, hout⟩
      · simp [hin, hout, hr]
      · simp [hin, hout, hr]
      · interval_cases outdeg G v <;> simp [hin, hr]
  have size_sum : n + s + rank G = G.size := by
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin G.size))) rfl
      (fun v _ => (local_counts v).1)
    simpa [Finset.sum_add_distrib, ← Finset.sum_filter, leafVertices, rank, s,
      show (Finset.univ.filter (fun v : Fin G.size => indeg G v = 1 ∧ outdeg G v = 0)).card = n
        from hcardL] using h
  have in_sum : (∑ v : Fin G.size, indeg G v) + 1 = G.size + rank G := by
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin G.size))) rfl
      (fun v _ => (local_counts v).2.1)
    simpa [Finset.sum_add_distrib, ← Finset.sum_filter, rank] using h
  have out_sum : (∑ v : Fin G.size, outdeg G v) + z = 2*s + rank G := by
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin G.size))) rfl
      (fun v _ => (local_counts v).2.2)
    simpa [Finset.sum_add_distrib, ← Finset.sum_filter, rank, z, hybridSinks, s,
      mul_comm] using h
  have hd := degree_balance G
  change G.size + 1 = 2*n + 2*rank G + z
  omega

theorem vertex_bound {n : ℕ} {N : Net n} (h : valid N) :
    N.core.size ≤ 2*n+3*rank N.core := by
  rcases h with ⟨hn, hs, _⟩ | ⟨hD, hN, hL⟩
  · omega
  · have hf := exact_vertex_count hD hN hL
    have hz : (hybridSinks N.core).card ≤ rank N.core := by
      apply Finset.card_le_card
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
    omega

end GeneratorEnumeration
