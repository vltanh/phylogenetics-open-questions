module
public import SmallDuplication.Ports

@[expose] public noncomputable section

namespace SmallDuplication
open scoped Classical

variable {v n : ℕ} {G : GeneTree v n}

private lemma total_degree (g : IsBinaryTree G) (x : Fin v) :
    (∑ u, (neighbours G u).card) + 2 = 2*v := by
  let up (u p : Fin v) : ℕ := if G.adjacent u p ∧ Side G p u x then 1 else 0
  have row (u : Fin v) : (∑ p, up u p) + (if u = x then 1 else 0) = 1 := by
    by_cases d : u = x
    · subst u
      have zero (p : Fin v) : up x p = 0 := by
        exact ite_eq_right fun h => g.away (g.rev h.1) h.2
      simp [zero]
    · obtain ⟨p, k, hp⟩ := g.port d
      have single : (∑ q, up u q) = up u p := by
        apply Finset.sum_eq_single p
        · exact fun q _ hq => ite_eq_right fun h => hq (g.port_unique h.1 k h.2 hp)
        · simp
      rw [single, ite_eq_right d]
      simp [up, k, hp]
  have sumRows : (∑ u, ∑ p, up u p) + 1 = v := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => row u)
    simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using h
  have pair (u p : Fin v) : (if G.adjacent u p then 1 else 0) = up u p + up p u := by
    by_cases k : G.adjacent u p
    · rcases g.cover k x with s|s
      · have neg : ¬ Side G p u x := g.excl k s
        simp [up, k, g.rev k, s, neg]
      · have neg : ¬ Side G u p x := g.excl (g.rev k) s
        simp [up, k, g.rev k, s, neg]
    · have kr : ¬ G.adjacent p u := fun h => k (g.rev h)
      simp [up, k, kr]
  have degree (u : Fin v) : (neighbours G u).card = ∑ p, (up u p + up p u) := by
    rw [neighbours, Finset.card_filter]
    exact Finset.sum_congr rfl fun p _ => pair u p
  have flip : (∑ u, ∑ p, up p u) = ∑ p, ∑ u, up p u := Finset.sum_comm
  simp only [degree, Finset.sum_add_distrib, flip]
  omega

lemma IsBinaryTree.internal_count (g : IsBinaryTree G) (x : Fin v) :
    (Finset.univ.filter fun u => G.label u = none).card + 2 =
    (Finset.univ.filter fun u => (G.label u).isSome).card := by
  let leaf (u : Fin v) : ℕ := if (G.label u).isSome then 1 else 0
  let inner (u : Fin v) : ℕ := if G.label u = none then 1 else 0
  have status (u : Fin v) : leaf u + inner u = 1 := by
    cases h : G.label u <;> simp [leaf, inner, h]
  have parts : (∑ u, leaf u) + (∑ u, inner u) = v := by
    rw [← Finset.sum_add_distrib]
    simp [status]
  have degree (u : Fin v) : (neighbours G u).card = leaf u + 3 * inner u := by
    rw [g.degree]
    cases h : G.label u <;> simp [leaf, inner, h]
  have total := total_degree g x
  simp only [degree, Finset.sum_add_distrib, ← Finset.mul_sum] at total
  rw [Finset.card_filter, Finset.card_filter]
  change (∑ u, inner u) + 2 = ∑ u, leaf u
  omega

private lemma leaf_faces (g : IsBinaryTree G) (e : Edge G) {u p : Fin v}
    (adj : G.adjacent u p) (leaf : G.label u ≠ none) : FacesRoot e u p := by
  refine ⟨adj, ?_⟩
  split
  next h =>
    have k : G.adjacent u e.val.2 := by rw [h]; exact e.property
    by_contra ne
    exact leaf (g.branch adj k ne)
  next h => exact g.flip adj fun here => h (g.leaf_single adj leaf here)

private lemma internal_ancestor (g : IsBinaryTree G) (e : Edge G) {a u : Fin v}
    (ha : G.label a = none) (anc : Ancestor e (some u) (some a)) : G.label u = none := by
  rcases anc with h | h | ⟨y,w,z,hy,_,adj,away,_⟩
  · cases h
  · exact Option.some.inj h ▸ ha
  · cases Option.some.inj hy
    by_contra h
    exact away (leaf_faces g e adj h)

lemma class_bound (g : IsBinaryTree G) (e : Edge G) (Q : Quartet n) (s : Split) :
    (classes e Q s).card + 1 ≤ (Finset.univ.filter fun u => (G.label u).isSome).card := by
  let I := Finset.univ.filter fun u => G.label u = none
  have sub : classes e Q s ⊆ insert none (I.image some) := by
    rintro (_|u) hu
    · exact Finset.mem_insert_self _ _
    obtain ⟨q,a,b,_,_,_,ha,_,anc⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, internal_ancestor g e ha.1 anc.1⟩, rfl⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have hi : (I.image some).card ≤ I.card := Finset.card_image_le
  have count : I.card + 2 = _ := g.internal_count e.val.1
  omega

theorem score_bound {n : ℕ} (F : Family n) (r : Option (Edge F.tree))
    (hr : AllowedRoot F r) (Q : Quartet n) (s : Split) :
    score F r Q s ≤ (leafCount F : ℝ) := by
  cases r with
  | none => simp [score]
  | some e =>
    change IsBinaryTree F.tree ∧ RootMinimum e at hr
    change ((classes e Q s).card : ℝ) ≤ (leafCount F : ℝ)
    exact Nat.cast_le.mpr (Nat.le_of_succ_le (class_bound hr.1 e Q s))

theorem margin_bound {n : ℕ} (F : Family n) (hle : leafCount F ≤ pureCount F)
    (Q : Quartet n) (S : Quartet n → Split) (b : Split)
    (r : Option (Edge F.tree)) (hr : AllowedRoot F r) :
    -(pureCount F : ℝ) ≤ margin F r S Q b := by
  have nonneg : 0 ≤ score F r Q (S Q) := by cases r <;> simp [score]
  have bound := (score_bound F r hr Q b).trans (Nat.cast_le.mpr hle)
  unfold margin
  linarith only [bound, nonneg]

end SmallDuplication
