module

public import BipartitionLift.Graphs

@[expose] public section

open Finset
open scoped Classical

namespace BipartitionLift

private theorem list_orders_agree {A : Type} (f g : A → ℕ) {u v : A} {p : List A}
    (hf : p.Pairwise (fun a b => f a < f b)) (hg : p.Pairwise (fun a b => g a < g b))
    (hu : u ∈ p) (hv : v ∈ p) : f u < f v ↔ g u < g v := by
  induction p with
  | nil => cases hu
  | cons w p ih =>
    obtain ⟨fh, ft⟩ := List.pairwise_cons.mp hf
    obtain ⟨gh, gt⟩ := List.pairwise_cons.mp hg
    rcases List.mem_cons.mp hu with rfl | hut
    · rcases List.mem_cons.mp hv with rfl | hv
      · simp
      · exact ⟨fun _ => gh v hv, fun _ => fh v hv⟩
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨fun h => (Nat.not_lt_of_ge (fh u hut).le h).elim,
          fun h => (Nat.not_lt_of_ge (gh u hut).le h).elim⟩
      · exact ih ft gt hut hv

private theorem path_pairwise_rank {n : ℕ} {G : Network n} {u v : G.Vertex}
    {p : List G.Vertex} (hp : G.path u v p)
    (rank : G.Vertex → ℕ) (hrank : ∀ u v, G.arc u v = true → rank u < rank v) :
    p.Pairwise (fun a b => rank a < rank b) := by
  let _ : Trans (fun a b : G.Vertex => rank a < rank b)
      (fun a b => rank a < rank b) (fun a b => rank a < rank b) :=
    ⟨fun ha hb => Nat.lt_trans ha hb⟩
  exact (hp.2.2.imp hrank).pairwise

theorem visible_order_preserved {n : ℕ} {G H : Network n} (hG : G.Valid)
    {f : G.Vertex ≃ H.Vertex} (ha : PreservesArcs G H f)
    {rG : G.Vertex → ℕ} {rH : H.Vertex → ℕ}
    (hrG : TopologicalOrder G rG) (hrH : TopologicalOrder H rH)
    {u v : G.Vertex} (hs : G.strictCluster u = G.strictCluster v)
    (hv : (G.strictCluster v).Nonempty) :
    rG u < rG v ↔ rH (f u) < rH (f v) := by
  obtain ⟨i, hi⟩ := hv
  have hu : i ∈ G.strictCluster u := hs ▸ hi
  obtain ⟨p, hp⟩ := hG.1 (G.label i)
  have hu' := (mem_filter.mp hu).2 p hp
  have hv' := (mem_filter.mp hi).2 p hp
  exact list_orders_agree rG (rH ∘ f) (path_pairwise_rank hp rG hrG.2)
    (path_pairwise_rank hp (rH ∘ f) (fun a b h => hrH.2 _ _ ((ha a b).symm.trans h))) hu' hv'

theorem isomorphism_iff_anchored_candidate {n : ℕ} (G H : Network n)
    (hG : G.Valid) (_hH : H.Valid) (rG : G.Vertex → ℕ) (rH : H.Vertex → ℕ)
    (hrG : TopologicalOrder G rG) (hrH : TopologicalOrder H rH) :
    Isomorphic G H ↔ ∃ f : G.Vertex ≃ H.Vertex,
      RespectsAlignment G H rG rH f ∧ KeepsMarks G H f ∧ PreservesArcs G H f := by
  constructor
  · rintro ⟨f, hm, ha⟩
    have hp (v : G.Vertex) : G.profile v = H.profile (f v) :=
      Prod.ext (cluster_preserved hm ha v) (strict_cluster_preserved hm ha v)
    refine ⟨f, fun v => ⟨hp v, ?_⟩, hm, ha⟩
    intro hv
    unfold Network.classRank
    rw [← card_map (f := f.toEmbedding)]
    apply congrArg Finset.card
    apply Finset.ext
    intro w
    simp only [mem_map_equiv, mem_filter, mem_univ, true_and]
    have hpw := hp (f.symm w)
    rw [f.apply_symm_apply] at hpw
    rw [hpw, hp v]
    constructor
    · rintro ⟨he, hlt⟩
      have hh : G.profile (f.symm w) = G.profile v := hpw.trans (he.trans (hp v).symm)
      have hclaim := visible_order_preserved hG ha hrG hrH (congrArg Prod.snd hh) hv
      exact ⟨he, by simpa only [f.apply_symm_apply] using hclaim.mp hlt⟩
    · rintro ⟨he, hlt⟩
      have hh : G.profile (f.symm w) = G.profile v := hpw.trans (he.trans (hp v).symm)
      have hclaim := visible_order_preserved hG ha hrG hrH (congrArg Prod.snd hh) hv
      exact ⟨he, hclaim.mpr (by simpa only [f.apply_symm_apply] using hlt)⟩
  · rintro ⟨f, _, hm, ha⟩
    exact ⟨f, hm, ha⟩

end BipartitionLift
