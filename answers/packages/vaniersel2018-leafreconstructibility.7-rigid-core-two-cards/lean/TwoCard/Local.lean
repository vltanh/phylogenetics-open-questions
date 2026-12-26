import TwoCard.Defs

namespace TwoCard

@[simp] theorem delta_self (a : ℕ) : delta a a = 1 := by simp [delta]

theorem edge_swap (a b : ℕ) : edge a b = edge b a := by
  funext u v
  simp [edge, add_comm]

theorem edge_symmetric (a b u v : ℕ) : edge a b u v = edge a b v u := by
  unfold edge
  ring

theorem edge_off (a b u v : ℕ) (hu : u ≠ a ∧ u ≠ b) :
    edge a b u v = 0 := by simp [edge, delta, hu.1, hu.2]

theorem erase_comm (G : Graph) (S T : Finset ℕ) :
    erase (erase G S) T = erase (erase G T) S := by
  apply Graph.ext
  · ext v
    simp [erase, and_left_comm, and_comm]
  · intro u v
    by_cases hs : u ∈ S ∨ v ∈ S <;>
      by_cases ht : u ∈ T ∨ v ∈ T <;> simp [erase, hs, ht]

theorem triple_distinct {G : Graph} {p x a b : ℕ} (h : Triple G p x a b) :
    p ≠ x ∧ p ≠ a ∧ p ≠ b ∧ x ≠ a ∧ x ≠ b ∧ a ≠ b := by
  simpa [List.nodup_cons, and_assoc] using h.1

/-- Inversion of ordinary leaf removal, before any suppression. -/
theorem restore_leaf {G : Graph} {x p : ℕ} (hs : Symmetric G)
    (h : Leaf G x p) : G = attach (erase G {x}) p x := by
  rcases h with ⟨hx, hp, hxp, row⟩
  apply Graph.ext
  · ext v
    simp [attach, erase]
    by_cases h : v = x <;> simp_all
  · intro u v
    by_cases hu : u = x
    · subst u
      rw [row]
      simp [attach, erase, edge, delta, hxp, eq_comm]
    · by_cases hv : v = x
      · subst v
        rw [hs, row]
        simp [attach, erase, edge, delta, hxp, eq_comm]
      · simp [attach, erase, edge, delta, hu, hv]

/-- The raw binary-card equation really inverts to edge insertion.
No transport, uniqueness, or reconstruction property is a premise. -/
theorem binary_inverse {G C : Graph} {x : ℕ} (hs : Symmetric G)
    (d : LeafDeletion G x C) :
    G = insertEdge C d.left d.right d.parent x := by
  rcases d with ⟨p, a, b, hx, ht, hc⟩
  rcases triple_distinct ht with ⟨hpx, hpa, hpb, hxa, hxb, hab⟩
  rcases hx with ⟨hxv, hpv, hxp, rowx⟩
  subst C
  apply Graph.ext
  · ext v
    simp [insertEdge, rawCard]
    by_cases h : v = x <;> by_cases k : v = p <;> simp_all
  · intro u v
    by_cases hux : u = x
    · subst u
      rw [rowx]
      simp [insertEdge, rawCard, erase, edge, delta, hpx,
        hxa, hxb, eq_comm]
    · by_cases hup : u = p
      · subst u
        rw [ht.2.2]
        simp [insertEdge, rawCard, erase, edge, delta, hpa, hpb,
          hxp, eq_comm]
        ring
      · by_cases hvx : v = x
        · subst v
          rw [hs, rowx]
          simp [insertEdge, rawCard, erase, edge, delta, hup,
            hpx, hxa, hxb, Ne.symm hup, eq_comm]
        · by_cases hvp : v = p
          · subst v
            rw [hs, ht.2.2]
            simp [insertEdge, rawCard, erase, edge, delta, hux,
              hpa, hpb, hxp, Ne.symm hup, Ne.symm hux, eq_comm] <;> try ring
          · simp [insertEdge, rawCard, erase, edge, delta, hux, hup, hvx, hvp]

theorem deletion_fresh {G C : Graph} {x : ℕ} (d : LeafDeletion G x C) :
    x ∉ C.vertices ∧ d.parent ∉ C.vertices := by
  rw [show C.vertices = _ from congrArg Graph.vertices d.card]
  simp [rawCard]

/-- If the target card is simple, the edge created by suppression is absent
from the original graph. -/
theorem simple_card_insertion {G C : Graph} {x : ℕ}
    (hg : Simple G) (hc : Simple C) (d : LeafDeletion G x C) :
    EdgeInsertion C d.left d.right d.parent x := by
  rcases triple_distinct d.triple with ⟨hpx, hpa, hpb, hxa, hxb, hab⟩
  have hav : d.left ∈ G.vertices := d.triple.2.1 (by simp)
  have hbv : d.right ∈ G.vertices := d.triple.2.1 (by simp)
  have hcoef : C.arc d.left d.right = G.arc d.left d.right + 1 := by
    rw [show C.arc = _ from congrArg Graph.arc d.card]
    simp [rawCard, erase, edge, delta, hpa, hpb, hxa, hxb, hab, eq_comm]
  have he : C.arc d.left d.right = 1 := by
    have hn := (hg.2.2.1 d.left d.right).1
    have hu := (hc.2.2.1 d.left d.right).2
    omega
  refine ⟨?_, ?_, he, hab, (deletion_fresh d).2, (deletion_fresh d).1, hpx⟩
  · rw [show C.vertices = _ from congrArg Graph.vertices d.card]
    simpa [rawCard, hpa, hxa, eq_comm] using hav
  · rw [show C.vertices = _ from congrArg Graph.vertices d.card]
    simpa [rawCard, hpb, hxb, eq_comm] using hbv

theorem insertion_symmetric {C : Graph} (h : Symmetric C) (a b p x : ℕ) :
    Symmetric (insertEdge C a b p x) := by
  intro u v
  simp only [insertEdge]
  rw [h u v, edge_symmetric a b u v, edge_symmetric a p u v,
    edge_symmetric p b u v, edge_symmetric p x u v]

/-- Fresh-edge insertion has precisely the stated new leaf and parent. -/
theorem inserted_neighbourhoods {C : Graph} {a b p x : ℕ}
    (hc : Supported C) (g : EdgeInsertion C a b p x) :
    Leaf (insertEdge C a b p x) x p ∧
      Triple (insertEdge C a b p x) p x a b := by
  have hpa : p ≠ a := by intro h; exact g.p_fresh (h.symm ▸ g.a_mem)
  have hpb : p ≠ b := by intro h; exact g.p_fresh (h.symm ▸ g.b_mem)
  have hxa : x ≠ a := by intro h; exact g.x_fresh (h.symm ▸ g.a_mem)
  have hxb : x ≠ b := by intro h; exact g.x_fresh (h.symm ▸ g.b_mem)
  constructor
  · refine ⟨by simp [insertEdge], by simp [insertEdge], Ne.symm g.px_ne, ?_⟩
    intro v
    have hz := hc x v (Or.inl g.x_fresh)
    simp [insertEdge, hz, edge, delta, g.px_ne, Ne.symm hxa, Ne.symm hxb, eq_comm]
  · refine ⟨?_, ?_, ?_⟩
    · simp [List.nodup_cons, g.px_ne, hpa, hpb, hxa, hxb, g.ends_ne]
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · simp [insertEdge]
      · exact Finset.mem_union_left _ g.a_mem
      · exact Finset.mem_union_left _ g.b_mem
    · intro v
      have hz := hc p v (Or.inl g.p_fresh)
      simp [insertEdge, hz, edge, delta, g.px_ne, hpa, hpb]
      ring

theorem inserted_card {C : Graph} {a b p x : ℕ}
    (hc : Supported C) (g : EdgeInsertion C a b p x) :
    rawCard (insertEdge C a b p x) x p a b = C := by
  have hpa : p ≠ a := by intro h; exact g.p_fresh (h.symm ▸ g.a_mem)
  have hpb : p ≠ b := by intro h; exact g.p_fresh (h.symm ▸ g.b_mem)
  have hxa : x ≠ a := by intro h; exact g.x_fresh (h.symm ▸ g.a_mem)
  have hxb : x ≠ b := by intro h; exact g.x_fresh (h.symm ▸ g.b_mem)
  apply Graph.ext
  · ext v
    by_cases hx : v = x
    · subst v; simp [rawCard, g.x_fresh]
    by_cases hp : v = p
    · subst v; simp [rawCard, g.p_fresh]
    simp [rawCard, insertEdge, hx, hp]
  · intro u v
    by_cases hu : u = x ∨ u = p
    · rcases hu with hu | hu <;> subst u
      · have hz := hc x v (Or.inl g.x_fresh)
        simp [rawCard, erase, edge, delta, hz, hxa, hxb]
      · have hz := hc p v (Or.inl g.p_fresh)
        simp [rawCard, erase, edge, delta, hz, hpa, hpb]
    · by_cases hv : v = x ∨ v = p
      · rcases hv with hv | hv <;> subst v
        · have hz := hc u x (Or.inr g.x_fresh)
          simp [rawCard, erase, edge, delta, hz, Ne.symm hxa, Ne.symm hxb, eq_comm]
        · have hz := hc u p (Or.inr g.p_fresh)
          simp [rawCard, erase, edge, delta, hz, Ne.symm hpa, Ne.symm hpb, eq_comm]
      · simp only [not_or] at hu hv
        simp [rawCard, erase, insertEdge, edge, delta, hu.1, hu.2, hv.1, hv.2]

def insertionDeletion {C : Graph} {a b p x : ℕ}
    (hc : Supported C) (g : EdgeInsertion C a b p x) :
    LeafDeletion (insertEdge C a b p x) x C where
  parent := p
  left := a
  right := b
  leaf := (inserted_neighbourhoods hc g).1
  triple := (inserted_neighbourhoods hc g).2
  card := (inserted_card hc g).symm

end TwoCard
