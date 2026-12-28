module

public import SignedParsimony.Pairs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {E : Energy} {p x : Assignment} {U : Finset ℕ} {e : Arc}

def pinnedPart (E : Energy) (U : Finset ℕ) (p : Assignment) (e : Arc) : ℤ :=
  if e.1 ∈ U ∧ e.2 ∈ U then E.weight e * delta p e else 0

def incidence (E : Energy) (U : Finset ℕ) (p : Assignment) (e : Arc) (v : ℕ) (b : Bool) : ℤ :=
  if e.1 ∈ U then
    if v = e.2 then (if p e.1 = b then 0 else E.weight e) else 0
  else if e.2 ∈ U then
    if v = e.1 then (if b = p e.2 then 0 else E.weight e) else 0
  else 0

def pin (E : Energy) (U : Finset ℕ) (p : Assignment) : Energy where
  vertices := E.vertices \ U
  unary v b := E.unary v b + ∑ e ∈ E.edges, incidence E U p e v b
  weight := E.weight
  offset := E.offset + (∑ v ∈ U, E.unary v (p v)) + ∑ e ∈ E.edges, pinnedPart E U p e

lemma pin_edge : e ∈ (pin E U p).edges ↔ e ∈ E.edges ∧ (e.1 ∉ U ∧ e.2 ∉ U) := by
  simp only [edge_mem,pin,pair_mem,mem_sdiff]
  tauto

lemma pin_eval_edge (he : e ∈ E.edges) (hx : agreeOn U x p) :
    E.weight e * delta x e =
      pinnedPart E U p e + (∑ v ∈ E.vertices \ U, incidence E U p e v (x v)) +
      if e.1 ∉ U ∧ e.2 ∉ U then E.weight e * delta x e else 0 := by
  obtain ⟨⟨hl,hr⟩,_⟩ := pair_mem.mp (edge_mem.mp he).1
  by_cases a : e.1 ∈ U
  · by_cases b : e.2 ∈ U
    · simp [pinnedPart,incidence,a,b,delta_mul,hx _ a,hx _ b]
    simp [pinnedPart,incidence,a,b,hr,delta_mul,hx _ a]
  by_cases b : e.2 ∈ U
  · simp [pinnedPart,incidence,a,b,hl,delta_mul,hx _ b]
  simp [pinnedPart,incidence,a,b]

lemma pin_eval (hu : U ⊆ E.vertices) (hx : agreeOn U x p) :
    E.eval x = (pin E U p).eval x := by
  have he : (pin E U p).edges = E.edges.filter (fun e => e.1 ∉ U ∧ e.2 ∉ U) := by
    ext
    rw [pin_edge,mem_filter]
  have hv : (∑ v ∈ E.vertices, E.unary v (x v)) =
      (∑ v ∈ E.vertices \ U, E.unary v (x v)) + ∑ v ∈ U, E.unary v (p v) := by
    rw [← sum_sdiff (f:=fun v => E.unary v (x v)) hu]
    congr 1
    exact sum_congr rfl fun i hi => by rw [hx i hi]
  have ht := sum_congr (s₁:=E.edges) rfl fun e h => pin_eval_edge h hx
  rw [eval_edges,eval_edges,he,sum_filter,hv,ht]
  simp only [pin,sum_add_distrib]
  rw [sum_comm (s:=E.vertices \ U) (t:=E.edges)]
  ring

/-- `thm:fpt` -/
theorem branch_on_vertices (E : Energy) (U : Finset ℕ) (hu : U ⊆ E.vertices)
    (p : Assignment) (hp : ∀ e ∈ E.edges, e.1 ∉ U → e.2 ∉ U →
      (p e.1 ≠ p e.2 ↔ E.weight e < 0)) (pinned : Assignment) :
    ∃ H : Energy, Balanced H ∧ H.vertices = E.vertices \ U ∧
      ∀ x, agreeOn U x pinned → E.eval x = H.eval x := by
  refine ⟨pin E U pinned,⟨p,?_⟩,rfl,fun _ hx => pin_eval hu hx⟩
  intro e he
  obtain ⟨h,l,r⟩ := pin_edge.mp he
  exact hp _ h l r

/-- `thm:fpt` -/
theorem branch_on_balance_deletion (E : Energy) (D : Finset Arc) (hD : D ⊆ E.edges)
    (hbalance : Balanced (removeEdges E D)) :
    ∃ U : Finset ℕ, U ⊆ E.vertices ∧ U.card ≤ D.card ∧
      ∀ pinned : Assignment, ∃ H : Energy, Balanced H ∧ H.vertices = E.vertices \ U ∧
        ∀ x, agreeOn U x pinned → E.eval x = H.eval x := by
  obtain ⟨p,hp⟩ := hbalance
  let U := D.image Prod.fst
  have hu : U ⊆ E.vertices := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exact (pair_mem.mp (edge_mem.mp (hD he)).1).1.1
  refine ⟨U,hu,card_image_le,fun pinned => branch_on_vertices E U hu p ?_ pinned⟩
  intro e he hn _
  have ne : e ∉ D := fun h => hn (mem_image.mpr ⟨_,h,rfl⟩)
  have hs : e ∈ (removeEdges E D).edges := by
    rw [edge_mem]
    simpa [removeEdges,ne] using edge_mem.mp he
  simpa [removeEdges,ne] using hp e hs

end SignedParsimony
