module

public import FullTreeClosure.CubicDefs
public import FullTreeClosure.Traps
public import FullTreeClosure.Plant

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

open FullTreeClosureDraft.Cubic

variable {V : Type*} [DecidableEq V] {G : Cubic V} {B : Finset V}
    {S : Finset (V × Bool)}

lemma lift_cover (h : G.Cover B) : G.circuit.Hits (B.image main) := by
  intro T hn parents
  have next (v : V) (t : aux v ∈ T) : ∃ w, G.Adj v w ∧ main w ∈ T := by
    obtain ⟨j,hj⟩ := parents (aux v) t
    cases j with
    | false => exact ⟨_,.inr (.inl rfl),hj⟩
    | true => exact ⟨_,.inr (.inr rfl),hj⟩
  obtain ⟨v,hv⟩ : ∃ v, main v ∈ T := by
    obtain ⟨⟨v,_|_⟩,t⟩ := hn
    · exact ⟨v,t⟩
    obtain ⟨w,_,hw⟩ := next v t
    exact ⟨w,hw⟩
  obtain ⟨w,e,hw⟩ : ∃ w, G.Adj v w ∧ main w ∈ T := by
    obtain ⟨j,hj⟩ := parents _ hv
    cases j with
    | false => exact ⟨_,.inl rfl,hj⟩
    | true => exact next v hj
  rcases h v w e with k|k
  · exact ⟨_,mem_image_of_mem _ k,hv⟩
  exact ⟨_,mem_image_of_mem _ k,hw⟩

lemma project_cover (h : G.circuit.Hits S) : G.Cover (S.image Prod.fst) := by
  intro v w e
  let L (u : V) := u = v ∨ u = w
  let T : Set (V × Bool) := {z | L z.1 ∧ (z.2 = false ∨ L (G.b z.1) ∨ L (G.c z.1))}
  have main_mem {u : V} (k : L u) : main u ∈ T := ⟨k,.inl rfl⟩
  have link (u : V) (k : L u) : ∃ j, G.circuit.pred (main u) j ∈ T := by
    obtain ⟨x,hx,f⟩ : ∃ x, L x ∧ G.Adj u x := by
      rcases k with rfl|rfl
      · exact ⟨w,.inr rfl,e⟩
      exact ⟨v,.inl rfl,G.symm _ _ e⟩
    rcases f with rfl|rfl|rfl
    · exact ⟨false,main_mem hx⟩
    · exact ⟨true,⟨k,.inr (.inl hx)⟩⟩
    exact ⟨true,⟨k,.inr (.inr hx)⟩⟩
  have parents : ∀ z ∈ T, ∃ j, G.circuit.pred z j ∈ T := by
    rintro ⟨u,_|_⟩ hu
    · exact link u hu.1
    rcases hu.2 with f|f|f
    · contradiction
    · exact ⟨false,main_mem f⟩
    exact ⟨true,main_mem f⟩
  obtain ⟨z,hz,t⟩ := h T ⟨main v,main_mem (.inl rfl)⟩ parents
  have hm : z.1 ∈ S.image Prod.fst := mem_image_of_mem _ hz
  rcases t.1 with k|k
  · exact .inl (k ▸ hm)
  exact .inr (k ▸ hm)

variable [Fintype V]

/-- `thm:hard` Projection recovers a vertex cover from any subset with the required plus closure. -/
theorem cover_lower (G : Cubic V) (A : Finset (Comparison (Circuit.Leaf (V × Bool))))
    (h : Same G.order A) :
    G.Cover (decode A) ∧ 4 * Fintype.card V + (decode A).card ≤ A.card := by
  obtain ⟨k,b⟩ := decode_circuit G.circuit A h
  refine ⟨project_cover (G:=G) k,?_⟩
  have c : (decode A).card ≤ (Circuit.selected A).card := card_image_le
  rw [Fintype.card_prod,Fintype.card_bool] at b
  omega

/-- `thm:hard` A cover yields a faithful generator at the same additive offset. -/
theorem cover_upper [Nonempty V] (G : Cubic V) (B : Finset V) (h : G.Cover B) :
    Generates G.order (G.encode B) ∧ (G.encode B).card = 4 * Fintype.card V + B.card := by
  obtain ⟨g,k⟩ := encode_circuit G.circuit _ (lift_cover h)
  have hi : Function.Injective (main (V:=V)) := fun _ _ e => congrArg Prod.fst e
  rw [Fintype.card_prod,Fintype.card_bool,card_image_of_injective _ hi] at k
  refine ⟨g,?_⟩
  unfold encode
  omega

/-- `thm:hard` Cubic Vertex Cover reduces to the full-order generator problem. -/
theorem cubic_reduction [Nonempty V] (G : Cubic V) (k : ℕ) :
    (∃ B, G.Cover B ∧ B.card ≤ k) ↔
    ∃ A, Generates G.order A ∧ A.card ≤ 4 * Fintype.card V + k := by
  constructor
  · rintro ⟨B,h,b⟩
    obtain ⟨g,t⟩ := cover_upper G B h
    exact ⟨_,g,t.le.trans (Nat.add_le_add_left b _)⟩
  rintro ⟨A,g,t⟩
  obtain ⟨h,b⟩ := cover_lower G A g.2
  exact ⟨_,h,by omega⟩

end FullTreeClosureDraft.Proof
