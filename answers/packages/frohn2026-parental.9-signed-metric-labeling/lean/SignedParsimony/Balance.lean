module

public import SignedParsimony.Submodular

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {E : Energy} {x y p : Assignment}

lemma eval_agree (h : agreeOn E.vertices x y) : E.eval x = E.eval y := by
  rw [eval_pairs,eval_pairs]
  congr 1
  · congr 1
    exact sum_congr rfl fun v hv => congrArg _ (h _ hv)
  apply sum_congr rfl
  intro e he
  obtain ⟨⟨hu,hv⟩,_⟩ := pair_mem.mp he
  rw [delta,delta,h _ hu,h _ hv]

def unaryShift (E : Energy) (v : ℕ) : ℤ := min (E.unary v false) (E.unary v true)

def switched (E : Energy) (p : Assignment) : Energy where
  vertices := E.vertices
  weight e := |E.weight e|
  offset := 0
  unary v b := E.unary v ((p v).xor b) - unaryShift E v

def compensate (E : Energy) : ℤ :=
  E.offset + (∑ v ∈ E.vertices, unaryShift E v) +
    ∑ e ∈ pairs E.vertices, min (E.weight e) 0

lemma switched_pair (hp : ∀ e ∈ E.edges, (p e.1 ≠ p e.2 ↔ E.weight e < 0))
    (e : Arc) (he : e ∈ pairs E.vertices) (x : Assignment) :
    E.weight e * delta (flipped p x) e =
      min (E.weight e) 0 + |E.weight e| * delta x e := by
  by_cases nz : E.weight e = 0
  · simp [nz]
  have hs := hp e (edge_mem.mpr ⟨he,nz⟩)
  by_cases h : p e.1 = p e.2
  · have le : 0 ≤ E.weight e := le_of_not_gt fun hn => hs.mpr hn h
    rw [min_eq_right le,abs_of_nonneg le,zero_add]
    unfold delta flipped
    rw [h]
    cases p e.2 <;> cases x e.1 <;> cases x e.2 <;> simp
  have le := (hs.mp h).le
  rw [min_eq_left le,abs_of_nonpos le]
  unfold delta flipped
  cases a : p e.1 <;> cases b : p e.2 <;> simp [a,b] at h <;>
    cases x e.1 <;> cases x e.2 <;> simp

lemma switched_eval (hp : ∀ e ∈ E.edges, (p e.1 ≠ p e.2 ↔ E.weight e < 0)) (x : Assignment) :
    E.eval (flipped p x) = compensate E + (switched E p).eval x := by
  have he := sum_congr (s₁:=pairs E.vertices) rfl (fun e h => switched_pair hp e h x)
  rw [eval_pairs,eval_pairs,he]
  simp only [compensate,switched,flipped,sum_sub_distrib,sum_add_distrib]
  ring

/-- `thm:balance` -/
theorem positive_switch (E : Energy) (h : Balanced E) :
    ∃ (p : Assignment) (H : Energy) (c : ℤ),
      H.vertices = E.vertices ∧ H.offset = 0 ∧
      (∀ e, H.weight e = |E.weight e|) ∧ (∀ v b, 0 ≤ H.unary v b) ∧
      ∀ x, E.eval (flipped p x) = c + H.eval x := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,switched E p,compensate E,rfl,rfl,fun _ => rfl,?_,switched_eval hp⟩
  intro v b
  unfold switched
  dsimp
  apply sub_nonneg.mpr
  unfold unaryShift
  cases ((p v).xor b)
  · exact min_le_left _ _
  exact min_le_right _ _

/-- `thm:balance` -/
theorem balanced_iff_metric_representation (E : Energy) :
    Balanced E ↔ MetricRepresentation E := by
  constructor
  · intro hb
    obtain ⟨p,H,c,hv,_,hw,hu,he⟩ := positive_switch E hb
    refine ⟨p,H,c,hv.ge,fun e _ => by rw [hw]; exact abs_nonneg _,fun v _ => hu v,?_⟩
    intro x
    refine ⟨⟨x,fun _ _ => rfl,he x⟩,?_⟩
    intro y h
    rw [he,eval_agree (E:=H) (x:=x) (y:=y) (by rw [hv]; exact h)]
  intro m
  obtain ⟨p,h⟩ := project_submodular m
  exact ⟨p,balancing_of_submodular h⟩

end SignedParsimony
