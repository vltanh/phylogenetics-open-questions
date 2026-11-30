module

public import Mathlib.Tactic

@[expose] public section

namespace CaterpillarProjection

variable {V : Type*}

/-- Triple arrays annihilating the centred quartet-to-betweenness projection. -/
structure Annihilates (H : V → V → V → ℚ) : Prop where
  sym : ∀ a b c, H a b c = H a c b
  three : ∀ a b c, [a,b,c].Nodup → H a b c + H b a c + H c a b = 0
  four : ∀ a b c d, [a,b,c,d].Nodup →
    H a c d + H b c d + H c a b + H d a b = 0

def edge (H : V → V → V → ℚ) (a b c d : V) :=
  (H a b c + H a b d - H a c d)/2

theorem edge_helpers_swap (H : V → V → V → ℚ) (h : Annihilates H) (a b c d : V) :
    edge H a b c d = edge H a b d c := by
  unfold edge
  rw [h.sym a d c]
  ring

macro "distinct_labels" : tactic => `(tactic| (simp_all [List.nodup_cons] <;> aesop))

theorem edge_antisym (H : V → V → V → ℚ) (h : Annihilates H)
    (a b c d : V) (hd : [a,b,c,d].Nodup) :
    edge H a b c d + edge H b a c d = 0 := by
  unfold edge
  linear_combination (h.three a b c (by distinct_labels) +
    h.three a b d (by distinct_labels) - h.four a b c d hd) / 2

theorem edge_represents (H : V → V → V → ℚ) (h : Annihilates H) (a b c d : V) :
    edge H a b c d + edge H a c b d = H a b c := by
  unfold edge
  rw [h.sym a c b]
  ring

/-- Five-label elimination guarantees that the reconstructed edge weight has no
dependence on the particular helpers chosen to recover it. -/
theorem five_identity (H : V → V → V → ℚ) (h : Annihilates H) (a b c d e : V)
    (hd : [a,b,c,d,e].Nodup) : H a b d - H a c d = H a b e - H a c e := by
  linear_combination (norm := ring)
    (2 * h.three a b d (by distinct_labels) - 2 * h.three a c d (by distinct_labels) +
     h.three b c d (by distinct_labels) + h.three b c e (by distinct_labels) +
     2 * h.three b d e (by distinct_labels) - h.four a b c d (by distinct_labels) +
     h.four a c b d (by distinct_labels) + h.four a b c e (by distinct_labels) -
     h.four a c b e (by distinct_labels) - h.four a b d e (by distinct_labels) -
     2 * h.four a d b e (by distinct_labels) + h.four a c d e (by distinct_labels) +
     2 * h.four a d c e (by distinct_labels) - h.four b c d e (by distinct_labels) -
     2 * h.four b d c e (by distinct_labels)) / 3

theorem edge_keep_helper (H : V → V → V → ℚ) (h : Annihilates H) (a b c d e : V)
    (h₁ : [a,b,c,d].Nodup) (h₂ : [a,b,c,e].Nodup) :
    edge H a b c d = edge H a b c e := by
  by_cases eq : d=e
  · simp [eq]
  · have id := five_identity H h a b c d e (by distinct_labels)
    unfold edge
    linarith

theorem edge_independent (H : V → V → V → ℚ) (h : Annihilates H) (a b c d y z : V)
    (h₁ : [a,b,c,d].Nodup) (h₂ : [a,b,y,z].Nodup) :
    edge H a b c d = edge H a b y z := by
  by_cases e : c=y
  · subst y
    exact edge_keep_helper H h _ _ _ _ _ h₁ h₂
  · have h₃ : [a,b,c,y].Nodup := by distinct_labels
    calc
      _ = edge H a b c y := edge_keep_helper H h _ _ _ _ _ h₁ h₃
      _ = edge H a b y c := edge_helpers_swap H h _ _ _ _
      _ = _ := edge_keep_helper H h _ _ _ _ _ (by distinct_labels) h₂

theorem all_edge_potentials (H : V → V → V → ℚ) (h : Annihilates H)
    (enough : ∀ a b : V, a ≠ b → ∃ c d, [a,b,c,d].Nodup)
    (fourth : ∀ a b c : V, [a,b,c].Nodup → ∃ d, [a,b,c,d].Nodup) :
    ∃ u : V → V → ℚ, (∀ a b, u a b = -u b a) ∧
      ∀ a b c, [a,b,c].Nodup → H a b c = u a b + u a c := by
  classical
  have helpers : ∀ a b : V, ∃ c d, a ≠ b → [a,b,c,d].Nodup := by
    intro a b
    by_cases hab : a=b
    · exact ⟨a, a, fun bad => (bad hab).elim⟩
    · obtain ⟨c,d,hcd⟩ := enough a b hab
      exact ⟨c,d, fun _ => hcd⟩
  choose C D valid using helpers
  let u := fun a b => if a=b then 0 else edge H a b (C a b) (D a b)
  have recover (a b c d : V) (good : [a,b,c,d].Nodup) : u a b = edge H a b c d := by
    have ne : a ≠ b := by distinct_labels
    simp [u, ne]
    exact edge_independent H h _ _ _ _ _ _ (valid a b ne) good
  refine ⟨u, ?_, ?_⟩
  · intro a b
    by_cases eq : a=b
    · simp [eq,u]
    · obtain ⟨c,d,good⟩ := enough a b eq
      rw [recover a b c d good, recover b a c d (by distinct_labels)]
      linarith [edge_antisym H h a b c d good]
  · intro a b c ht
    obtain ⟨d,good⟩ := fourth _ _ _ ht
    rw [recover a b c d good, recover a c b d (by distinct_labels)]
    exact (edge_represents H h _ _ _ _).symm

/-- Conversely antisymmetric edge potentials annihilate all four-set contrasts. -/
theorem potentials_annihilate (u : V → V → ℚ) (anti : ∀ a b, u a b = -u b a) :
    Annihilates (fun a b c => u a b + u a c) where
  sym a b c := add_comm _ _
  three a b c _ := by linarith [anti a b, anti a c, anti b c]
  four a b c d _ := by linarith [anti a c, anti a d, anti b c, anti b d]

/-- Three helpers at an endpoint determine the edge coefficient uniquely. -/
theorem edge_injectivity (u v : V → V → ℚ)
    (enough : ∀ a b : V, a ≠ b → ∃ c d, [a,b,c,d].Nodup)
    (same : ∀ a b c, [a,b,c].Nodup → u a b + u a c = v a b + v a c)
    (a b : V) (hab : a ≠ b) : u a b = v a b := by
  obtain ⟨c,d,hd⟩ := enough a b hab
  linarith [same a b c (by distinct_labels), same a b d (by distinct_labels),
    same a c d (by distinct_labels)]

private theorem triples_of_three (a b c : V) (h : [a,b,c].Nodup) :
    [b,a,c].Nodup ∧ [c,a,b].Nodup := by distinct_labels

private theorem triples_of_four (a b c d : V) (h : [a,b,c,d].Nodup) :
    [a,c,d].Nodup ∧ [b,c,d].Nodup ∧ [c,a,b].Nodup ∧ [d,a,b].Nodup := by distinct_labels

/-- Exact equivalence on the distinct-label triple coordinates of the paper. -/
theorem annihilator_iff (H : V → V → V → ℚ)
    (symm : ∀ a b c, H a b c = H a c b)
    (enough : ∀ a b : V, a ≠ b → ∃ c d, [a,b,c,d].Nodup)
    (fourth : ∀ a b c : V, [a,b,c].Nodup → ∃ d, [a,b,c,d].Nodup) :
    Annihilates H ↔ ∃ u : V → V → ℚ, (∀ a b, u a b = -u b a) ∧
      ∀ a b c, [a,b,c].Nodup → H a b c = u a b + u a c := by
  refine ⟨fun h => all_edge_potentials H h enough fourth, ?_⟩
  rintro ⟨u,anti,rep⟩
  refine ⟨symm, ?_, ?_⟩
  · intro a b c habc
    obtain ⟨h₁,h₂⟩ := triples_of_three _ _ _ habc
    rw [rep a b c habc, rep b a c h₁, rep c a b h₂]
    exact (potentials_annihilate u anti).three _ _ _ habc
  · intro a b c d habcd
    obtain ⟨h₁,h₂,h₃,h₄⟩ := triples_of_four _ _ _ _ habcd
    rw [rep a c d h₁, rep b c d h₂, rep c a b h₃, rep d a b h₄]
    exact (potentials_annihilate u anti).four _ _ _ _ habcd

end CaterpillarProjection
