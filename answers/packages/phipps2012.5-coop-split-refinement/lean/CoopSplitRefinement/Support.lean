module

public import CoopSplitRefinement.Subdivision
public import CoopSplitRefinement.Optimal

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G : Graph m} {w : Fin m → ℝ≥0} {B : ℕ → Finset (Fin m)}
  {x y : ℕ} {s : Fin m} {a : ℝ≥0}

lemma step_avoid {tags : Finset (Fin m)} (e : LabelStep G x y tags) (h : s ∉ tags) :
    Reach (without G s) x y := by
  apply cut_zero.mpr
  rw [← (mark_zero (s := s)).mpr h]
  exact e.path

lemma tight_avoid (hw : ∀ s, 0 < w s) (hb : compatible G B)
    (p : PathWeight G w x y a) (h : a = hamming w B x y) (hs : ¬gap B s x y) :
    Reach (without G s) x y := by
  induction p with
  | nil => exact .refl _ _
  | @cons x v y tags a e p ih =>
    obtain ⟨c, he⟩ := exact_step hw hb e p h
    have hn : s ∉ tags := fun ht => hs (c.1 ht)
    have hn' : ¬gap B s v y := by
      unfold gap at hs
      rw [xor_join (hb.eq e) c.2] at hs
      exact fun t => hs (mem_union_right _ t)
    exact (step_avoid e hn).trans (ih he hn')

lemma same_iff (hw : ∀ s, 0 < w s) (hb : compatible G B)
    (p : PathWeight G w x y (hamming w B x y)) :
    Reach (without G s) x y ↔ ¬gap B s x y := by
  refine ⟨fun h => ?_, tight_avoid hw hb p rfl⟩
  have hz := Proof.path_lower_bound G _ B hb (cut_zero.mp h)
  exact mark_zero.mp (le_antisymm hz zero_le)

open scoped Classical
def supported (G : Graph m) (X : Finset ℕ) (s : Fin m) : Graph m :=
  G.filter fun e => (∃ x ∈ X, Reach (without G s) e.tail x) ∧
                    (∃ x ∈ X, Reach (without G s) e.head x)

lemma tight_retain (hw : ∀ s, 0 < w s) (hb : compatible G B)
    (p : PathWeight G w x y a) (h : a = hamming w B x y)
    {X : Finset ℕ} (hy : y ∈ X) (hx : ∃ z ∈ X, Reach (without G s) x z) :
    PathWeight (supported G X s) w x y a := by
  induction p with
  | nil => exact .nil _
  | @cons x v y tags a e p ih =>
    obtain ⟨c, he⟩ := exact_step hw hb e p h
    have hv : ∃ z ∈ X, Reach (without G s) v z := by
      by_cases htg : s ∈ tags
      · exact ⟨y, hy, tight_avoid hw hb p he (fun hz => disjoint_left.mp c.2 htg hz)⟩
      obtain ⟨z,hz,r⟩ := hx
      exact ⟨z,hz,(step_avoid e.flip htg).trans r⟩
    refine .cons ?_ (ih he hy hv)
    obtain ⟨f,hf,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
    · exact ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true ⟨hx,hv⟩⟩, rfl, .inl ⟨rfl,rfl⟩⟩
    · exact ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true ⟨hv,hx⟩⟩, rfl, .inr ⟨rfl,rfl⟩⟩

/-- `thm:minimal` Vertex-minimal metric realizations satisfy the cuts in every order. -/
theorem Proof.minimal_cuts (G : Graph m) (B : ℕ → Finset (Fin m)) (hb : compatible G B)
    (X : Finset ℕ) (w : Fin m → ℝ≥0) (hw : ∀ s, 0 < w s)
    (dist : ∀ x ∈ X, ∀ y ∈ X, PathWeight G w x y (hamming w B x y))
    (minimal : ∀ H : Graph m, H ⊆ G →
      (∀ x ∈ X, ∀ y ∈ X, PathWeight H w x y (hamming w B x y)) →
      vertices G ⊆ vertices H)
    (base : ℕ) (hbase : coreBelow G base) (hX : ∀ x ∈ X, x < base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders) (s : Fin m) :
    (∀ x ∈ X, ∀ y ∈ X, Reach (without (refined G base orders) s) x y ↔ ¬gap B s x y) ∧
    ∀ v ∈ vertices (refined G base orders), ∃ x ∈ X,
      Reach (without (refined G base orders) s) v x := by
  have preserve := Proof.subdivision_cut G base hbase orders ho s
  constructor
  · intro x hx y hy
    rw [preserve x y (hX x hx) (hX y hy)]
    exact same_iff hw hb (dist x hx y hy)
  have full : vertices G ⊆ vertices (supported G X s) := by
    refine minimal _ (fun _ h => (List.mem_filter.mp h).1) ?_
    intro x hx y hy
    exact tight_retain hw hb (dist x hx y hy) rfl hy ⟨x,hx,.refl _ _⟩
  intro v hv
  obtain ⟨u,hu,hub,r⟩ := Proof.subdivision_attach G base hbase orders ho s v hv
  have acc : ∃ x ∈ X, Reach (without G s) u x := by
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (full hu))
    obtain ⟨a,b⟩ := of_decide_eq_true (List.mem_filter.mp he).2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact a
    · exact b
  obtain ⟨x,hx,h⟩ := acc
  exact ⟨x,hx,r.trans ((preserve u x hub (hX x hx)).mpr h)⟩

lemma lift_subgraph {H : Graph m} (sub : H ⊆ G) (p : PathWeight H w x y a) :
    PathWeight G w x y a := by
  apply p.lift
  intro e he
  have E : LabelStep G e.tail e.head e.labels := ⟨e,sub he,rfl,.inl ⟨rfl,rfl⟩⟩
  exact E.path

/-- `cor:essential` Single-edge deletion tests imply vertex minimality. -/
theorem Proof.essential_minimal (G : Graph m) (B : ℕ → Finset (Fin m)) (hb : compatible G B)
    (X : Finset ℕ) (w : Fin m → ℝ≥0)
    (he : ∀ e ∈ G, ∃ x ∈ X, ∃ y ∈ X,
      ¬IsDistance (G.filter (· ≠ e)) w x y (hamming w B x y))
    (H : Graph m) (hH : H ⊆ G)
    (hd : ∀ x ∈ X, ∀ y ∈ X, PathWeight H w x y (hamming w B x y)) :
    vertices G ⊆ vertices H := by
  intro v hv
  obtain ⟨e, h, hv⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
  refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e,?_,hv⟩)
  by_contra miss
  obtain ⟨x,hx,y,hy,bad⟩ := he e h
  have sub : H ⊆ G.filter (· ≠ e) := fun f hf =>
    List.mem_filter.mpr ⟨hH hf, decide_eq_true (show f ≠ e by rintro rfl; exact miss hf)⟩
  apply bad
  refine ⟨lift_subgraph sub (hd x hx y hy), ?_⟩
  intro d p
  have hb' : compatible (G.filter (· ≠ e)) B := fun f hf => hb f (List.mem_filter.mp hf).1
  exact Proof.path_lower_bound _ _ _ hb' p

end

end CoopSplitRefinement
