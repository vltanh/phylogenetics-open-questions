module
public import QuartetPack.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetPack
open Finset
open scoped Classical

variable {X : Type*} {r : X → X → X → Prop} {H : Set (Set X)}

theorem encode (h : Binary H) : Local (Three H) := by
  refine ⟨?_, ?_, ?_, ?_, h.resolved, ?_⟩
  · rintro a b c ⟨A, ha, x, y, z⟩
    exact ⟨A, ha, y, x, z⟩
  · rintro a b ⟨A, _, x, _, z⟩
    exact z x
  · intro a c hne
    exact ⟨{a}, h.leaf a, rfl, rfl, fun he => hne (Eq.symm he)⟩
  · rintro a b c ⟨A, ha, x, y, z⟩ ⟨B, hb, u, v, w⟩
    exact (h.nested A ha B hb a x u).elim (fun h' => w (h' y)) (fun h' => z (h' v))
  · rintro a b c d _ _ _ _ ⟨A, ha, x, y, z⟩
    by_cases e : d ∈ A
    · exact Or.inl ⟨A, ha, x, e, z⟩
    · exact Or.inr ⟨A, ha, x, y, e⟩

theorem extend (h : Local r) (a b c d : X) (p : r a b c) :
    r a d c ∨ r a b d := by
  have ac : a ≠ c := by rintro rfl; exact h.irr _ _ p
  have bc : b ≠ c := by rintro rfl; exact h.irr _ _ (h.swap _ _ _ p)
  by_cases da : d = a
  · subst d; exact Or.inl (h.self _ _ ac)
  by_cases db : d = b
  · subst d; exact Or.inl p
  by_cases dc : d = c
  · subst d; exact Or.inr p
  by_cases ab : a = b
  · subst b; exact Or.inr (h.self _ _ (Ne.symm da))
  exact h.sat _ _ _ _ ⟨ab, ac, bc⟩ da db dc p

theorem internal (h : Local r) {A : Set X} (ha : A ∈ clusters r)
    {u v : X} (hu : u ∈ A) (hv : v ∈ A) : ball r u v ⊆ A := by
  rcases ha with rfl | ⟨a, b, rfl⟩
  · exact Set.subset_univ _
  intro w hw hbad
  have au := (extend h a b w u hbad).resolve_right hu
  have av := (extend h a b w v hbad).resolve_right hv
  have ua := h.swap _ _ _ au
  have uv := (extend h u a w v ua)
  rcases uv with hit | near
  · exact hw hit
  exact hw ((extend h v a w u (h.swap _ _ _ av)).elim
    (fun t => h.swap _ _ _ t)
    (fun t => (h.thin _ _ _ (h.swap _ _ _ near) (h.swap _ _ _ t)).elim))

theorem nested (h : Local r) : Nested (clusters r) := by
  intro A ha B hb x xa xb
  by_contra! e
  obtain ⟨a, aa, ab⟩ := Set.not_subset.mp e.1
  obtain ⟨b, bb, ba⟩ := Set.not_subset.mp e.2
  have p : r x a b := by
    by_contra f
    exact ba (internal h ha xa aa f)
  exact ab (internal h hb xb bb (h.thin _ _ _ p))

theorem readback (h : Local r) (a b c : X) : Three (clusters r) a b c ↔ r a b c := by
  constructor
  · rintro ⟨A, ha, x, y, z⟩
    by_contra f
    exact z (internal h ha x y f)
  · intro p
    exact ⟨ball r a b, Or.inr ⟨a, b, rfl⟩, h.irr _ _, fun q => h.irr _ _ (h.swap _ _ _ q),
      fun f => f p⟩

theorem decode (h : Local r) : Binary (clusters r) := by
  refine ⟨Or.inl rfl, ?_, nested h, ?_⟩
  · intro x
    refine Or.inr ⟨x, x, ?_⟩
    ext y
    change y = x ↔ ¬r x x y
    exact ⟨by rintro rfl; exact h.irr _ _, fun p => by
      by_contra e; exact p (h.self _ _ (Ne.symm e))⟩
  · intro a b c ne
    simp only [readback h]
    exact h.total _ _ _ ne

theorem sideTest (h : Nested H) (a b c d : X) :
    Side H a b c d ↔ Three H a b c ∧ Three H a b d := by
  constructor
  · rintro ⟨S, hs, x, y, v, w⟩
    exact ⟨⟨S, hs, x, y, v⟩, ⟨S, hs, x, y, w⟩⟩
  · rintro ⟨⟨S, hs, x, y, v⟩, ⟨T, ht, i, j, w⟩⟩
    rcases h S hs T ht a x i with st | ts
    · exact ⟨S, hs, x, y, v, fun e => w (st e)⟩
    · exact ⟨T, ht, i, j, fun e => v (ts e), w⟩

theorem quartet (h : Local r) (a b c d : X) :
    Edge (clusters r) a b c d ↔ query r a b c d := by
  simp only [Edge, sideTest (nested h), readback h, query]

theorem anchorNested (h : Nested H) : Nested (anchored H) := by
  rintro A ⟨U, hu, rfl⟩ B ⟨V, hv, rfl⟩ x ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
  cases e
  exact (h U hu V hv a ha hb).imp (Set.image_mono) (Set.image_mono)

theorem anchorRead (H : Set (Set X)) (a b c : X) :
    Edge (anchored H) none (some c) (some a) (some b) ↔ Three H a b c := by
  simp [Edge, Side, anchored, Three]

theorem leafRead (H : Set (Set X)) (a b c d : X) :
    Edge (anchored H) (some a) (some b) (some c) (some d) ↔ Edge H a b c d := by
  simp [Edge, Side, anchored]

end QuartetPack
