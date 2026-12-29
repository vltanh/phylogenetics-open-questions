module

public import FixedLeafSymmetry.Pattern

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

namespace Pattern

variable {P Q H : Net n}

def rebase (a : Pattern P G) (e : P.Iso Q) : Pattern Q G where
  site := a.site.image e.f
  nonempty := a.nonempty.image _
  connected U hu hn hd := by
    let W := U.image e.f.symm
    have hs : W ⊆ a.site := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp (hu hy)
      simpa using hz
    have hne : W ≠ a.site := by
      intro h
      apply hd
      rw [← h]
      simp [W, image_image]
    obtain ⟨x, hx, y, hy, hy', hj⟩ := a.connected W hs (hn.image _) hne
    refine ⟨e.f x, ?_, e.f y, mem_image_of_mem _ hy, ?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      simpa using hz
    · exact fun h => hy' (mem_image.mpr ⟨_, h, e.f.symm_apply_apply y⟩)
    simpa [Swap.joins, e.arc] using hj
  proj x := e.f (a.proj x)
  onto := e.f.surjective.comp a.onto
  narrow u := by simpa [e.f.eq_symm_apply] using a.narrow (e.f.symm u)
  unique x y hx he := a.unique x y (fun h => hx (mem_image_of_mem _ h)) (e.f.injective he)
  internal x hx := a.internal x (by simpa using hx)
  external x hx := (a.external x (fun h => hx (mem_image_of_mem _ h))).trans (e.kind _).symm
  preserved x y hx hy := (a.preserved x y (fun h => hx (mem_image_of_mem _ h))
    (fun h => hy (mem_image_of_mem _ h))).trans (e.arc _ _).symm
  localize x y h := (a.localize x y h).imp (congrArg e.f) (fun g => by rwa [e.arc])

theorem numbering {X : Type} (D : Finset X) (b : ℕ) [NeZero b] (h : D.card ≤ b) :
    ∃ f : X → Fin b, ∀ x ∈ D, ∀ y ∈ D, f x = f y → x = y := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥D) (β := Fin b) (by simpa)
  refine ⟨fun x => if hx : x ∈ D then e ⟨x, hx⟩ else 0, ?_⟩
  intro x hx y hy he
  simpa [hx, hy] using he

def star (P : Net n) (u : P.V) := insert u (univ.filter fun v => Swap.joins u v)

def near (P : Net n) (u : P.V) (v : P.V) : Fin 5 :=
  (numbering (star P u) 5 ((card_insert_le _ _).trans
    (Nat.add_le_add_right (Swap.neighbor_count P u) 1))).choose v

theorem near_inj (u v w : P.V) (hv : v ∈ star P u) (hw : w ∈ star P u)
    (he : near P u v = near P u w) : v = w :=
  (numbering (star P u) 5 ((card_insert_le _ _).trans
    (Nat.add_le_add_right (Swap.neighbor_count P u) 1))).choose_spec _ hv _ hw he

def assign (a : Pattern P G) (u : P.V) :=
  (numbering (univ.filter fun z => a.proj z = u) 6 (a.narrow _)).choose

def slot (a : Pattern P G) (x : G.V) : Fin 6 :=
  if a.proj x ∈ a.site then
    a.assign (a.proj x) x
  else 0

theorem slot_inj (a : Pattern P G) {x y : G.V}
    (he : a.proj x = a.proj y) (hs : a.slot x = a.slot y) : x = y := by
  by_cases hx : a.proj x ∈ a.site
  · simp only [slot, ← he, hx, ↓reduceIte] at hs
    exact (numbering (univ.filter fun z => a.proj z = a.proj x) 6 (a.narrow _)).choose_spec
      _ (by simp) _ (by simp [he]) hs
  exact a.unique x y hx he

/-- The local data seen from a marked vertex. -/
abbrev Letter :=
  (Fin 5 → Prop) × (Fin 6 → Bool → Prop) × (Fin 6 → Fin 5 → Fin 6 → Fin 3 → Fin 3 → Prop)

def label (a : Pattern P G) (u : P.V) : Letter :=
  (fun j => ∃ v ∈ star P u, near P u v = j ∧ v ∈ a.site,
   fun i k => ∃ x, a.proj x = u ∧ a.slot x = i ∧ G.K x = (if k then .tree else .ret),
   fun i j t k l => ∃ x y, a.proj x = u ∧ a.slot x = i ∧ a.proj y ∈ star P u ∧
     near P u (a.proj y) = j ∧ a.slot y = t ∧ G.w x y = k.val ∧ G.w y x = l.val)

theorem reveal (a : Pattern P G) {u v : P.V} (hv : v ∈ star P u) :
    (a.label u).1 (near P u v) ↔ v ∈ a.site := by
  constructor
  · rintro ⟨w, hw, he, h⟩
    rwa [← near_inj u w v hw hv he]
  intro h
  exact ⟨v, hv, rfl, h⟩

def agrees (a : Pattern P G) (b : Pattern P H) : Prop :=
  a.site = b.site ∧ ∀ u ∈ a.site, a.label u = b.label u

theorem agrees.symm {a : Pattern P G} {b : Pattern P H} (h : agrees a b) : agrees b a :=
  ⟨h.1.symm, fun u hu => (h.2 u (h.1.symm ▸ hu)).symm⟩

variable {a : Pattern P G} {b : Pattern P H}

theorem agrees.matching (h : agrees a b) (x : G.V) :
    ∃ y, b.proj y = a.proj x ∧ b.slot y = a.slot x ∧ H.K y = G.K x := by
  by_cases hx : a.proj x ∈ a.site
  · have he : ∃ k : Bool, G.K x = (if k then .tree else .ret) :=
      (a.internal x hx).elim (fun e => ⟨true, e⟩) (fun e => ⟨false, e⟩)
    obtain ⟨k, hk⟩ := he
    rw [hk]
    change (b.label (a.proj x)).2.1 (a.slot x) k
    rw [← h.2 _ hx]
    exact ⟨x, rfl, rfl, hk⟩
  obtain ⟨y, hy⟩ := b.onto (a.proj x)
  have hy' : b.proj y ∉ b.site := by rwa [hy, ← h.1]
  exact ⟨y, hy, by simp [slot, hx, hy'], by rw [a.external x hx, b.external y hy', hy]⟩

theorem agrees.weight (h : agrees a b) {x y : G.V} {z w : H.V}
    (hx : a.proj x ∈ a.site) (hy : a.proj y ∈ star P (a.proj x))
    (hz : b.proj z = a.proj x) (hs : b.slot z = a.slot x)
    (hw : b.proj w = a.proj y) (ht : b.slot w = a.slot y) :
    H.w z w = G.w x y ∧ H.w w z = G.w y x := by
  have hh : (b.label (a.proj x)).2.2 (a.slot x) (near P (a.proj x) (a.proj y)) (a.slot y)
      ⟨G.w x y, Nat.lt_succ_of_le (G.w_le x y)⟩ ⟨G.w y x, Nat.lt_succ_of_le (G.w_le y x)⟩ := by
    rw [← h.2 _ hx]
    exact ⟨x, y, rfl, rfl, hy, rfl, rfl, rfl, rfl⟩
  obtain ⟨z', w', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hh
  have ez := b.slot_inj (h₁.trans hz.symm) (h₂.trans hs.symm)
  have ew := b.slot_inj ((near_inj _ _ _ h₃ hy h₄).trans hw.symm) (h₅.trans ht.symm)
  subst z' w'
  exact ⟨h₆, h₇⟩

theorem agrees.iso (h : agrees a b) : Nonempty (G.Iso H) := by
  choose f hf hs hk using h.matching
  have hinj : Function.Injective f := by
    intro x y he
    exact a.slot_inj (by rw [← hf, ← hf y, he]) (by rw [← hs, ← hs y, he])
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨x, he, ht, _⟩ := h.symm.matching z
    exact ⟨x, b.slot_inj ((hf x).trans he) ((hs x).trans ht)⟩
  refine ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hk, ?_⟩⟩
  intro x y
  change H.w (f x) (f y) = _
  by_cases hadj : a.proj y ∈ star P (a.proj x)
  · by_cases hx : a.proj x ∈ a.site
    · exact (h.weight hx hadj (hf x) (hs x) (hf y) (hs y)).1
    by_cases hy : a.proj y ∈ a.site
    · have hr : a.proj x ∈ star P (a.proj y) := by
        simpa [star, Swap.joins, eq_comm, or_comm] using hadj
      exact (h.weight hy hr (hf y) (hs y) (hf x) (hs x)).2
    rw [b.preserved _ _ (by rwa [hf, ← h.1]) (by rwa [hf, ← h.1]), hf, hf, a.preserved _ _ hx hy]
  have hn : ¬(a.proj x = a.proj y ∨ 0 < P.w (a.proj x) (a.proj y)) := by
    intro e
    exact hadj (e.elim (fun h => mem_insert.mpr (.inl h.symm))
      (fun h => mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, .inl h⟩)))
  exact (Nat.eq_zero_of_not_pos fun hp => hn (by simpa [hf] using b.localize _ _ hp)).trans
    (Nat.eq_zero_of_not_pos fun hp => hn (a.localize _ _ hp)).symm

end Pattern

end Net

end
end FixedLeafSymmetry
