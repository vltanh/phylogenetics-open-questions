module

public import AffineSP.Defs

public section

namespace AffineSP

theorem threshold_prefix {V : Type} (edges : Set (Arc V)) (finish start : V) (D : V → ℚ)
    (hD : suffixMin edges finish D) (spent ceiling : ℚ) :
    (∃ path : List (Arc V), follows start finish path ∧
      (∀ edge ∈ path, edge ∈ edges) ∧ spent + pathCost path ≤ ceiling) ↔
      spent + D start ≤ ceiling := by
  constructor
  · rintro ⟨p, hp, he, hlimit⟩
    have hmin := (hD start).2 (show pathCost p ∈ _ from ⟨p, hp, he, rfl⟩)
    linarith
  · intro hlimit
    obtain ⟨p, hp, he, hcost⟩ := (hD start).1
    exact ⟨p, hp, he, hcost ▸ hlimit⟩

private theorem bellman_suffix {V : Type} (edges : Set (Arc V)) (finish : V) (D : V → ℚ)
    (hD : suffixMin edges finish D) (e : Arc V) (he : e ∈ edges) :
    D e.tail ≤ e.cost + D e.head := by
  obtain ⟨path, hp, hedge, hcost⟩ := (hD e.head).1
  refine (hD e.tail).2 ⟨e :: path, ⟨rfl, hp⟩, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | hr
    · exact he
    · exact hedge a hr
  · simp [pathCost, hcost]

theorem optimal_iff_tight {V : Type} (edges : Set (Arc V)) (finish start : V) (D : V → ℚ)
    (hD : suffixMin edges finish D) (endZero : D finish = 0) (path : List (Arc V))
    (hp : follows start finish path) (he : ∀ e ∈ path, e ∈ edges) :
    pathCost path = D start ↔
      ∀ edge ∈ path, edge.cost + D edge.head = D edge.tail := by
  induction path generalizing start with
  | nil =>
    have hs : start = finish := hp
    simp [hs, pathCost, endZero]
  | cons e rest ih =>
    obtain ⟨rfl, hr⟩ := hp
    have he' := he e (by simp)
    have hrest (a : Arc V) (ha : a ∈ rest) : a ∈ edges := he a (by simp [ha])
    have hb := bellman_suffix edges finish D hD e he'
    have hmin := (hD e.head).2 (show pathCost rest ∈ _ from ⟨rest, hr, hrest, rfl⟩)
    have hcons : pathCost (e :: rest) = e.cost + pathCost rest := by simp [pathCost]
    rw [hcons]
    constructor
    · intro hc a ha
      rcases List.mem_cons.mp ha with rfl | htail
      · linarith
      · have hopt : pathCost rest = D e.head := by linarith
        exact (ih e.head hr hrest).mp hopt a htail
    · intro hc
      rw [(ih e.head hr hrest).mpr (fun a ha => hc a (by simp [ha]))]
      exact hc e (by simp)

end AffineSP
