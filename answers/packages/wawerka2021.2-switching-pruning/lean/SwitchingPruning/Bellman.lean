module

public import SwitchingPruning.DPDefs

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

theorem optimum_attained {P : ℕ → Prop} {n : ℕ} (h : optimum P = some n) :
    P n ∧ ∀ k, P k → n ≤ k := by
  classical
  unfold optimum at h
  split at h
  next hx =>
    cases h
    exact ⟨Nat.find_spec hx, fun _ => Nat.find_min' hx⟩
  contradiction

theorem optimum_le {P : ℕ → Prop} {n : ℕ} (h : P n) :
    ∃ k, optimum P = some k ∧ k ≤ n := by
  classical
  have hx : ∃ n, P n := ⟨n, h⟩
  exact ⟨Nat.find hx, by simp [optimum, hx], Nat.find_min' hx h⟩

theorem finite_min {P : ℕ → Prop} {xs : List ℕ}
    (sound : ∀ k ∈ xs, P k) (sufficient : ∀ n, P n → ∃ k ∈ xs, k ≤ n) :
    xs.min? = optimum P := by
  cases h : optimum P with
  | none =>
    apply List.min?_eq_none_iff.mpr
    cases xs with
    | nil => rfl
    | cons a xs =>
      obtain ⟨k, hk, _⟩ := optimum_le (sound a (by simp))
      simp [h] at hk
  | some n =>
    obtain ⟨hn, hle⟩ := optimum_attained h
    obtain ⟨k, hk, hkn⟩ := sufficient n hn
    have he := le_antisymm hkn (hle k (sound _ hk))
    exact List.min?_eq_some_iff.mpr ⟨he ▸ hk, fun k h => hle k (sound k h)⟩

theorem tip_value {V : Type*} [DecidableEq V] (E : V → V → Prop) (c : V → V → ℕ) (x u : V) :
    (if x = u then some 0 else none) = optimum (Exact E c (.tip x) u) := by
  by_cases he : x = u
  · subst u
    have h : Exact E c (.tip x) x 0 := ⟨.tip x, rfl, trivial, rfl, rfl⟩
    obtain ⟨k, hk, hle⟩ := optimum_le h
    simp [hk, show k = 0 by omega]
  simp only [ite_eq_right he]
  cases h : optimum (Exact E c (.tip x) u) with
  | none => rfl
  | some n =>
    obtain ⟨t, hg, _, ht, _⟩ := (optimum_attained h).1
    cases t <;> simp_all only [Trace.gene, Trace.top, Gene.tip.injEq, reduceCtorEq]

theorem transit_step {V : Type*} (E : V → V → Prop) (c : V → V → ℕ) (g : Gene V)
    (children : V → List V) (adj : ∀ u v, v ∈ children u ↔ E u v) (u : V)
    (prev : V → Option ℕ) (hp : ∀ v, E u v → prev v = optimum (Down E c g v)) :
    belowStep children c (semantic E c g).here u prev = optimum (Down E c g u) := by
  apply finite_min
  · intro k hk
    simp only [List.mem_append, Option.mem_toList, List.mem_filterMap, Option.map_eq_some_iff,
      adj] at hk
    rcases hk with hk | ⟨v, he, m, hm, rfl⟩
    · obtain ⟨t, hg, ht, hu, rfl⟩ := (optimum_attained hk).1
      exact ⟨[], t, hg, ht, hu.symm, by simp [transit]⟩
    rw [hp _ he] at hm
    obtain ⟨xs, t, hg, ht, hx, rfl⟩ := (optimum_attained hm).1
    exact ⟨v :: xs, t, hg, ht, ⟨he, hx⟩, by simp [transit, Nat.add_assoc]⟩
  · rintro n ⟨xs, t, hg, ht, hx, rfl⟩
    simp only [List.mem_append, Option.mem_toList, List.mem_filterMap, Option.map_eq_some_iff, adj]
    cases xs with
    | nil =>
      have h : Exact E c g u (t.cost c) := ⟨t, hg, ht, Eq.symm hx, rfl⟩
      obtain ⟨k, hk, hle⟩ := optimum_le h
      exact ⟨k, Or.inl hk, by simpa [transit] using hle⟩
    | cons v xs =>
      have h : Down E c g v (transit c v xs + t.cost c) := ⟨xs, t, hg, ht, hx.2, rfl⟩
      obtain ⟨k, hk, hle⟩ := optimum_le h
      exact ⟨c u v + k, Or.inr ⟨v, hx.1, k, (hp v hx.1).trans hk, rfl⟩,
        by rw [transit, Nat.add_assoc]; exact Nat.add_le_add_left hle _⟩

theorem advance_sound {V : Type*} {E : V → V → Prop} {c : V → V → ℕ} {g : Gene V}
    {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {u : V} {x : Option V} {k : ℕ} (hx : x ∈ moves children u)
    (hk : advance (semantic E c g) u x = some k) : Via E c g u x k := by
  cases x with
  | none =>
    obtain ⟨t, hg, ht, hu, rfl⟩ := (optimum_attained (show optimum (Exact E c g u) = some k from hk)).1
    exact ⟨[], t, hg, ht, hu.symm, rfl, by simp [fee]⟩
  | some v =>
    have he : E u v := by simpa [moves, adj] using hx
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp
      (show ((semantic E c g).below v).map (1 + ·) = some k from hk)
    obtain ⟨xs, t, hg, ht, hr, rfl⟩ := (optimum_attained hm).1
    exact ⟨v :: xs, t, hg, ht, ⟨he, hr⟩, rfl, by simp [fee, Nat.add_assoc]⟩

theorem advance_complete {V : Type*} {E : V → V → Prop} {c : V → V → ℕ} {g : Gene V}
    {children : V → List V} (adj : ∀ u v, v ∈ children u ↔ E u v)
    {u : V} {x : Option V} {n : ℕ} (h : Via E c g u x n) :
    x ∈ moves children u ∧ ∃ k, advance (semantic E c g) u x = some k ∧ k ≤ n := by
  obtain ⟨xs, t, hg, ht, hr, rfl, rfl⟩ := h
  cases xs with
  | nil =>
    have h : Exact E c g u (t.cost c) := ⟨t, hg, ht, Eq.symm hr, rfl⟩
    obtain ⟨k, hk, hle⟩ := optimum_le h
    exact ⟨by simp [moves], k, hk, by simpa [fee] using hle⟩
  | cons v xs =>
    have h : Down E c g v (transit c v xs + t.cost c) := ⟨xs, t, hg, ht, hr.2, rfl⟩
    obtain ⟨k, hk, hle⟩ := optimum_le h
    refine ⟨by simp [moves, adj, hr.1], 1 + k, ?_, ?_⟩
    · simp [advance, semantic, hk]
    rw [fee, Nat.add_assoc]
    exact Nat.add_le_add_left hle _

theorem fork_step {V : Type*} [DecidableEq V] (E : V → V → Prop) (c : V → V → ℕ)
    (g h : Gene V) (children : V → List V) (adj : ∀ u v, v ∈ children u ↔ E u v) (u : V) :
    forkStep children (semantic E c g) (semantic E c h) u = optimum (Exact E c (.fork g h) u) := by
  apply finite_min
  · intro k hk
    obtain ⟨⟨x, y⟩, hm, hv⟩ := List.mem_filterMap.mp hk
    obtain ⟨hx, hy⟩ := List.mem_product.mp hm
    simp only at hv
    split at hv
    next hs =>
      obtain ⟨i, hi, hrest⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hrest
      obtain ⟨xs, a, hg, ha, h₁, rfl, rfl⟩ := advance_sound adj hx hi
      obtain ⟨ys, b, hh, hb, h₂, rfl, rfl⟩ := advance_sound adj hy hj
      exact ⟨.fork u xs a ys b, by simp [Trace.gene, hg, hh], ⟨ha, hb, h₁, h₂, hs⟩, rfl, rfl⟩
    contradiction
  · rintro n ⟨t, he, ht, hu, rfl⟩
    cases t with
    | tip => simp [Trace.gene] at he
    | fork r xs a ys b =>
      simp only [Trace.gene, Gene.fork.injEq] at he
      change r = u at hu
      subst r
      obtain ⟨ha, hb, h₁, h₂, hs⟩ := ht
      obtain ⟨hx, i, hi, hli⟩ := advance_complete adj
        (show Via E c g u xs.head? (fee c xs + a.cost c) from ⟨xs, a, he.1, ha, h₁, rfl, rfl⟩)
      obtain ⟨hy, j, hj, hlj⟩ := advance_complete adj
        (show Via E c h u ys.head? (fee c ys + b.cost c) from ⟨ys, b, he.2, hb, h₂, rfl, rfl⟩)
      refine ⟨i + j, List.mem_filterMap.mpr ⟨(xs.head?, ys.head?),
        List.mem_product.mpr ⟨hx, hy⟩, ?_⟩, Nat.add_le_add hli hlj⟩
      unfold Split at hs
      simp only [ite_eq_left hs, hi, hj]
      rfl

end

end SwitchingPruning
