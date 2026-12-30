import NelpPairs.Pruned
import NelpPairs.Compress

/-!
# Keeping a branch on a selected taxon path

The last intersection with the initial arms gives a pair of disjoint tails,
one ending at the selected leaf. The arms stay disjoint under suppression.
-/

namespace NelpPairs

open Trace

variable {n m : ℕ}

namespace Br

variable {G H : Graph n} {a b u v w s t : Vert n} {p q r : WeightedPath n}

private def Arms (G : Graph n) (v s t : Vert n) : Prop :=
  ∃ a b, ∃ P Q : WeightedPath n,
    a ≠ b ∧ arc G v a ∧ arc G v b ∧ follows G a s P ∧ follows G b t Q ∧
    ∀ w, visited a P w → ¬ visited b Q w

private theorem arms_of_tails (ha : arc G v a) (hb : arc G v b)
    (hp : follows G a s p) (hq : follows G b t q)
    (hd : ∀ w, visited a p w → ¬ visited b q w) : Arms G v s t :=
  ⟨a, b, p, q, fun e => hd b (.inl e) (.inl rfl), ha, hb, hp, hq, hd⟩

private theorem last_intersection (R : Vert n → Prop) (hp : follows G a s p) :
    (∀ w, visited a p w → ¬ R w) ∨
    ∃ w r, R w ∧ follows G w s r ∧ ∀ e ∈ r, ¬ R e.2.2 := by
  induction p generalizing a with
  | nil =>
    by_cases ha : R a
    · exact .inr ⟨a, [], ha, hp, by simp⟩
    exact .inl (by simpa [visited] using ha)
  | cons e p ih =>
    obtain ⟨c, l, d⟩ := e
    obtain ⟨rfl, hl, ht⟩ := consPath.mp hp
    rcases ih ht with h | h
    · by_cases ha : R a
      · refine .inr ⟨a, (a, l, d) :: p, ha, hp, ?_⟩
        intro f hf
        exact h _ (by
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact .inl rfl
          exact .inr ⟨f, hf', rfl⟩)
      · left
        intro w hw
        rcases visited_cons.mp hw with rfl | hm
        · exact ha
        exact h w hm
    exact .inr h

private theorem splice_arm (hp : follows G a s p)
    (hd : ∀ z, visited a p z → ¬ visited b q z)
    (hw : visited a p w) (hr : follows G w t r)
    (hs : ∀ e ∈ r, ¬ visited b q e.2.2) :
    ∃ p', follows G a t p' ∧ ∀ z, visited a p' z → ¬ visited b q z := by
  obtain ⟨i, j, rfl, hi⟩ : ∃ i j, p = i ++ j ∧ follows G a w i := by
    rcases hw with rfl | ⟨⟨u, l, c⟩, he, rfl⟩
    · exact ⟨[], p, rfl, by simp⟩
    obtain ⟨i, j, rfl⟩ := List.mem_iff_append.mp he
    obtain ⟨d, hi, ht⟩ := splitPath hp
    obtain ⟨rfl, hl, _⟩ := consPath.mp ht
    refine ⟨i ++ [(d, l, c)], j, by simp, appendPath hi ?_⟩
    exact consPath.mpr ⟨rfl, hl, by simp⟩
  refine ⟨i ++ r, appendPath hi hr, ?_⟩
  rintro z (h | ⟨e, he, rfl⟩)
  · exact hd _ (.inl h)
  rcases List.mem_append.mp he with h | h
  · exact hd _ (.inr ⟨e, List.mem_append_left _ h, rfl⟩)
  exact hs e h

private theorem choose_arms (N : Network n m) (hFree : FunnelFree N)
    (v : Vert n) (x : Fin m)
    (branch : ∃ a b, a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b)
    (descendant : ∃ p, follows N.graph v (N.labels x) p) :
    ∃ y, y ≠ x ∧ Arms N.graph v (N.labels x) (N.labels y) := by
  obtain ⟨a, b, hab, ha, hb⟩ := branch
  have har : a ≠ N.graph.root := fun e => N.noIncomingRoot v (e ▸ ha)
  have hbr : b ≠ N.graph.root := fun e => N.noIncomingRoot v (e ▸ hb)
  obtain ⟨i, j, P, Q, hij, hp, hq, hd⟩ := disjoint_paths N hFree
    (N.arcEndpoints _ _ ha).2 (N.arcEndpoints _ _ hb).2 har hbr hab
  have hd' : ∀ z, visited b Q z → ¬ visited a P z := fun z hb' ha' => hd z ha' hb'
  by_cases hi : i = x
  · subst i
    exact ⟨j, hij.symm, arms_of_tails ha hb hp hq hd⟩
  by_cases hj : j = x
  · subst j
    exact ⟨i, hij, arms_of_tails hb ha hq hp hd'⟩
  obtain ⟨path, hpath⟩ := descendant
  cases path with
  | nil =>
    have hv := nilPath.mp hpath
    exact ((N.leaves v).mpr ⟨x, hv.symm⟩).2 a ha |>.elim
  | cons e path =>
    obtain ⟨u, l, c⟩ := e
    obtain ⟨rfl, hl, ht⟩ := consPath.mp hpath
    rcases last_intersection (fun z => visited a P z ∨ visited b Q z) ht with
      h | ⟨w, r, hw, hr, hs⟩
    · exact ⟨j, hj, arms_of_tails ⟨l, hl⟩ hb ht hq (fun z hz hz' => h z hz (.inr hz'))⟩
    rcases hw with hw | hw
    · obtain ⟨P', hp', hd''⟩ := splice_arm hp hd hw hr (fun e he hz => hs e he (.inr hz))
      exact ⟨j, hj, arms_of_tails ha hb hp' hq hd''⟩
    · obtain ⟨Q', hq', hd''⟩ := splice_arm hq hd' hw hr (fun e he hz => hs e he (.inl hz))
      exact ⟨i, hi, arms_of_tails hb ha hq' hp hd''⟩

private theorem prune_arms (N : Network n m) {x y : Fin m}
    (h : Arms N.graph v (N.labels x) (N.labels y)) :
    v ∈ (prune N x y).vertices ∧ Arms (prune N x y) v (N.labels x) (N.labels y) := by
  obtain ⟨a, b, P, Q, _, ⟨l, hl⟩, ⟨k, hk⟩, hp, hq, hd⟩ := h
  obtain ⟨hx, hy⟩ := label_kept N x y
  obtain ⟨hv, hp'⟩ := keep_path hx (a := v) (p := (v, l, a) :: P)
    (consPath.mpr ⟨rfl, hl, hp⟩)
  obtain ⟨_, hq'⟩ := keep_path hy (a := v) (p := (v, k, b) :: Q)
    (consPath.mpr ⟨rfl, hk, hq⟩)
  obtain ⟨_, hl', ht⟩ := consPath.mp hp'
  obtain ⟨_, hk', hu⟩ := consPath.mp hq'
  exact ⟨hv, arms_of_tails ⟨l, hl'⟩ ⟨k, hk'⟩ ht hu hd⟩

private theorem arm_heads {l : ℝ} :
    visited a p w ↔ ∃ e ∈ (v, l, a) :: p, e.2.2 = w := by
  simp [visited]

private theorem shrink_arm (c : Suppress G H) (hv : v ∈ H.vertices)
    (hs : s ∈ H.vertices) (hvs : v ≠ s) (ha : arc G v a) (hp : follows G a s p) :
    ∃ a' p', arc H v a' ∧ follows H a' s p' ∧ ∀ z, visited a' p' z → visited a p z := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨q, hq, hd⟩ := shrink c hv hs (p := (v, l, a) :: p) (consPath.mpr ⟨rfl, hl, hp⟩)
  cases q with
  | nil => exact (hvs (nilPath.mp hq)).elim
  | cons e q =>
    obtain ⟨u, k, d⟩ := e
    obtain ⟨rfl, hk, ht⟩ := consPath.mp hq
    refine ⟨d, q, ⟨k, hk⟩, ht, ?_⟩
    intro z hz
    obtain ⟨f, hf, rfl⟩ := (arm_heads (v := v) (l := k)).mp hz
    exact (arm_heads (v := v) (l := l)).mpr (hd f hf)

/-- The branch has distinct successors on its arms after each suppression. -/
private theorem retain (steps : Relation.ReflTransGen Suppress G H)
    (base : v ∈ G.vertices ∧ Arms G v s t)
    (hs : s ∈ H.vertices) (ht : t ∈ H.vertices) (hvs : v ≠ s) (hvt : v ≠ t) :
    v ∈ H.vertices ∧ Arms H v s t := by
  induction steps with
  | refl => exact base
  | tail steps c ih =>
    obtain ⟨z, w, hz, hr, hw, out, rfl⟩ := c
    obtain ⟨hv, a, b, p, q, hab, ha, hb, hp, hq, hd⟩ :=
      ih (Finset.mem_erase.mp hs).2 (Finset.mem_erase.mp ht).2
    have hvz : v ≠ z := by
      rintro rfl
      exact hab ((out a ha).trans (out b hb).symm)
    have hv' := Finset.mem_erase.mpr ⟨hvz, hv⟩
    have c : Suppress _ (collapse _ z w) := ⟨z, w, hz, hr, hw, out, rfl⟩
    obtain ⟨a', p', ha', hp', subp⟩ := shrink_arm c hv' hs hvs ha hp
    obtain ⟨b', q', hb', hq', subq⟩ := shrink_arm c hv' ht hvt hb hq
    exact ⟨hv', arms_of_tails ha' hb' hp' hq' (fun z h h' => hd z (subp z h) (subq z h'))⟩

end Br

/-- A branch has disjoint tails to a given descendant taxon and a partner taxon,
and survives every canonical reduction to these taxa. -/
theorem branch_retained (N : Network n m) (hFree : FunnelFree N)
    (v : Vert n) (x : Fin m)
    (branch : ∃ a b, a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b)
    (descendant : ∃ p, follows N.graph v (N.labels x) p) :
    ∃ y, y ≠ x ∧
      (∃ a b, ∃ P Q : WeightedPath n,
        a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b ∧
        follows N.graph a (N.labels x) P ∧ follows N.graph b (N.labels y) Q ∧
        ∀ w, visited a P w → ¬ visited b Q w) ∧
      ∀ R, PairReduction N x y R → v ∈ R.graph.vertices := by
  obtain ⟨y, hy, h⟩ := Br.choose_arms N hFree v x branch descendant
  refine ⟨y, hy, h, ?_⟩
  rintro R ⟨_, hxR, hyR, _, steps⟩
  have hx : N.labels x ∈ R.graph.vertices := hxR ▸ (leaf R 0).1
  have hy' : N.labels y ∈ R.graph.vertices := hyR ▸ (leaf R 1).1
  have hv (i : Fin m) : v ≠ N.labels i := by
    obtain ⟨a, _, _, ha, _⟩ := branch
    exact fun he => (leaf N i).2 a (he ▸ ha)
  exact (Br.retain steps (Br.prune_arms N h) hx hy' (hv x) (hv y)).1

end NelpPairs
