module

public import TreeThresholds.Core

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X V : Type*} {G : Diagram X V} {u v w : V} {x : X} {p : Label X}

lemma reach_rank (e : G.Reach u v) : G.rank v ≤ G.rank u := by
  induction e with
  | refl => exact le_rfl
  | tail _ edge ih => exact (G.lower edge).le.trans ih

lemma reach_antisym (h : G.Reach u v) (k : G.Reach v u) : u = v := by
  rcases h.cases_head with he|⟨w,e,t⟩
  · exact he
  exact ((G.lower e).not_ge (reach_rank (t.trans k))).elim

lemma sink_dest (h : G.Reach (G.leaf x) v) : G.leaf x = v := by
  rcases h.cases_head with he|⟨w,e,_⟩
  · exact he
  exact ((G.sinks _).mpr ⟨x,rfl⟩ ⟨w,e⟩).elim

lemma rank_induction (G : Diagram X V) (P : V → Prop)
    (step : ∀ v, (∀ u, G.edge v u → P u) → P v) (v : V) : P v := by
  generalize he : G.rank v = n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    exact step v fun u e => ih (G.rank u) (he ▸ G.lower e) u rfl

lemma has_descendant (G : Diagram X V) (v : V) : ∃ x, G.Reach v (G.leaf x) := by
  refine rank_induction G (fun v => ∃ x, G.Reach v (G.leaf x)) ?_ v
  intro u ih
  by_cases h : ∃ w, G.edge u w
  · obtain ⟨w,e⟩ := h
    obtain ⟨x,t⟩ := ih w e
    exact ⟨x,(ReflTransGen.single e).trans t⟩
  obtain ⟨x,hx⟩ := (G.sinks u).mp h
  exact ⟨x,hx ▸ .refl⟩

lemma step_subset {C : V → Finset X} (k : ∀ u v, G.edge u v → C v ⊆ C u)
    (t : G.Reach u v) : C v ⊆ C u := by
  induction t with
  | refl => exact Subset.rfl
  | tail _ e ih => exact (k _ _ e).trans ih

variable [Fintype X]

noncomputable def cluster (G : Diagram X V) (v : V) : Finset X := by
  classical
  exact univ.filter (fun x => G.Reach v (G.leaf x))

lemma cluster_mem : x ∈ cluster G v ↔ G.Reach v (G.leaf x) := by
  classical
  simp [cluster]

lemma cluster_leaf (G : Diagram X V) (x : X) : cluster G (G.leaf x) = {x} := by
  ext y
  rw [cluster_mem,mem_singleton]
  exact ⟨fun h => (G.labels (sink_dest h)).symm, by rintro rfl;exact .refl⟩

lemma cluster_sub (t : G.Reach u v) : cluster G v ⊆ cluster G u :=
  fun _ hx => cluster_mem.mpr (t.trans (cluster_mem.mp hx))

lemma common_iff : G.Common p v ↔ p.val ⊆ cluster G v :=
  ⟨fun h _ hx => cluster_mem.mpr (h _ hx),fun h _ hx => cluster_mem.mp (h hx)⟩

lemma least_sub (hl : G.Least p u) : G.Reach v u ↔ cluster G u ⊆ cluster G v :=
  ⟨cluster_sub,fun h => hl.2 _ (common_iff.mpr ((common_iff.mp hl.1).trans h))⟩

variable [DecidableEq X] {i : Input X} {μ : Profile X} {l : Label X → V}
    {C : V → Finset X}

lemma diagram_profile (hl : ∀ p, Support i p → G.Least p (l p))
    (t : Tests i (fun p q => G.Reach (l q) (l p))) :
    Admissible i (fun p => cluster G (l p)) := by
  refine ⟨fun _ hp => common_iff.mp (hl _ hp).1,?_,?_,?_⟩
  · intro x
    have h := hl _ (supported_single i x)
    have eq : l (single x) = G.leaf x := by
      refine reach_antisym (h.1 x (mem_singleton_self x)) (h.2 _ ?_)
      intro y hy
      have : y = x := mem_singleton.mp hy
      exact this ▸ .refl
    exact (congrArg (cluster G) eq).trans (cluster_leaf G x)
  · intro p _ q hq hs
    exact cluster_sub ((hl _ hq).2 _ (common_iff.mpr hs))
  exact tests_transfer (fun _ _ hp _ => least_sub (hl _ hp)) t

lemma diagram_local (hl : ∀ p, Support i p → G.Least p (l p)) :
    G.Local i (fun p => cluster G (l p)) (cluster G) l := by
  refine ⟨cluster_leaf G,fun _ _ e => cluster_sub (.single e),fun _ _ => rfl,?_⟩
  intro v p hp hs hne
  have k := hl p hp
  obtain ⟨w,e,t⟩ := (k.2 v (common_iff.mpr hs)).cases_head.resolve_left hne
  exact ⟨w,e,(common_iff.mp k.1).trans (cluster_sub t)⟩

end TreeThresholdsDraft.Proof
