module

public import CoopSplitRefinement.Failure
public import CoopSplitRefinement.Optimal

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

namespace Cut

lemma outer_labels : compatible core bits := by unfold compatible; decide +kernel
lemma inner_labels : compatible (inside ++ chord) bits := by unfold compatible; decide +kernel

structure Route where
  x : ℕ
  y : ℕ
  via : Finset ℕ

def ok (G : Graph 20) (X : List ℕ) (e : Edge 20) (r : Route) : Prop :=
  r.x ∈ X ∧ r.y ∈ X ∧ r.x ≠ r.y ∧ r.x ∈ r.via ∧
  (∀ z ∈ r.via, z ≠ r.y → advance G bits r.via z r.y) ∧
  sealed (G.filter (· ≠ e)) bits {r.x} r.y

instance {G : Graph 20} {X : List ℕ} {e : Edge 20} {r : Route} :
    Decidable (ok G X e r) := by unfold ok; infer_instance

def check (G border : Graph 20) (X : List ℕ) (routes : List Route) : Prop :=
  border.length = routes.length ∧
  ∀ p ∈ border.zip routes, ok G X p.1 p.2

instance {G border : Graph 20} {X : List ℕ} {routes : List Route} :
    Decidable (check G border X routes) := by unfold check; infer_instance

def innerRoutes : List Route :=
  [⟨0,1,{0,1,14}⟩, ⟨1,0,{0,1,14}⟩, ⟨1,4,{1,4}⟩, ⟨4,12,{4,12}⟩, ⟨12,7,{7,12,15}⟩,
   ⟨7,12,{7,12,15}⟩, ⟨7,13,{7,13}⟩, ⟨0,13,{0,13}⟩]

def outerRoutes : List Route :=
  [⟨1,0,{0,1}⟩, ⟨1,2,{1,2}⟩, ⟨2,3,{2,3}⟩, ⟨3,4,{3,4}⟩, ⟨4,5,{4,5}⟩,
   ⟨5,6,{5,6,12}⟩, ⟨6,5,{5,6,12}⟩, ⟨6,7,{6,7}⟩, ⟨7,8,{7,8}⟩, ⟨8,9,{8,9}⟩,
   ⟨9,0,{0,9,13}⟩, ⟨10,7,{7,10,13}⟩, ⟨10,11,{10,11}⟩, ⟨0,11,{0,11}⟩]

lemma necessary {G border : Graph 20} {X : List ℕ} {routes : List Route}
    (h : compatible G bits) (k : check G border X routes) (w : Fin 20 → ℝ≥0)
    (hw : ∀ s, 0 < w s) (e : Edge 20) (he : e ∈ border) :
    ∃ i ∈ X, ∃ j ∈ X, ∃ d, IsDistance G w i j d ∧
      ¬IsDistance (G.filter (· ≠ e)) w i j d := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hs : i < (border.zip routes).length := by rw [List.length_zip, ← k.1]; simpa
  have hl := k.2 _ (List.getElem_mem (l := border.zip routes) hs)
  rw [List.getElem_zip] at hl
  obtain ⟨hx,hy,hn,hm,p,d⟩ := hl
  refine ⟨_, hx, _, hy, _, ⟨advance.exact_path w h p hm,
    fun _ r => Proof.path_lower_bound _ _ _ h r⟩, ?_⟩
  exact fun g => d.blocked hw (fun f h' => h f (List.mem_filter.mp h').1)
    (mem_singleton_self _) (fun t => hn (mem_singleton.mp t).symm) g.1

end Cut

set_option maxHeartbeats 2000000 in
/-- `lem:perimeter` Each surviving polygon edge is needed by a terminal pair in its own call. -/
theorem Proof.perimeter (w : Fin 20 → ℝ≥0) (hw : ∀ s, 0 < w s) :
    (∀ e ∈ Cut.inside, ∃ i ∈ Cut.inner.names, ∃ j ∈ Cut.inner.names, ∃ d,
      IsDistance (Cut.inside ++ Cut.chord) w i j d ∧
      ¬IsDistance ((Cut.inside ++ Cut.chord).filter (· ≠ e)) w i j d) ∧
    (∀ e ∈ Cut.outside, ∃ i ∈ Cut.outer.names, ∃ j ∈ Cut.outer.names, ∃ d,
      IsDistance Cut.core w i j d ∧ ¬IsDistance (Cut.core.filter (· ≠ e)) w i j d) := by
  exact ⟨Cut.necessary (routes := Cut.innerRoutes) Cut.inner_labels (by decide +kernel) w hw,
    Cut.necessary (routes := Cut.outerRoutes) Cut.outer_labels (by decide +kernel) w hw⟩

end

end CoopSplitRefinement
