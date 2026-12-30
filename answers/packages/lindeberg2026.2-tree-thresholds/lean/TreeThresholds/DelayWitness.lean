module

public import TreeThresholds.DelayGraph

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

namespace Obstruction
open Fork

variable {e m : ℕ} {u : Vertex e m}

lemma left_lca (e m : ℕ) : (graph e m).Least (p e) (left e m) := by
  have h (v : Vertex e m) : (graph e m).Common (p e) v ↔
      v.val = e+6+m ∨ v.val = e+4 := by
    change (∀ x ∈ (p e).val, (graph e m).Reach v (name e m x)) ↔ _
    simp [p]
    simp only [reach_iff,arc,Fin.ext_iff,name,a,b]
    omega
  refine ⟨(h _).mpr (.inr rfl),?_⟩
  intro v hv
  rcases (h _).mp hv with k|k
  · exact (show root e m = v from Fin.ext k.symm) ▸ top e m _
  exact reach_iff.mpr (.inl (Fin.ext k))

lemma right_lca (e m : ℕ) : (graph e m).Least (q e) (right e m) := by
  have h (v : Vertex e m) : (graph e m).Common (q e) v ↔
      v.val = e+6+m ∨ v.val = e+5 := by
    change (∀ x ∈ (q e).val, (graph e m).Reach v (name e m x)) ↔ _
    simp [q]
    simp only [reach_iff,arc,Fin.ext_iff,name,b,c]
    omega
  refine ⟨(h _).mpr (.inr rfl),?_⟩
  intro v hv
  rcases (h _).mp hv with k|k
  · exact (show root e m = v from Fin.ext k.symm) ▸ top e m _
  exact reach_iff.mpr (.inl (Fin.ext k))

lemma top_lca (e m : ℕ) : (graph e m).Least (t e) (root e m) := by
  refine ⟨fun _ _ => top e m _,?_⟩
  intro v hv
  change ∀ x ∈ (t e).val, (graph e m).Reach v (name e m x) at hv
  simp [t] at hv
  simp only [reach_iff,arc,Fin.ext_iff,name,a,c] at hv
  exact reach_iff.mpr (.inl (Fin.ext (by simp only [root];omega)))

lemma some_lca (e m : ℕ) (r : Label (X e)) :
    ∃ v, Support (overlap e) r → (graph e m).Least r v := by
  by_cases h : Support (overlap e) r
  · rcases h with ⟨x,rfl⟩ | ⟨s,h|h⟩
    · refine ⟨name e m x,fun _ => ⟨?_,fun _ hv => hv x (mem_singleton_self _)⟩⟩
      intro y hy
      obtain rfl : y = x := mem_singleton.mp hy
      exact .refl
    · rcases h with h|h|h
      · rcases (raw_shape.mp h).1 with rfl|rfl
        · exact ⟨_,fun _ => left_lca e m⟩
        exact ⟨_,fun _ => right_lca e m⟩
      · simp [overlap] at h
      simp [overlap] at h
    rcases h with h|h|h
    · obtain rfl := (raw_shape.mp h).2
      exact ⟨_,fun _ => top_lca e m⟩
    · simp [overlap] at h
    simp [overlap] at h
  exact ⟨root e m,fun k => (h k).elim⟩

lemma realizes (e m : ℕ) : (graph e m).Realizes (overlap e) := by
  choose l hl using some_lca e m
  refine ⟨l,hl,?_,by simp [overlap],by simp [overlap]⟩
  intro r s k
  obtain ⟨hr,hs⟩ := supported_pair (i:=overlap e) (.inl k)
  have back := no_back k
  obtain ⟨h,rfl⟩ := raw_shape.mp k
  have eq (a : Label (X e)) (ha : Support (overlap e) a) (v : Vertex e m)
      (hv : (graph e m).Least a v) : l a = v :=
    reach_antisym (hv.2 _ (hl _ ha).1) ((hl _ ha).2 _ hv.1)
  dsimp only
  rw [eq _ hs _ (top_lca e m)]
  refine ⟨top e m _,iff_of_false ?_ back⟩
  intro g
  have hi := reach_rank g
  rcases h with rfl|rfl
  · rw [eq _ hr _ (left_lca e m)] at hi
    simp only [graph,left,root] at hi
    omega
  rw [eq _ hr _ (right_lca e m)] at hi
  simp only [graph,right,root] at hi
  omega

end Obstruction

end TreeThresholdsDraft.Proof
