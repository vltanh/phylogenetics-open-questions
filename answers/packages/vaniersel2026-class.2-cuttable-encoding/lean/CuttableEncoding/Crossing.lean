module

public import CuttableEncoding.Defs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace DistanceBarrier

variable {V : Type} {G J : SimpleGraph V} {x y : V} {n : ℕ} {level : V → ℕ}

def Step (G : SimpleGraph V) (level : V → ℕ) := ∀ ⦃a b⦄, G.Adj a b → level a ≤ level b + 1

lemma down (h : Step G level) (p : G.Walk x y) : level x ≤ p.length + level y := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact (h e).trans (by omega)

lemma cross (h : Step G level) (p : G.Walk x y) (hx : n ≤ level x) (hy : level y ≤ n) :
    ∃ t, level t = n ∧ ∃ q : G.Walk x t, q.length+n ≤ p.length+level y := by
  induction p with
  | nil => exact ⟨_,by omega,.nil,by omega⟩
  | @cons a b c e p ih =>
    by_cases eq : level a = n
    · exact ⟨a,eq,.nil,by simpa [←eq] using down h (.cons e p)⟩
    have hb := h e
    obtain ⟨t,ht,q,hq⟩ := ih (by omega) hy
    refine ⟨t,ht,.cons e q,?_⟩
    rw [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_cons]
    omega

lemma split_walk (p : G.Walk x y) (v : V) (hv : v ∈ p.support) :
    ∃ (q : G.Walk x v) (r : G.Walk v y), q.length + r.length = p.length := by
  induction p with
  | nil =>
    simp at hv
    subst v
    exact ⟨.nil,.nil,rfl⟩
  | cons e p ih =>
    rw [SimpleGraph.Walk.support_cons,List.mem_cons] at hv
    rcases hv with rfl|hv
    · exact ⟨.nil,.cons e p,zero_add _⟩
    obtain ⟨q,r,he⟩ := ih hv
    refine ⟨.cons e q,r,?_⟩
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma avoid (h : Step G level) (p : G.Walk x y) (hx : n ≤ level x) (hy : n ≤ level y)
    (short : p.length = G.dist x y)
    (bound : ∀ a b, level a = n → level b = n → ∃ q : G.Walk a b, q.length < n+n) :
    ∀ v ∈ p.support, level v ≠ 0 := by
  intro v hv h0
  obtain ⟨q,r,e⟩ := split_walk p v hv
  obtain ⟨a,ha,q',hq⟩ := cross h q hx (by omega)
  obtain ⟨b,hb,r',hr⟩ := cross h r.reverse hy (by omega)
  obtain ⟨s,hs⟩ := bound a b ha hb
  have bad := SimpleGraph.dist_le ((q'.append s).append r'.reverse)
  rw [SimpleGraph.Walk.length_reverse] at hr
  simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse] at bad
  omega

lemma avoid_dist (same : ∀ a b, level a ≠ 0 → level b ≠ 0 → G.Adj a b → J.Adj a b)
    (p : G.Walk x y) (h : ∀ v ∈ p.support, level v ≠ 0) : J.dist x y ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have good := fun v (hv : v ∈ p.support) => h v (List.mem_cons_of_mem _ hv)
    have je := same a b (h a (by simp)) (good b p.start_mem_support) e
    have le := je.reachable.dist_triangle_left c
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr je] at le
    rw [SimpleGraph.Walk.length_cons]
    have := ih good
    omega

lemma preserve (h : Step G level) (hx : n ≤ level x) (hy : n ≤ level y)
    (reach : G.Reachable x y)
    (bound : ∀ a b, level a = n → level b = n → ∃ q : G.Walk a b, q.length < n+n)
    (same : ∀ a b, level a ≠ 0 → level b ≠ 0 → G.Adj a b → J.Adj a b) :
    J.dist x y ≤ G.dist x y := by
  obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_dist
  exact (avoid_dist same p (avoid h p hx hy hp bound)).trans_eq hp

end DistanceBarrier

end CuttableEncodingProof
