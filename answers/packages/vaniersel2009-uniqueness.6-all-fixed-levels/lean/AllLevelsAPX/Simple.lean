module

public import AllLevelsAPX.Projection

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

def attached (N : Network) (B : Finset ℕ) (T : Finset Triple) (i : ℕ) : Prop :=
  masterX i ∈ support T ∧ ∃ p ∈ B, N.toGraph.indeg p = 2 ∧
    N.toGraph.rel p (N.leaf (dense T (masterX i)))

variable {k i j n p q x : ℕ} {B : Finset ℕ} {N : Network} {D : Digraph} {T : Finset Triple}

theorem stopped (none : N.toGraph.outdeg p = 0) (hit : N.toGraph.anc p q) : p = q := by
  rcases hit.cases_head with h|⟨u,e,_⟩
  · exact h
  · have low := (one_child e).trans (child_count _ _)
    rw [none] at low;contradiction

theorem simple_sink (hk : 1 ≤ k) (valid : Valid N n k) (trace : Subdivides k N n)
    (blob : block N.toGraph B) (all : ∀ C, block N.toGraph C → C ⊆ B)
    (trivial : ∀ p ∈ B, ∀ q ∉ B, N.toGraph.rel p q → N.toGraph.outdeg q = 0)
    (f : ℕ → ℕ) (inj : restrictedInjection k n f) (hit : realizesFrame k N f) :
    ∃ p ∈ B, N.toGraph.indeg p = 2 ∧ N.toGraph.rel p (N.leaf (f (slotX k))) := by
  obtain ⟨w,rails⟩ := trace f inj hit
  obtain ⟨allEdges,cap,maximal⟩ := trace_cover hk valid w
  have eq := maximal.2 B blob (all _ maximal.1)
  subst B
  rw [allEdges] at rails
  obtain ⟨a,b,_,_,e,g,ne⟩ := rails
  have F : FullBlock N w.C n k := ⟨valid,maximal,cap⟩
  obtain ⟨hp,hq,edge,path⟩ := (w.attach _ (slots hk).1).1
  refine ⟨_,hp,F.two_parents e.1 g.1 ne,?_⟩
  rw [← stopped (trivial _ hp _ hq edge) path]
  exact edge

theorem attached_guard (hk : 1 ≤ k) (valid : Valid N (support T).card k)
    (trace : Subdivides k N (support T).card)
    (blob : block N.toGraph B) (all : ∀ C, block N.toGraph C → C ⊆ B)
    (trivial : ∀ p ∈ B, ∀ q ∉ B, N.toGraph.rel p q → N.toGraph.outdeg q = 0)
    (sub : cell k D false true i ⊆ T) (full : guarded N T k D false true i) :
    attached N B T i := by
  have first := (local_arms k i i (arcAt D.A i).1 (arcAt D.A i).2 false).1
  have incl := first.trans ((subset_insert _ _).trans sub)
  have active := pattern_active k hk
  obtain ⟨ri,yes⟩ := stamp_witness (N := N) active incl (fun a h => full a (first h))
  exact ⟨by simpa [stamp] using support_stamp active incl (slots hk).1,
    by simpa [stamp] using simple_sink hk valid trace blob all trivial _ ri yes⟩

theorem unique_out (valid : Valid N n k) (hp : p ∈ N.V) (deg : N.toGraph.indeg p = 2)
    (e : N.toGraph.rel p q) (g : N.toGraph.rel p x) : q = x := by
  have ne : p ≠ N.root := fun eq => by rw [eq,valid.1.2.1] at deg;contradiction
  have out : N.toGraph.outdeg p = 1 := by
    rcases valid.2.2.2.2.2.2 _ hp ne with h|h
    · have := h.1;omega
    · exact h.2
  exact congrArg Prod.snd (card_le_one.mp ((child_count N p).trans out.le)
    (p,q) (mem_filter.mpr ⟨List.mem_toFinset.mpr e,rfl⟩)
    (p,x) (mem_filter.mpr ⟨List.mem_toFinset.mpr g,rfl⟩))

theorem attached_count (valid : Valid N (support T).card k)
    (blob : block N.toGraph B) (m : ℕ) :
    ((range m).filter (attached N B T)).card ≤ k := by
  let R := B.filter fun p => N.toGraph.indeg p = 2
  let U := (range m).filter (attached N B T)
  have exists_p (i : ℕ) : ∃ p, i ∈ U →
      p ∈ R ∧ N.toGraph.rel p (N.leaf (dense T (masterX i))) := by
    by_cases hi : i ∈ U
    · obtain ⟨p,hp,deg,e⟩ := (mem_filter.mp hi).2.2
      exact ⟨p,fun _ => ⟨mem_filter.mpr ⟨hp,deg⟩,e⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose parent hp using exists_p
  apply le_trans _ (valid.2.2.2.1 _ blob)
  apply card_le_card_of_injOn parent (fun i hi => (hp i hi).1)
  intro i hi j hj eq
  obtain ⟨h,arc⟩ := hp i hi
  obtain ⟨_,other⟩ := hp j hj
  rw [← eq] at other
  obtain ⟨hb,deg⟩ := mem_filter.mp h
  have same := unique_out valid (blob.2.1 hb) deg arc other
  have x := (mem_filter.mp hi).2.1
  have y := (mem_filter.mp hj).2.1
  have lab := dense_inj x y (valid.2.2.2.2.1 (mem_range.mpr (dense_valid x))
    (mem_range.mpr (dense_valid y)) same)
  unfold masterX at lab; omega

theorem simple_ceiling (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) (N : Network) (valid : Valid N (support (direct k D)).card k)
    (simple : Simple N) :
    score N (renumbered (direct k D)) ≤ baseDirect k D + k := by
  obtain ⟨B,blob,all,trivial⟩ := simple
  let T := direct k D
  have trace := projection k hk rigid _ _ valid
  have cap (i : ℕ) (hi : i ∈ range D.A.length) :
      localValue N T k D false true i ≤ packetSize k false + (if attached N B T i then 1 else 0) := by
    have sub : cell k D false true i ⊆ T := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
    have count := cell_card (k := k) (extra := false) (separate := true) ok (mem_range.mp hi)
    split
    · rw [← count]
      exact card_filter_le ..
    · rename_i no
      have lt : localValue N T k D false true i < (cell k D false true i).card := by
        apply card_lt_card
        refine ⟨filter_subset _ _,fun full => no (attached_guard hk valid trace blob all trivial sub ?_)⟩
        exact fun a ha => (mem_filter.mp (full (mem_insert_of_mem ha))).2
      omega
  have tot := sum_le_sum cap
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_range,Nat.mul_comm,sum_boole,Nat.cast_id] at tot
  rw [renumber_score (T := T) (cells_form ok k false true)]
  change ((cells k D false true).filter (accepts N T)).card ≤ _
  rw [cell_score_sum N T k ok]
  exact tot.trans (Nat.add_le_add_left (attached_count valid blob _) _)

end AllLevelsAPX
