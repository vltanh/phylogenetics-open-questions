module

public import CoupledClusters.Link

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row}
variable {i j k c d x : ℕ} {a b z : V} {U S B D E J : Finset V} {F : Family}
variable {T : Plan P K} {keep : ℕ → Bool → Prop} {s : Bool}

lemma plug_out (T : Plan P K) (hc : c ≤ K.rank) (keep : ℕ → Bool → Prop) :
    post (wiring T keep) (plug c) = {localV c (symbols P K c)} := by
  ext a
  rw [mem_post,mem_wiring,mem_singleton]
  refine ⟨?_,fun e => Or.inl ⟨c,hc,rfl,e⟩⟩
  rintro (⟨d,_,e,k⟩|⟨_,_,_,_,_,_,e,_⟩|⟨_,_,_,_,_,e,_⟩)
  · exact plug_eq.mp e ▸ k
  · exact (plug_local e).elim
  exact (plug_local e).elim

lemma plug_in (hc : c ≤ K.rank) :
    a ∈ pre (wiring T keep) (plug c) ↔ 0 < c ∧ ∃ s, keep c s ∧ a = port K c s := by
  rw [mem_pre,mem_wiring]
  refine ⟨?_,fun ⟨p,m⟩ => Or.inr (Or.inr ⟨c,p,hc,by
    obtain ⟨b,k,e⟩ := m; exact ⟨b,k,e,rfl⟩⟩)⟩
  rintro (⟨_,_,_,e⟩|⟨_,_,_,_,_,_,_,e⟩|⟨j,p,_,s,h,r,e⟩)
  · exact (plug_local e).elim
  · exact (plug_local e).elim
  exact (plug_eq.mp e).symm ▸ And.intro p (Exists.intro s (And.intro h r))

lemma local_in (h : Entry T c D) :
    a ∈ pre (wiring T keep) (localV c D) ↔
      D = symbols P K c ∧ a = plug c ∨
      ∃ E ∈ T.parts c, Next (T.parts c) E D ∧ a = localV c E := by
  rw [mem_pre,mem_wiring]
  constructor
  · rintro (⟨d,m,e,k⟩|⟨d,E,B,he,hb,g,e,k⟩|⟨_,_,_,_,_,_,e⟩)
    · obtain ⟨rfl,k⟩ := h.eq (root_valid T m) k
      exact Or.inl ⟨k,e⟩
    · obtain ⟨rfl,rfl⟩ := h.eq (show Entry T d B from ⟨he.1,hb⟩) k
      exact Or.inr ⟨E,he.2,g,e⟩
    exact (local_plug e).elim
  rintro (⟨rfl,e⟩|⟨E,he,g,e⟩)
  · exact Or.inl ⟨c,h.1,e,rfl⟩
  exact Or.inr (Or.inl ⟨c,E,D,⟨h.1,he⟩,h.2,g,e,rfl⟩)

lemma local_one (h : Entry T c D) (keep : ℕ → Bool → Prop) :
    (pre (wiring T keep) (localV c D)).card = 1 := by
  let f := T.sound c h.1
  apply card_eq_one.mpr
  by_cases m : D = symbols P K c
  · refine ⟨plug c,?_⟩
    ext a
    rw [local_in h,mem_singleton]
    refine ⟨?_,fun e => Or.inl ⟨m,e⟩⟩
    rintro (⟨_,e⟩|⟨E,x,n,_⟩)
    · exact e
    exact (n.1.2 (m.symm ▸ (f.parts _ x).2)).elim
  obtain ⟨B,hb,b⟩ := next_exists f h.2 m
  refine ⟨localV c B,?_⟩
  ext a
  rw [local_in h,mem_singleton]
  refine ⟨?_,fun e => Or.inr ⟨B,hb,b,e⟩⟩
  rintro (⟨k,_⟩|⟨E,x,n,e⟩)
  · exact (m k).elim
  rw [e,next_unique f h.2 x hb n b]

lemma local_out (h : Entry T c D) :
    a ∈ post (wiring T keep) (localV c D) ↔
      (∃ E ∈ T.parts c, Next (T.parts c) D E ∧ a = localV c E) ∨
      ∃ j, 0 < j ∧ j ≤ K.rank ∧ ∃ s, keep j s ∧ c = K.donor j s ∧ D = {slot j s} ∧ a = plug j := by
  rw [mem_post,mem_wiring]
  constructor
  · rintro (⟨_,_,e,_⟩|⟨d,B,E,m,y,g,e,k⟩|⟨j,p,q,s,u,e,k⟩)
    · exact (local_plug e).elim
    · obtain ⟨rfl,rfl⟩ := h.eq m e
      exact Or.inl ⟨E,y,g,k⟩
    obtain ⟨r,d⟩ := h.eq (port_valid T p q s) e
    exact Or.inr ⟨j,p,q,s,u,r,d,k⟩
  rintro (⟨E,m,n,k⟩|⟨j,p,q,s,u,r,d,k⟩)
  · exact Or.inr (Or.inl ⟨c,D,E,h,m,n,rfl,k⟩)
  exact Or.inr (Or.inr ⟨j,p,q,s,u,by rw [port,r,d],k⟩)

lemma single_out (h : Entry T c {b}) :
    a ∈ post (wiring T keep) (localV c {b}) ↔
    ∃ j, 0 < j ∧ j ≤ K.rank ∧ ∃ s, keep j s ∧ c = K.donor j s ∧ b = slot j s ∧ a = plug j := by
  rw [local_out h]
  simp only [singleton_inj]
  refine ⟨?_,Or.inr⟩
  rintro (⟨E,he,n,_⟩|m)
  · have pos := card_pos.mpr ((T.sound _ h.1).parts _ he).1
    have lt := card_lt_card n.1
    rw [card_singleton] at lt
    omega
  exact m

lemma label_out (h : Entry T c {Sum.inl x}) (keep : ℕ → Bool → Prop) :
    post (wiring T keep) (localV c {Sum.inl x}) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a m
  obtain ⟨_,_,_,_,_,_,r,_⟩ := (single_out h).mp m
  exact nomatch r

lemma port_out (T : Plan P K) (p : 0 < j) (q : j ≤ K.rank) (s : Bool)
    (keep : ℕ → Bool → Prop) :
    post (wiring T keep) (port K j s) = if keep j s then {plug j} else ∅ := by
  ext a
  rw [port,single_out (port_valid T p q s)]
  by_cases k : keep j s
  · rw [ite_eq_left k,mem_singleton]
    refine ⟨?_,fun e => ⟨j,p,q,s,k,rfl,rfl,e⟩⟩
    rintro ⟨i,_,_,b,_,_,m,e⟩
    exact (slot_inj.mp m).1 ▸ e
  rw [ite_eq_right k]
  refine iff_of_false ?_ (notMem_empty _)
  rintro ⟨i,_,_,b,u,_,m,_⟩
  obtain ⟨rfl,rfl⟩ := slot_inj.mp m
  exact k u

lemma branch_out (h : Entry T c D) (big : 2 ≤ D.card)
    (he : E ∈ T.parts c) (hj : J ∈ T.parts c)
    (dis : Disjoint E J) (eq : E ∪ J = D) (keep : ℕ → Bool → Prop) :
    post (wiring T keep) (localV c D) = {localV c E,localV c J} := by
  ext a
  rw [local_out h,mem_insert,mem_singleton]
  have f := T.sound _ h.1
  constructor
  · rintro (⟨B,hb,m,rfl⟩|⟨_,_,_,_,_,_,rfl,_⟩)
    · exact (next_cases f he hj dis eq hb m).imp (congrArg _) (congrArg _)
    rw [card_singleton] at big
    omega
  rintro (a|a)
  · exact Or.inl ⟨E,he,next_split f he hj dis eq,a⟩
  exact Or.inl ⟨J,hj,next_split f hj he dis.symm ((union_comm _ _).trans eq),a⟩

end
end CoupledClustersChallenge
