module

public import TripartitionFibres.Assignment

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

open Network Spot
namespace Spine
variable {d k : ℕ} {x y : Spot d k}
variable (f : Assignment d k)

theorem roles (x : Spot d k) :
    (∃ i, x = send k i) ∨ (∃ j, x = get d j) ∨ x = p d k ∨
    (∃ i, x = fork d i) ∨ ∃ i, tip d i = x := by
  cases x with
  | a => exact .inr (.inr (.inr (.inr ⟨⟨0,by omega⟩,rfl⟩)))
  | z j => exact .inr (.inr (.inr (.inr ((tip_eq _).mpr (.inr (.inr ⟨j,rfl⟩))))))
  | h j => exact .inr (.inl ⟨some j,rfl⟩)
  | b i =>
    by_cases h₁ : i.val ≤ d
    · exact .inl ⟨⟨i.val,by omega⟩,rfl⟩
    by_cases h₂ : i.val = d+2
    · exact .inr (.inl ⟨none,congrArg b (Fin.ext h₂)⟩)
    by_cases h₃ : i.val = d+1
    · exact .inr (.inr (.inl (congrArg b (Fin.ext h₃))))
    by_cases h₄ : i.val = d+k+3
    · exact .inr (.inr (.inr (.inr ⟨⟨1,by omega⟩,congrArg b (Fin.ext h₄.symm)⟩)))
    exact .inr (.inr (.inr (.inl ⟨⟨i.val-(d+3),by omega⟩,by simp [fork,Fin.ext_iff];omega⟩)))

def ordinary (v : Spot d k) := ∀ j, v ≠ get d j

theorem ordinary_b (j : Index d k) : ordinary (b j) ↔ j.val ≠ d+2 := by
  refine ⟨fun hh he => hh none (congrArg b (Fin.ext he)),?_⟩
  intro h i
  cases i <;> simp [get,g,Fin.ext_iff,h]

theorem ordinary_p : ordinary (p d k) := by simp [p,ordinary_b]
theorem ordinary_fork (j : Fin k) : ordinary (fork d j) := by
  rw [fork,ordinary_b]
  dsimp
  omega

theorem ordinary_tip (j : Fin (k+2)) :
    ordinary (tip d j) ∧ tip d j ≠ start d k ∧ ∀ i, tip d j ≠ send k i := by
  rcases (tip_eq (tip d j)).mp ⟨j,rfl⟩ with he | he | ⟨i,he⟩
  · rw [he]
    refine ⟨fun l => ?_,by simp [start],by simp [send]⟩
    cases l <;> simp [get,g]
  · rw [he]
    simp [c,start,ordinary_b,send,Fin.ext_iff]
    constructor
    · omega
    · intro i; omega
  · rw [he]
    refine ⟨fun l => ?_,by simp [start],by simp [send]⟩
    cases l <;> simp [get,g]

theorem deg_child (v : Spot d k) (w : Spot d k) (e : base v w)
    (ho : ordinary w) : (full f).arc v w = true ∧ (full f).inDegree w = 1 := by
  refine ⟨edge.mpr (Or.inl e),in_one f ?_ ho⟩
  intro eq
  rw [eq] at e
  cases v <;> simp [start,base] at e

theorem simple_out {Q : Relation d k} {v w : Spot d k}
    (he : ∀ u, Q v u ↔ u = w) : (graph Q).outDegree v = 1 := by
  rw [← card_succ]
  exact card_eq_one.mpr ⟨w,by ext u; rw [out_set,he,mem_singleton]⟩

theorem pair_out {Q : Relation d k} {v w t : Spot d k}
    (hn : w ≠ t) (he : ∀ u, Q v u ↔ u = w ∨ u = t) : (graph Q).outDegree v = 2 := by
  rw [← card_succ]
  exact card_eq_two.mpr ⟨w,t,hn,by ext u; rw [out_set,he,mem_insert,mem_singleton]⟩

theorem sender_children (i : Fin (d+1)) :
    ∃ v, (∀ w, base (send k i) w ↔ w = v) ∧ ordinary v := by
  refine ⟨b ⟨i.val+1,by omega⟩,?_,?_⟩
  · intro w
    cases w <;> simp [base,send,Fin.ext_iff] <;> omega
  · rw [ordinary_b]
    dsimp
    omega

theorem sender_out (i : Fin (d+1)) :
    (full f).outDegree (send k i) = 2 ∧
      ∃ w, (full f).arc (send k i) w = true ∧ (full f).inDegree w = 1 := by
  obtain ⟨v,hv,ho⟩ := sender_children (k:=k) i
  exact ⟨pair_out (ho (f i)) (fun y => by rw [links,hv,jump_from]),
    v,deg_child f _ _ ((hv v).mpr rfl) ho⟩

theorem receiver_out (j : Option (Fin k)) :
    (full f).outDegree (get d j) = 1 ∧
      ∃ w, (full f).arc (get d j) w = true ∧ (full f).inDegree w = 1 := by
  have hn : ∀ i : Fin (d+1), get d j ≠ send k i := fun _ => Ne.symm send_ne_get
  have aux : ∃ v, (∀ w, base (get d j) w ↔ w = v) ∧ ordinary v := by
    cases j with
    | none =>
      refine ⟨b ⟨d+3,by omega⟩,?_,?_⟩
      · intro w
        cases w <;> simp [base,get,g,Fin.ext_iff]; omega
      · simp [ordinary_b]
    | some l =>
      refine ⟨z l,?_,fun w => ?_⟩
      · intro u
        cases u <;> simp [base,get,eq_comm]
      · cases w <;> simp [get,g]
  obtain ⟨v,hv,ho⟩ := aux
  exact ⟨simple_out (w := v) (fun y => by simp only [links,hv,no_jump_from f hn,or_false]),
    v,deg_child f _ _ ((hv v).mpr rfl) ho⟩

def branch (v : Spot d k) := v = p d k ∨ ∃ i, v = fork d i

theorem branch_out (hv : branch x) : (full f).inDegree x = 1 ∧
    (full f).outDegree x = 2 ∧
      ∃ w, (full f).arc x w = true ∧ (full f).inDegree w = 1 := by
  have hn : ∀ i : Fin (d+1), x ≠ send k i := by
    rcases hv with rfl | ⟨j,rfl⟩ <;> simp [p,fork,send,Fin.ext_iff] <;> omega
  have ho : ordinary x := by
    rcases hv with rfl | ⟨j,rfl⟩
    · exact ordinary_p
    exact ordinary_fork _
  refine ⟨in_one f (hn ⟨0,by omega⟩) ho,?_⟩
  have ha : ∀ y, links f x y ↔ base x y :=
    fun y => by simp only [links,no_jump_from f hn,or_false]
  rcases hv with rfl | ⟨j,rfl⟩
  · have hh : ordinary (Spot.a (d:=d) (k:=k)) := by intro l;cases l <;> simp [get,g]
    refine ⟨pair_out (w := a) (t := g d k) (by simp [g]) ?_,a,deg_child f _ _ rfl hh⟩
    intro v
    rw [ha]
    cases v <;> simp [p,g,base,Fin.ext_iff]; omega
  · let y : Spot d k := b ⟨d+3+j.val+1,by omega⟩
    have hh : ordinary y := by unfold y;rw [ordinary_b];dsimp;omega
    refine ⟨pair_out (w := y) (t := h j) (by simp [y]) ?_,y,deg_child f _ _ rfl hh⟩
    intro v
    rw [ha]
    cases v <;> simp [fork,y,base,Fin.ext_iff] <;> omega

theorem tip_degrees (i : Fin (k+2)) :
    (full f).inDegree (tip d i) = 1 ∧ (full f).outDegree (tip d i) = 0 := by
  obtain ⟨ho,hn,ht⟩ := ordinary_tip (d:=d) i
  refine ⟨in_one f hn ho,?_⟩
  rw [← card_succ,card_eq_zero]
  ext w
  rw [out_set,links]
  simp only [no_jump_from f ht,or_false,notMem_empty,iff_false]
  rcases (tip_eq (tip d i)).mp ⟨i,rfl⟩ with he | he | ⟨j,he⟩ <;> rw [he] <;>
    cases w <;> simp [base,c] <;> omega

end Spine

namespace Spine
variable {d k : ℕ}
variable (f : Assignment d k)

theorem vertex_roles (v : Spot d k) :
    (∃ i, v = send k i) ∨ (∃ j, v = get d j) ∨ branch v ∨ ∃ i, tip d i = v := by
  have := roles v
  unfold branch
  tauto

theorem arbitrary (hs : Function.Surjective f) : (full f).treeChildArbitraryIndegree := by
  have hh := valid (form f)
  refine ⟨hh.1,hh.2,in_root f,(sender_out f ⟨0,by omega⟩).1,tip_inj d k,?_,
    fun i => (tip_degrees f i).1,?_,?_⟩
  · intro v
    constructor
    · intro ho
      rcases vertex_roles v with ⟨i,rfl⟩ | ⟨j,rfl⟩ | hb | hv
      · rw [(sender_out f i).1] at ho; contradiction
      · rw [(receiver_out f j).1] at ho; contradiction
      · rw [(branch_out f hb).2.1] at ho; contradiction
      exact hv
    · rintro ⟨i,rfl⟩
      exact (tip_degrees f i).2
  · intro v hne hpos
    rcases vertex_roles v with ⟨i,rfl⟩ | ⟨j,rfl⟩ | hb | ⟨i,rfl⟩
    · exact Or.inl ⟨in_one f hne (fun _ => send_ne_get),(sender_out f i).1⟩
    · exact Or.inr ⟨by rw [in_get];have := many_pos f hs j;omega,(receiver_out f j).1⟩
    · exact Or.inl ⟨(branch_out f hb).1,(branch_out f hb).2.1⟩
    · exact (hpos.ne' (tip_degrees f i).2).elim
  · intro v hpos
    rcases vertex_roles v with ⟨i,rfl⟩ | ⟨j,rfl⟩ | hb | ⟨i,rfl⟩
    · exact (sender_out f i).2
    · exact (receiver_out f j).2
    · exact (branch_out f hb).2.2
    · exact (hpos.ne' (tip_degrees f i).2).elim

theorem binary (hb : Function.Bijective f) : (full f).treeChildBinary := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,_,a₉⟩ := arbitrary f hb.2
  refine ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,?_,a₉⟩
  intro v hne hpos
  rcases vertex_roles v with ⟨i,rfl⟩ | ⟨j,rfl⟩ | ha | ⟨i,rfl⟩
  · exact Or.inl ⟨in_one f hne (fun _ => send_ne_get),(sender_out f i).1⟩
  · exact Or.inr ⟨by rw [in_get,many_one f hb],(receiver_out f j).1⟩
  · exact Or.inl ⟨(branch_out f ha).1,(branch_out f ha).2.1⟩
  · exact (hpos.ne' (tip_degrees f i).2).elim

theorem spine_rigid (u : Assignment d k) {e : Spot d k ≃ Spot d k}
    (he : Relabel (full f) (full u) e) (i : Index d k) : e (b i) = b i := by
  have ec : e (c d k) = c d k := he.leaf ⟨1,by omega⟩
  have hr (x y) : sees x y ↔ sees (e x) (e y) := by
    rw [← reach (form f),← reach (form u),he.reach]
  have hh : sees (e (b i)) (c d k) :=
    ec ▸ (hr (b i) (c d k)).mp (by simp [sees,c]; omega)
  have hm : ∃ j, e (b i) = b j := by
    cases eq : e (b i) <;> rw [eq] at hh <;> simp [sees,c] at *
  obtain ⟨j,hj⟩ := hm
  have ht : (full f).anc (b i) = ((full f).anc (e (b i))).map e.symm.toEmbedding := by
    ext x
    rw [mem_map_equiv]
    rw [Equiv.symm_symm,mem_anc,mem_anc,reach (form f),reach (form f)]
    exact hr x _
  have heq : ((full f).anc (b i)).card = ((full f).anc (b j)).card := by
    rw [ht,hj,card_map]
  have hi : i.val = j.val := by
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact ((anc_lt (valid (form f)) (spine_path (form f) i j h.le)
        (fun hh => h.ne (congrArg Fin.val (Spot.b.inj hh)))).ne heq).elim
    · exact h
    · exact ((anc_lt (valid (form f)) (spine_path (form f) j i h.le)
        (fun hh => h.ne (congrArg Fin.val (Spot.b.inj hh)))).ne heq.symm).elim
  rw [hj,Fin.ext hi]

theorem assignments_equal (u : Assignment d k) (iso : ArcIso (full f) (full u)) : f = u := by
  obtain ⟨e,hr,hl,ha⟩ := iso
  have he : Relabel (full f) (full u) e := ⟨hr,hl,ha⟩
  have recfix (j : Option (Fin k)) : e (get d j) = get d j := by
    cases j with
    | none => exact spine_rigid f u he _
    | some j =>
      have t : tip d (k:=k) ⟨j.val+2,by omega⟩ = z j := by simp [tip]
      have ht : e (z j) = z j := by rw [← t];exact hl ⟨j.val+2,by omega⟩
      have hi : (full u).inDegree (z j) = 1 := by rw [← t];exact (tip_degrees u _).1
      have hz : (full f).arc (Spot.h j) (z j) = true := edge.mpr (Or.inl rfl)
      rw [he.edge,ht] at hz
      exact unique_parent hi hz (edge.mpr (Or.inl rfl))
  funext i
  have h₁ : (full f).arc (send k i) (get d (f i)) = true := edge.mpr
    (Or.inr ⟨i,rfl,rfl⟩)
  rw [he.edge,recfix,show e (send k i) = send k i from spine_rigid f u he _] at h₁
  have h₂ := (links_edge u).mp h₁
  exact get_inj.mp ((jump_from u).mp (h₂.resolve_left (jump_neq f ⟨i,rfl,rfl⟩)))
end Spine

end TripartitionFibresChallenge
