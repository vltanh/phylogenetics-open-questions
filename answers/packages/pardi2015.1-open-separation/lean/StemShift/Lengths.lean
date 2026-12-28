module

public import StemShift.RowDefs
public import StemShift.Obstruction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace StemShift.Example
open scoped Classical

variable {e : Edges} {D : Finset ℝ}

/-- A shifted root fork forces the length of the shift and the opposite assignment of parents. -/
lemma forced (e : Edges) {t : ℝ} (pos : 0 < t)
    (h : t ∈ row e (e.a+e.x) (e.d+e.b+e.w)) :
    t = e.d ∧ e.a+e.x = e.b+e.z ∧ e.d+e.b+e.w = e.c+e.y := by
  rcases h with ⟨h,_⟩|⟨ht,⟨_,hq⟩|k⟩|⟨_,hp,_⟩|⟨_,_,hq⟩
  · exact (pos.ne' h).elim
  · linarith only [hq,e.hd]
  · exact ⟨ht,k⟩
  · linarith only [hp,e.ha]
  · linarith only [hq,e.hd,e.hb]

lemma bottom (e : Edges) {t : ℝ} (h : t ∈ row e e.z e.w) (ne : t ≠ e.d+e.b) :
    e.z = e.x ∧ e.w = e.y := by
  rcases h with ⟨_,⟨_,hq⟩|⟨hp,_⟩⟩|⟨_,⟨_,hq⟩|⟨hp,_⟩⟩|⟨_,k⟩|⟨bad,_⟩
  · linarith only [hq,e.hd,e.hb]
  · linarith only [hp,e.hd,e.hb]
  · linarith only [hq,e.hb]
  · linarith only [hp,e.hb]
  · exact k
  exact (ne bad).elim

theorem necessary (e : Edges) (D : Finset ℝ) (nn : ∀ t ∈ D, 0 ≤ t)
    (zero : 0 ∈ D) (nontriv : ∃ t ∈ D, 0 < t) (possible : fits e D) :
    equalities e ∧ D = {0,e.d} := by
  obtain ⟨s,hn,all⟩ := possible
  obtain ⟨t,ht,pt⟩ := nontriv
  have repeatAt (d : ℝ) (hd : d ∈ D) (pd : 0 < d) :
      d = e.d ∧ e.a+e.x = e.b+e.z ∧ e.d+e.b+e.w = e.c+e.y := by
    apply forced e pd
    exact recurs D s (fun k => row e k.1 k.2) nn hn all d hd
      (e.a+e.x,e.d+e.b+e.w) (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
  obtain ⟨rfl,first,second⟩ := repeatAt t ht pt
  obtain ⟨q,hq,ne⟩ := descendant D _ _ (all (e.z,e.w)) zero _ pt ht
    (e.d+e.b) (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))
  obtain ⟨zx,wy⟩ := bottom e hq ne
  refine ⟨⟨by linarith only [first,zx],by linarith only [second,wy,first,zx],zx,wy⟩,?_⟩
  ext r
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hr
    rcases (nn r hr).eq_or_lt with h|h
    · exact Or.inl h.symm
    exact Or.inr (repeatAt r hr h).1
  rintro (rfl|rfl) <;> assumption


lemma addPair (d : ℝ) (s t : Set ℝ) :
    adds {0,d} s t ↔ ∀ y, y ∈ t ↔ y ∈ s ∨ y-d ∈ s := by
  unfold adds
  refine forall_congr' fun y => iff_congr Iff.rfl ?_
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a,rfl|rfl,x,hx,rfl⟩
    · exact Or.inl (by simpa)
    exact Or.inr (by simpa)
  rintro (hy|hy)
  · exact ⟨0,Or.inl rfl,y,hy,(zero_add y).symm⟩
  exact ⟨d,Or.inr rfl,y-d,hy,by ring⟩

theorem forkRows (e : Edges) (h : equalities e) (p q : ℝ) :
    adds {0,e.d} (base e p q) (row e p q) := by
  obtain ⟨b,c,z,w⟩ := h
  rw [addPair]
  intro t
  have same : lowerArms e p q ↔ rootArms e p q := by
    simp only [rootArms,lowerArms,b,c,z,w,or_comm]
  simp only [base,row,Set.mem_ofPred_eq,same,b,c,z,w,sub_eq_iff_eq_add,zero_add]
  ring_nf
  tauto

theorem singleRows (e : Edges) (h : equalities e) (x y : ℝ) (hy : y = x) :
    adds {0,e.d} {e.a+x,e.d+e.a+y} {e.a+x,e.d+e.b+y,e.d+e.c+x} := by
  rw [addPair]
  intro t
  simp only [h.1,h.2.1,hy,Set.mem_insert_iff,Set.mem_singleton_iff,sub_eq_iff_eq_add]
  ring_nf
  tauto

theorem characterize (e : Edges) (D : Finset ℝ) (nn : ∀ t ∈ D, 0 ≤ t)
    (zero : 0 ∈ D) (nontriv : ∃ t ∈ D, 0 < t) :
    fits e D ↔ equalities e ∧ D = {0,e.d} := by
  refine ⟨necessary e D nn zero nontriv,?_⟩
  rintro ⟨h,rfl⟩
  refine ⟨fun k => base e k.1 k.2,?_,fun k => forkRows e h k.1 k.2⟩
  rintro k t (⟨rfl,_⟩|⟨rfl|rfl,_⟩)
  · exact le_rfl
  · exact e.ha.le
  exact (add_pos e.hd e.ha).le

end StemShift.Example
