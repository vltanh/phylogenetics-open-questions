module

public import CassThreeTrees.Laminar

@[expose] public section
namespace CassThreeTrees

section

open Finset

variable {G : Digraph} {S : Finset Nat} {r a b v : Nat} {L : Taxon → Nat}
  {f g : Nat → Nat}

theorem Switching.parent (h : Switching G S r f) (hv : v ∈ S) (hr : v ≠ r) :
    f v ∈ S ∧ f v < v := (mem_filter.mp (h.choose v hv hr)).2

theorem Represents.switch (h : Represents G S r L) : ∃ f, Switching G S r f := by
  obtain ⟨w,_,hw,_⟩ := h.showCluster 3 (by decide +kernel)
  exact ⟨w,hw⟩

theorem Anc.self (f : Nat → Nat) (v : Nat) : Anc f v v := ⟨0,rfl⟩

theorem Anc.trans (h : Anc f a b) (t : Anc f b v) : Anc f a v := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := t
  exact ⟨m+n,by rw [Function.iterate_add_apply,hn,hm]⟩

theorem Anc.prev (h : Anc f a v) (hne : a ≠ v) : Anc f a (f v) := by
  obtain ⟨_|n,hn⟩ := h
  · exact False.elim (hne hn.symm)
  exact ⟨n,by rw [Function.iterate_succ_apply] at hn; exact hn⟩

theorem Anc.le (h : Anc f a v) (hf : Switching G S r f) : a ≤ v := by
  obtain ⟨n,rfl⟩ := h
  induction n generalizing v with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih.trans (hf.down v)

theorem Anc.order (h : Anc f a v) (t : Anc f b v) (hf : Switching G S r f)
    (hab : a ≤ b) : Anc f a b := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := t
  rcases Nat.le_total n m with h|h
  · exact ⟨m-n,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel h]⟩
  have he : Anc f (f^[n] v) (f^[m] v) :=
    ⟨n-m,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel h]⟩
  rw [le_antisymm hab (he.le hf)]
  exact self _ _

theorem Anc.nested (hf : Switching G S r f) (a b : Nat) (L : Taxon → Nat)
    (P : Taxon → Prop) :
    Nested (fun i => P i ∧ Anc f a (L i)) (fun i => P i ∧ Anc f b (L i)) := by
  by_cases h : ∃ i, P i ∧ Anc f a (L i) ∧ Anc f b (L i)
  · obtain ⟨i,_,ha,hb⟩ := h
    rcases Nat.le_total a b with t|t
    · exact .inr (.inr fun _ h => ⟨h.1,(ha.order hb hf t).trans h.2⟩)
    · exact .inr (.inl fun _ h => ⟨h.1,(hb.order ha hf t).trans h.2⟩)
  · exact .inl fun i ha hb => h ⟨i,ha.1,ha.2,hb.2⟩

theorem Anc.agree (h : Anc f a v) (hS : Represents G S r L) (hf : Switching G S r f)
    (ha : a ∈ S) (hv : v ∈ S)
    (eq : ∀ w ∈ S, Anc f w v → a < w → f w = g w) : Anc g a v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hav : a = v
    · subst v
      exact Anc.self _ _
    have hlt : a < v := lt_of_le_of_ne (h.le hf) hav
    have hrv := (hS.least a ha).trans_lt hlt
    obtain ⟨hm,lt⟩ := hf.parent hv hrv.ne'
    apply (ih (f v) lt (h.prev hav) hm ?_).trans
    · exact ⟨1,(eq v hv (Anc.self f v) hlt).symm⟩
    · exact fun w hw hu => eq w hw (hu.trans ⟨1,rfl⟩)

end

end CassThreeTrees
