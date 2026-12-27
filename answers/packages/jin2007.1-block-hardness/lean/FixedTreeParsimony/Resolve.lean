module

public import FixedTreeParsimony.Words

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Resolve

variable {α ι : Type} [Fintype ι] {R : ℕ → Word ι}

abbrev Task (α : Type) (R : ℕ → Word ι) := α × Parcel R

def titles (q : List (Task α R)) := q.flatMap (fun t => t.2.labels)

def bill (σ : α → Word ι) (q : List (Task α R)) :=
  (q.map (fun t => t.2.near (σ t.1))).sum

def Pack (R : ℕ → Word ι) (σ : α → Word ι) (b : Word ι) (P : α → Prop) (k : ℕ) : Prop :=
  ∀ q : List (Task α R), q ≠ [] → (∀ t ∈ q, P t.1) →
    ∃ p : Parcel R, p.labels.Perm (titles q) ∧ p.near b ≤ k + bill σ q

variable {σ : α → Word ι} {b : Word ι} {P : α → Prop} {k : ℕ}

theorem same (R : ℕ → Word ι) (σ : α → Word ι) (v : α) :
    Pack R σ (σ v) (· = v) 0 := by
  intro q hq hp
  induction q with
  | nil => contradiction
  | cons t q ih =>
    have ht := hp _ (List.mem_cons_self ..)
    by_cases hn : q = []
    · subst q
      exact ⟨t.2, by simp [titles], by simp [bill,ht]⟩
    obtain ⟨p,hl,hc⟩ := ih hn (fun t h => hp _ (List.mem_cons_of_mem _ h))
    refine ⟨Parcel.fork (σ v) t.2 p, ?_, ?_⟩
    · simpa [titles] using hl.append_left t.2.labels
    · simp only [Parcel.near,Parcel.fork_cost,Parcel.fork_top,ham_self,add_zero]
      change _ ≤ 0 + (t.2.near (σ t.1) + bill σ q)
      rw [ht,Nat.zero_add]
      exact Nat.add_le_add_left (by simpa [Parcel.near] using hc) _

theorem extend (h : Pack R σ b P k) {u : α} (hu : P u) (v : α) :
    Pack R σ b (fun w => P w ∨ w = v) (k + ham (σ u) (σ v)) := by
  intro q hq hp
  let test := fun t : Task α R => decide (t.1 = v)
  let l := q.filter test
  let r := q.filter (fun t => !test t)
  have hperm : (l ++ r).Perm q := List.filter_append_perm _ _
  have hr : ∀ t ∈ r, P t.1 := by
    intro t ht
    obtain ⟨hm,he⟩ := List.mem_filter.mp ht
    exact (hp _ hm).resolve_right (by simpa [test] using he)
  have ht : (titles l ++ titles r).Perm (titles q) := by
    simpa [titles] using hperm.flatMap_right (fun t => t.2.labels)
  have hc : bill σ l + bill σ r = bill σ q := by
    simpa [bill] using (hperm.map (fun t => t.2.near (σ t.1))).sum_eq
  by_cases hl : l = []
  · rw [hl] at hperm ht hc
    have hnr : r ≠ [] := by
      intro he
      rw [he] at hperm
      simp [hq] at hperm
    obtain ⟨p,h1,h2⟩ := h r hnr hr
    exact ⟨p,h1.trans (by simpa [titles] using ht), by omega⟩
  obtain ⟨p,h1,h2⟩ := same R σ v l hl (by
    intro t ht
    exact of_decide_eq_true (List.mem_filter.mp ht).2)
  obtain ⟨p',h1',h2'⟩ := h ((u,p)::r) (by simp) (by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact hu
    · exact hr _ ht)
  refine ⟨p',h1'.trans ((h1.append_right _).trans ht),?_⟩
  change p'.near b ≤ k + (p.near (σ u) + bill σ r) at h2'
  have hm := ham_tri (σ u) (σ v) p.top
  unfold Parcel.near at h2 h2'
  unfold Parcel.near
  omega

def Stable (a : Finset (α × α)) (P : α → Prop) : Prop :=
  ∀ e ∈ a, P e.1 ↔ P e.2

/-- A single edge across a cut lets the packing invariant absorb a vertex. -/
theorem grow (a : Finset (α × α)) (h : Pack R σ b P k) :
    ∃ Q : α → Prop, (∀ u, P u → Q u) ∧ Stable a Q ∧ Pack R σ b Q (k + energy a σ) := by
  induction a using Finset.strongInductionOn generalizing P k with
  | _ a ih =>
    by_cases hs : Stable a P
    · refine ⟨P,fun _ hx => hx,hs,?_⟩
      intro q hn hq
      obtain ⟨p,hp,hc⟩ := h _ hn hq
      exact ⟨p,hp,by omega⟩
    unfold Stable at hs
    push Not at hs
    obtain ⟨e,he,hn⟩ := hs
    have hp : Pack R σ b (fun w => P w ∨ w = e.1 ∨ w = e.2) (k + price σ e) := by
      intro q hq hf
      by_cases hx : P e.1
      · exact extend h hx e.2 q hq (by
          intro t ht
          have := hf _ ht
          grind)
      · have hy : P e.2 := by grind
        unfold price
        rw [ham_symm]
        exact extend h hy e.1 q hq (by
          intro t ht
          have := hf _ ht
          grind)
    obtain ⟨Q,hQ,hS,hP⟩ := ih (a.erase e) (erase_ssubset he) hp
    refine ⟨Q,fun _ h => hQ _ (Or.inl h),?_,?_⟩
    · intro f hf
      by_cases hfe : f = e
      · subst f
        exact iff_of_true (hQ _ (by simp)) (hQ _ (by simp))
      · exact hS _ (mem_erase.mpr ⟨hfe,hf⟩)
    · unfold energy at *
      rwa [Nat.add_assoc, add_sum_erase _ _ he] at hP

theorem resolve (a : Finset (α × α)) (σ : α → Word ι) (v : α)
    {n : ℕ} (hn : 0 < n)
    (h : ∀ x < n, ∃ u, σ u = R x ∧ ∀ Q, Stable a Q → Q v → Q u) :
    ∃ p : Parcel R, onTaxa p.shape n ∧ p.near (σ v) ≤ energy a σ := by
  obtain ⟨Q,hq,hs,hp⟩ := grow a (same R σ v)
  have h' (x : ℕ) : ∃ u, x < n → σ u = R x ∧ Q u := by
    by_cases hx : x < n
    · obtain ⟨u,hu,hr⟩ := h _ hx
      exact ⟨u,fun _ => ⟨hu,hr Q hs (hq _ rfl)⟩⟩
    · exact ⟨v,fun h => (hx h).elim⟩
  choose u hu using h'
  let f := fun x => (u x,Parcel.tip R x)
  let q := (List.range n).map f
  have hne : q ≠ [] := by simp [q,hn.ne']
  obtain ⟨p,hp,hc⟩ := hp q hne (by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact (hu _ (List.mem_range.mp hx)).2)
  have hl : p.labels.Perm (List.range n) := by simpa [q,titles,f,List.flatMap_map,Function.comp_def] using hp
  have hbill : bill σ q = 0 := by
    unfold bill
    apply List.sum_eq_zero
    intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    simp [f,Parcel.near,(hu _ (List.mem_range.mp hx)).1]
  refine ⟨p,⟨hl.nodup_iff.mpr List.nodup_range,?_⟩,by simpa [hbill] using hc⟩
  rw [←List.toFinset_range n]
  ext x
  exact List.mem_toFinset.trans (hl.mem_iff.trans List.mem_toFinset.symm)

end Resolve

end
end FixedTreeParsimony
