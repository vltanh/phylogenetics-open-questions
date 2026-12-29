module

public import FixedTreeParsimony.Pendant

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Cut

variable {n k : ℕ} {g : Augmentation} {E : Edges} {A : Augmentation → Prop} {f : Site}

theorem singleton_floor (hn : 0 < n) (hg : g.relaxed (base n) n)
    {x m : ℕ} (hx : x < 6*n+1) (h : Feasible g (singletonSite x) m) : 1 ≤ m := by
  let y := if x = 0 then 1 else 0
  have hy : y < 6*n+1 := by unfold y; split <;> omega
  have hxy : x ≠ y := by unfold y; split <;> omega
  have hm (z : ℕ) (hz : z < 6*n+1) : z ∈ leafLabels (base n) := by
    rwa [←List.mem_toFinset,(base_labels n).2,mem_range]
  exact min_positive hg (hm _ hx) (hm _ hy) (by simp [singletonSite,hxy]) h

theorem singleton_cost (n : ℕ) (f : Site) (x : ℕ) :
    ∃ σ, AtTips (witness n f) (singletonSite x) σ ∧
      changes (witness n f).takeTransfers σ ≤ 1 := by
  let σ := fun v : Vertex => decide (v = .inr x)
  refine ⟨σ,?_,?_⟩
  · intro v _ y hv
    change tags v = some y at hv
    cases v with
    | inl a => contradiction
    | inr z =>
      simp at hv
      simp [σ,singletonSite,hv,eq_comm]
  · obtain ⟨w,_,_⟩ := Draw.wired _ (drawing_free f n) (drawing_clean f n)
    have hs {e : Arc}
        (h : e ∈ (witness n f).takeTransfers.filter (fun a => σ a.1 ≠ σ a.2)) :
        e ∈ (drawing f n).arcs ∧ e.2 = .inr x := by
      obtain ⟨he,hσ⟩ := mem_filter.mp h
      rcases take_arcs.mp he with ⟨i,_,rfl⟩|⟨he,_⟩
      · simp [σ,event,donor,recv] at hσ
      · have h1 : e.1 ≠ .inr x := by
          intro h
          have h' := Draw.source _ (drawing_clean f n) he
          rw [h] at h'
          contradiction
        exact ⟨he,by simpa [σ,h1] using hσ⟩
    exact card_le_one.mpr fun _ he _ hd =>
      w.one_in (hs he).1 (hs hd).1 ((hs he).2.trans (hs hd).2.symm)

theorem split_bill (n : ℕ) (E : Edges) (fee : Site → ℕ) :
    ((separated n E).map fee).sum = ((data n E).map fee).sum +
      ∑ i ∈ range (6*n+1), fee (singletonSite i) := by
  rw [separated,List.map_append,List.sum_append,List.map_map,
    ←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rfl

theorem singleton_recover (hn : 0 < n) (hE : inside n E) (hk : k ≤ E.length)
    (wide : ∀ g, A g → g.relaxed (base n) n)
    {R : Fin (separated n E).length → Fin (separated n E).length → Prop}
    (h : ChoiceDecision A (separated n E) (cap n E - k + (6*n+1)) R) :
    ∃ f : Site, k ≤ cutSize E f := by
  obtain ⟨g,hg,fee,hf,h⟩ := partition_min wide h
  rw [split_bill] at h
  have hmin : 6*n+1 ≤ ∑ i ∈ range (6*n+1), fee (singletonSite i) := by
    simpa using sum_le_sum (s := range (6*n+1)) (f := fun _ => 1)
      (g := fun i => fee (singletonSite i))
      (fun i hi => singleton_floor hn hg (mem_range.mp hi) (hf _))
  have h' := hk.trans (margin_bound n E)
  exact cut_lower hE hg hf (by omega)

theorem super_fit (hk : k ≤ cutSize E f) (n : ℕ) :
    FitsBlock (witness n f).takeTransfers (witness n f).vertices (witness n f).labels
      (separated n E) (cap n E - k + (6*n+1)) := by
  obtain ⟨fee,hf⟩ := fixed_fees (witness n f) (witness n f).takeTransfers
  obtain ⟨m,hm,σ,hσ,hs⟩ := cut_upper n E f
  have h1 : ((data n E).map fee).sum ≤ m := by
    rw [sum_index]
    exact (sum_le_sum (g := fun i => changes (witness n f).takeTransfers (σ i))
      fun i _ => (hf _).2 _ ⟨_,hσ i,le_rfl⟩).trans hs
  have h2 : (∑ i ∈ range (6*n+1), fee (singletonSite i)) ≤ 6*n+1 := by
    simpa using sum_le_sum (s := range (6*n+1)) (g := fun _ => 1)
      (f := fun i => fee (singletonSite i)) (fun i _ => (hf _).2 _ (singleton_cost _ _ _))
  have h3 : ((separated n E).map fee).sum ≤ cap n E - k + (6*n+1) := by
    rw [split_bill]
    omega
  have h (i : Fin (separated n E).length) := (hf ((separated n E).get i)).1
  choose σ hσ using h
  rw [sum_index] at h3
  exact ⟨σ,fun i => (hσ i).1,(sum_le_sum fun i _ => (hσ i).2).trans h3⟩

theorem narrow {l : Alignment} {m : ℕ}
    {R : Fin l.length → Fin l.length → Prop}
    (hA : ∀ g : Augmentation, g.valid (base n) n → g.pendant → A g)
    (hfit : FitsBlock (witness n f).takeTransfers (witness n f).vertices
      (witness n f).labels l m) : ChoiceDecision A l m R := by
  obtain ⟨σ,hσ,hs⟩ := hfit
  exact ⟨_,hA _ (legal f n) (pendant n f),fun _ => _,σ,fun _ => Augmentation.take (legal f n),
    fun _ _ _ => rfl,hσ,hs⟩

end Cut

end
end FixedTreeParsimony
