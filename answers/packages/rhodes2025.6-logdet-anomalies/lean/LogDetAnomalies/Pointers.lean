module

public import LogDetAnomalies.PointerDefs
public import LogDetAnomalies.Criterion

@[expose] public section

namespace LogDetAnomalies

theorem pointer_change {H : Type*} (level : H → ℕ) (parent : H → Bool → H)
    (hit : (H → Bool) → H → Prop) (ok : routed level parent hit)
    (s t : H → Bool) (v : H) (agree : ∀ w, w ≠ v → s w = t w)
    (success : hit t v) (x : H) (h : hit s x) : hit t x := by
  suffices ∀ n w, level w < n → hit s w → hit t w from this _ x (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intro w hw; omega
  | succ n ih =>
    intro w hw hs
    by_cases hv : w = v
    · rwa [hv]
    rcases ok w with good|bad|⟨rank,step⟩
    · exact good _
    · exact (bad s hs).elim
    rw [step,← agree w hv]
    exact ih _ (by have := rank (s w); omega) ((step s).mp hs)

theorem splice_pointers {H : Type*} [DecidableEq H] (level : H → ℕ)
    (parent : H → Bool → H) (hit : (H → Bool) → H → Prop)
    (ok : routed level parent hit) (α : H → ℝ)
    (s t : H → Bool) (fixed : ∀ h, α h = 1 → s h = t h) (v : H) (hv : hit t v) :
    ∃ (s' : H → Bool) (D : Finset H),
      (∀ h, α h = 1 → s' h = t h) ∧ (∀ h ∈ D, s' h = t h) ∧
      (∀ w, hit s w → hit s' w) ∧ (∀ z : H → Bool, (∀ h ∈ D, z h = t h) → hit z v) := by
  induction v using (measure level).wf.induction with
  | h v ih =>
    rcases ok v with good|bad|⟨rank,step⟩
    · exact ⟨s,∅,fixed,by simp,fun _ h => h,fun z _ => good z⟩
    · exact (bad t hv).elim
    obtain ⟨s',D,hf,hd,keep,force⟩ :=
      ih (parent v (t v)) (rank _) ((step t).mp hv)
    let s'' := Function.update s' v (t v)
    have same (h) (ne : h ≠ v) : s' h = s'' h := by simp [s'',ne]
    have atV : s'' v = t v := by simp [s'']
    have hd' (h) (hh : h ∈ D) : s'' h = t h := by
      by_cases he : h = v
      · rwa [he]
      · exact (same h he).symm.trans (hd h hh)
    have success : hit s'' v := by rw [step, atV]; exact force _ hd'
    refine ⟨s'',insert v D,?_,?_,?_,?_⟩
    · intro h hh
      by_cases he : h = v
      · rwa [he]
      · exact (same h he).symm.trans (hf h hh)
    · intro h hh
      rcases Finset.mem_insert.mp hh with rfl|hD
      · exact atV
      · exact hd' h hD
    · exact fun w hw => pointer_change level parent hit ok s' s'' v same success w (keep w hw)
    · intro z hz
      rw [step,hz v (Finset.mem_insert_self v D)]
      exact force z (fun h hh => hz h (Finset.mem_insert_of_mem hh))

theorem route_splice {E H : Type*} [DecidableEq E] [DecidableEq H]
    (α : H → ℝ) (A : (H → Bool) → List E) (C : (H → Bool) → Finset E)
    (ok : routeTable A C) : canSplice α A C := by
  intro x hx e ha hc
  obtain ⟨level,parent,hit,v,z,routed',hA,hC⟩ := ok e
  obtain ⟨s,D,hf,hd,keep,force⟩ := splice_pointers level parent hit routed' α
    (firstSwitch x) (secondSwitch x) hx z ((hC _).mp hc)
  refine ⟨fun h => (s h,secondSwitch x h),hf,rfl,(hA _).mpr (keep v ((hA _).mp ha)),D,hd,?_⟩
  exact fun u hu => (hC _).mpr (force u hu)

theorem network_structure_iff {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (a b : E → ℝ) (s R z : ℝ) (hs : 0 < s) (hz : 0 < z)
    (he : ∀ e, 0 ≤ a e ∧ a e < b e ∧ b e ≤ R)
    (α : H → ℝ) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (hl : ∀ t, chronological a b R 0 (A t)) (hn : ∀ t, (A t).Nodup)
    (table : routeTable A C) :
    witness α A B C ↔
      ∃ (p : H → ℝ) (k : E → ℝ), (∀ h, p h ∈ Set.Ioo (0:ℝ) 1) ∧
        (∀ e, 0 < k e) ∧
        populationLogDet (meanValue a b k s (rootTransform s z R)
          (switchProb p α) (A ∘ firstSwitch) (C ∘ secondSwitch)) <
        populationLogDet (meanValue a b k s (rootTransform s z R)
          (switchProb p α) (A ∘ firstSwitch) (B ∘ secondSwitch)) := by
  exact structure_iff a b s R z hs hz he α ha A B C hl hn (route_splice α A C table)

end LogDetAnomalies
