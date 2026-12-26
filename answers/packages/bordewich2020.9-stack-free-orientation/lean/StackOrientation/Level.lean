module
public import StackOrientation.Strip
@[expose] public noncomputable section
namespace StackOrientation
open Finset

theorem strip_delete (t : ℕ) (ht : 0 < t) (d : ℕ) :
    ConnectedOn (base (4*t+2) (strip t)) ((Icc 1 (4*t)).erase d) := by
  let U := (Icc 1 (4*t)).erase d
  have mem (x) : x ∈ U ↔ x ≠ d ∧ 1 ≤ x ∧ x ≤ 4*t := by simp [U]
  have anchor (i : ℕ) (hi : i < t) :
      ∃ x ∈ U, 4*i+1 ≤ x ∧ x ≤ 4*i+2 ∧ (0 < i → x-2 ∈ U) := by
    by_cases m : d = 4*i+1 ∨ d+1 = 4*i
    · exact ⟨4*i+2,(mem _).mpr (by omega),by omega,by omega,fun _ => (mem _).mpr (by omega)⟩
    exact ⟨4*i+1,(mem _).mpr (by omega),by omega,by omega,fun _ => (mem _).mpr (by omega)⟩
  obtain ⟨a,ha,la,ua,_⟩ := anchor 0 ht
  apply cut_connected ⟨a,ha⟩
  intro S _ cl
  have same (u v) (hu : u ∈ U) (hv : v ∈ U) (arc : (u,v) ∈ strip t) :
      u ∈ S ↔ v ∈ S := by
    have h : (u,v) ∈ (base (4*t+2) (strip t)).edges :=
      mem_insert_of_mem (mem_filter.mpr ⟨arc,((mem _).mp hu).2.1⟩)
    exact cl u hu v hv (by rw [(strip_pattern ht).basic.canon (e:=(u,v)) h]; exact h)
  have part (i) (hi : i < t) (x) (hx : x ∈ U) (lx : 4*i+1 ≤ x) (ux : x ≤ 4*i+2)
      (v) (hv : v ∈ U) (lv : 4*i+1 ≤ v) (uv : v ≤ 4*i+4) : v ∈ S ↔ x ∈ S := by
    by_cases top : 4*i+3 ≤ v
    · exact (same x v hx hv (by simp [strip]; omega)).symm
    obtain ⟨w,hw,lw,uw⟩ : ∃ w ∈ U, 4*i+3 ≤ w ∧ w ≤ 4*i+4 := by
      by_cases m : d = 4*i+3
      · exact ⟨4*i+4,(mem _).mpr (by omega),by omega,by omega⟩
      exact ⟨4*i+3,(mem _).mpr (by omega),by omega,by omega⟩
    exact (same v w hv hw (by simp [strip]; omega)).trans
      (same x w hx hw (by simp [strip]; omega)).symm
  have all (i) (hi : i < t) (v) (hv : v ∈ U) (lv : 4*i+1 ≤ v) (uv : v ≤ 4*i+4) :
      v ∈ S ↔ a ∈ S := by
    induction i generalizing v with
    | zero => exact part _ hi _ ha la ua _ hv lv uv
    | succ i ih =>
      obtain ⟨x,hx,lx,ux,p⟩ := anchor _ hi
      have m := p (by omega)
      exact (part _ hi _ hx lx ux _ hv lv uv).trans
        ((same _ _ m hx (by simp [strip]; omega)).symm.trans
          (ih (by omega) _ m (by omega) (by omega)))
  have every (v) (hv : v ∈ U) : v ∈ S ↔ a ∈ S := by
    have := (mem _).mp hv
    exact all ((v-1)/4) (by omega) _ hv (by omega) (by omega)
  exact fun x hx y hy => (every x hx).trans (every y hy).symm

theorem strip_level (t : ℕ) (ht : 0 < t) :
    ∃ (G : Graph) (r : ℕ), Binary G ∧ (leaves G).card = 2 ∧
      r ∉ G.vertices ∧ Admits G r 0 ∧ HasLevel G (2*t) := by
  have p := strip_pattern ht
  have g := p.binary
  refine ⟨_,0,g,strip_leaf ht,by simp [base],p.admissible,?_,.inr ⟨Icc 1 (4*t),?_,(strip_rank ht).1⟩⟩
  · intro U h
    exact (rank_mono g.2.1 U h.1 h.2.2.1.1).trans (strip_rank ht).2.le
  refine ⟨?_,?_,?_,fun d _ => strip_delete t ht d⟩
  · intro v hv
    simp [base] at *
    omega
  · rw [Nat.card_Icc]; omega
  have eq : (Icc 1 (4*t)).erase 0 = Icc 1 (4*t) := erase_eq_of_notMem (by simp)
  rw [←eq]
  exact strip_delete t ht 0

end StackOrientation
