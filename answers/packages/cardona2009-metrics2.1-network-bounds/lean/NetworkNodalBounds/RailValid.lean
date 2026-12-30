module

public import NetworkNodalBounds.RailDegrees

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Family
variable {n : ℕ} (p : Fin n ≃ Fin n) {x y z : FamilyVertex n} {i j : Fin n}


theorem prior (hn : 3 ≤ n) (x : FamilyVertex n) (hx : x ≠ root n) : ∃ y, R y x := by
  rcases forms x with rfl|⟨i,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · exact (hx rfl).elim
  · exact ⟨_,(in_tip hn i _).mpr rfl⟩
  · exact ⟨_,(in_A k _).mpr rfl⟩
  · exact ⟨_,(in_B k _).mpr rfl⟩
  exact ⟨_,(in_H k _).mpr (Or.inl rfl)⟩

theorem valid (hn : 3 ≤ n) : (familyNetwork p).Valid := by
  constructor
  · intro x
    change (familyNetwork p).Reaches (root n) (x : FamilyVertex n)
    induction x using (measure (weight p)).wf.induction with
    | h x ih =>
      by_cases he : x = root n
      · rw [he]; exact reaches_self _
      obtain ⟨y,hy⟩ := prior hn x he
      exact reaches_trans (ih y (time_step p hn _ _ hy).1) (edge_reaches hy)
  intro x t ht
  have := length_weight (weight p) (fun u v a => (time_step p hn u v a).1) ht
  have := length_pos ht
  omega

theorem labels (hn : 3 ≤ n) (x : FamilyVertex n) : (familyNetwork p).outDegree x = 0 ↔
    ∃ i, (familyNetwork p).label i = x := by
  constructor
  · intro h
    rcases forms x with rfl|⟨i,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
    · simp [degree_root p hn] at h
    · exact ⟨p.symm i,by change tip (p (p.symm i)) = tip i;rw [Equiv.apply_symm_apply]⟩
    · simp [degree_A p hn] at h
    · simp at h
    simp [degree_H p hn] at h
  rintro ⟨i,rfl⟩
  exact degree_tip p (p i)

theorem ordinaryA (hn : 3 ≤ n) (k : St n) : (familyNetwork p).IsTreeVertex (nextA hn k) := by
  unfold nextA
  split <;> simp [IsTreeVertex,it p hn]

theorem ordinaryB (hn : 3 ≤ n) (k : St n) : (familyNetwork p).IsTreeVertex (nextB hn k) := by
  unfold nextB
  split <;> simp [IsTreeVertex,it p hn]

theorem is_tctc (hn : 3 ≤ n) : (familyNetwork p).IsTCTC := by
  refine ⟨ir p,(valid p hn).1,(valid p hn).2,?_,labels p hn,?_,?_,?_,
    tick,fun x y a => (time_step p hn x y a).2⟩
  · intro i j he
    change tip (p i) = tip (p j) at he
    simpa [tip] using he
  · intro x
    rcases forms x with rfl|⟨i,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩ <;>
      simp [IsTreeVertex,degree_root p hn,degree_A p hn]
  · intro x h
    rcases forms x with rfl|⟨i,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩ <;>
      simp [IsTreeVertex,it p hn] at h
    refine ⟨degree_H p hn k, fun y a => ?_⟩
    rw [(out_H hn _ _).mp a]
    exact ordinaryB p hn k
  intro x h
  rcases forms x with rfl|⟨i,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · exact ⟨_,(out_root hn _).mpr (Or.inl rfl),by simp [IsTreeVertex]⟩
  · simp at h
  · exact ⟨_,(out_A hn _ _).mpr (Or.inr rfl),ordinaryA p hn k⟩
  · exact ⟨_,(out_B k _).mpr (Or.inr rfl),by simp [IsTreeVertex,it p hn]⟩
  exact ⟨_,(out_H hn _ _).mpr rfl,ordinaryB p hn k⟩


end Family

open Family

theorem family_network_valid {n : ℕ} (hn : 3 ≤ n) (p : Fin n ≃ Fin n) :
    (familyNetwork p).IsTCTC ∧ (familyNetwork p).IsBinary := by
  refine ⟨is_tctc p hn,fun x => ?_⟩
  rcases forms x with rfl|⟨i,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩ <;>
    simp [it p hn,degree_root p hn,degree_A p hn,degree_H p hn]

end NetworkNodalBoundsChallenge
