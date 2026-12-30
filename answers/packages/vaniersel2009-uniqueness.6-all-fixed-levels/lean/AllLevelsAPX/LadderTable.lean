module

public import AllLevelsAPX.LadderSets

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

namespace Ladder
variable {k i j a b x : ℕ}

theorem apart (k : ℕ) : Disjoint (body k) (leaves k) := by
  rw [disjoint_left]
  intro v hv hy
  rw [mem_body] at hv
  rw [mem_leaves] at hy
  unfold Y P at hy
  unfold P sinkNode at hv
  omega

theorem sink_in_body (hk : 2 ≤ k) : sinks k ⊆ body k := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  rw [mem_range] at hi
  rw [mem_body]
  unfold sinkNode
  omega

theorem lower_leaf (hk : 2 ≤ k) (hi : i < 5*k-2) :
    ∃ a, rises (frame k) (depth k) a (Y k i) := by
  by_cases low : i < 4*k-2
  · obtain ⟨_,_,q,_,_⟩ := tip_from hk low
    exact ⟨_,q.2.2,by rw [depth_leaf,depth_port];omega⟩
  · let j := i-(4*k-2)
    have small : j<k := by unfold j;omega
    rw [show i=4*k-2+j by unfold j;omega]
    exact ⟨_,tip hk small,by rw [depth_sink small,depth_leaf];omega⟩

theorem lower_sink (hk : 2 ≤ k) (hj : j < k) :
    2 ≤ ((uphill (frame k) (depth k)).filter (fun e => e.2 = sinkNode j)).card := by
  have h := depth_sink hj
  by_cases low : j+1 < k
  · obtain ⟨l,_,r,_⟩ := row hk low
    exact two_parents ⟨l.2.1,by rw [h,depth_port];omega⟩
      ⟨r.2.1,by rw [h,depth_port];omega⟩ (by unfold P;omega)
  · have eq : j = k-1 := by omega
    subst j
    obtain ⟨l,r⟩ := last hk
    exact two_parents ⟨l.2.1,by rw [h,depth_port];omega⟩
      ⟨r.2.1,by rw [h,depth_port];omega⟩ (by unfold P;omega)

theorem incoming (hk : 2 ≤ k) (x : ℕ) (h : x ∈ body k ∪ leaves k) :
    entering (frame k) (sinks k) x ≤
      ((uphill (frame k) (depth k)).filter (fun e => e.2 = x)).card := by
  have low (v : ℕ) (out : v ∉ sinks k) (p : ∃ a, rises (frame k) (depth k) a v) :
      entering (frame k) (sinks k) v ≤
        ((uphill (frame k) (depth k)).filter (fun e => e.2 = v)).card := by
    obtain ⟨a,e⟩ := p
    apply le_trans _ (one_parent e)
    simp [entering,out]
    split <;> decide
  rcases mem_union.mp h with h|h
  · rcases body_cases hk h with rfl|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨i,hi,rfl⟩
    · exact Nat.zero_le _
    · exact low _ (by rw [mem_sinks];unfold leftNode;omega) (lower_l hk hj)
    · exact low _ (by rw [mem_sinks];unfold rightNode;omega) (lower_r hk hj)
    · apply le_trans _ (lower_sink hk hj)
      unfold entering; split_ifs <;> decide
    · obtain ⟨_,_,e,_,lt⟩ := tip_from hk hi
      exact low _ (outside_sinks _ _) ⟨_,e.1,lt⟩
  · have out : x ∉ sinks k := fun h' => disjoint_left.mp (apart k) (sink_in_body hk h') h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact low _ out (lower_leaf hk (mem_range.mp hi))

theorem outgoing (hk : 2 ≤ k) (x : ℕ) (h : x ∈ body k ∪ leaves k) :
    leaving (sinks k) (leaves k) x ≤ ((frame k).arcs.toFinset.filter (fun e => e.1 = x)).card := by
  have top (v : ℕ) : leaving (sinks k) (leaves k) v ≤ 2 := by
    unfold leaving; split_ifs <;> decide
  rcases mem_union.mp h with h|h
  · rcases body_cases hk h with rfl|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨i,hi,rfl⟩
    · obtain ⟨l,r⟩ := first hk
      exact (top _).trans (two_children l.1 r.1 (by unfold P;omega))
    · obtain ⟨l,r,_⟩ := row hk hj
      exact (top _).trans (two_children l.1 r.1 (by unfold P;omega))
    · obtain ⟨_,_,l,r⟩ := row hk hj
      exact (top _).trans (two_children l.1 r.1 (by unfold P;omega))
    · apply le_trans _ (one_child (tip hk hj))
      rw [leaving,ite_eq_left (sink_mem hj)]
      split <;> decide
    · obtain ⟨_,_,e,ne,_⟩ := tip_from hk hi
      exact (top _).trans (two_children e.2.1 e.2.2 (by unfold Y P;unfold P at ne;omega))
  · rw [leaving,ite_eq_left h];exact Nat.zero_le _

theorem table (hk : 2 ≤ k) :
    Table (frame k) (5*k-2) k (body k) (sinks k) (leaves k) (depth k) := by
  have root : (frame k).root = 0 := rfl
  refine ⟨block_body hk,?_,?_,sink_in_body hk,apart k,rfl,?_,?_,?_,?_,rfl,
    incoming hk,outgoing hk⟩
  · rw [root,mem_body];omega
  · rw [root,mem_sinks];omega
  · rw [leaves,card_image_of_injective _ (show Function.Injective (Y k) by
      intro a b;unfold Y P;omega),card_range]
  · rw [sinks,card_image_of_injective _ (show Function.Injective sinkNode by
      intro a b;unfold sinkNode;omega),card_range]
  · rw [body_size hk];omega
  · rw [body_size hk,arc_count hk];omega

theorem shape (hk : 2 ≤ k) : FrameShape k := by
  have t := table hk
  have valid := t.valid (by omega)
  have card := frame_marker_count k (by omega)
  rw [ite_eq_right (by omega : k ≠ 1)] at card
  obtain ⟨_,e,l⟩ := (last hk).1
  obtain ⟨S,sw,edge⟩ := switching_through t.dag e
  have hit := tip hk (show k-1<k by omega)
  rw [show 4*k-2+(k-1) = 5*k-3 by omega] at hit
  have tax : Y k (5*k-3) = (frame k).leaf (5*k-3) := rfl
  rw [tax] at hit
  have hv := (t.dag.2.2.2.1 _ e).1
  have rail : Rail (frame k) (sinkNode (k-1)) ((frame k).leaf (5*k-3)) := by
    have leaf : Y k (5*k-3) ∈ leaves k :=
      mem_image_of_mem _ (mem_range.mpr (by omega : 5*k-3 < 5*k-2))
    exact .single ⟨hit,t.single leaf⟩
  have z : slotZ k = 4*k-5 := by rw [slotZ_value (by omega),ite_eq_right (by omega : k≠1)]
  have x : slotX k = 5*k-3 := by rw [slotX,card];omega
  unfold FrameShape
  rw [card,z,x]
  refine ⟨valid,body k,t.core,_,t.from_core e,?_,l,S,sw,.head edge (rail.on_switch t.dag sw)⟩
  rw [← t.table_in.2.2.2 _ (t.covers ▸ hv),entering,ite_eq_right (outside_sinks _ _)]
  rw [ite_eq_right (by change P k (4*k-5) ≠ 0;unfold P;omega)]

end Ladder

end AllLevelsAPX
