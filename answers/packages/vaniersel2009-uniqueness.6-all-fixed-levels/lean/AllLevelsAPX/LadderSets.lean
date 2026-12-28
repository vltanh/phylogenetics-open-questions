module

public import AllLevelsAPX.LadderBlob

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

namespace Ladder
variable {k i j a b x : ℕ}

def sinks (k : ℕ) := (range k).image sinkNode
def leaves (k : ℕ) := (range (5*k-2)).image (Y k)

def depth (k x : ℕ) :=
  if x = 0 then 0 else
    if x < P k 0 then
      if x%3 = 0 then 2*k+2 else 2*(x/3)+2
    else if x%2 = 0 then 2*(((x-P k 0)/2+2)/4)+1 else 2*k+3

theorem depth_port (k i : ℕ) : depth k (P k i) = 2*((i+2)/4)+1 := by
  unfold depth P
  split_ifs <;> omega

theorem depth_leaf (k i : ℕ) : depth k (Y k i) = 2*k+3 := by
  unfold depth Y P
  split_ifs <;> omega

theorem depth_sink (hj : j < k) : depth k (sinkNode j) = 2*k+2 := by
  unfold depth P sinkNode
  split_ifs <;> omega

theorem depth_l (hj : j < k) : depth k (leftNode j) = 2*j+2 := by
  unfold depth P leftNode
  split_ifs <;> omega

theorem depth_r (hj : j < k) : depth k (rightNode j) = 2*j+2 := by
  unfold depth P rightNode
  split_ifs <;> omega

theorem mem_sinks : x ∈ sinks k ↔ 0 < x ∧ x ≤ 3*k ∧ x%3 = 0 := by
  simp only [sinks,mem_image,mem_range,sinkNode]
  exact ⟨fun ⟨i,h,e⟩ => by omega,fun h => ⟨x/3-1,by omega⟩⟩

theorem mem_leaves : x ∈ leaves k ↔ Y k 0 ≤ x ∧ x < Y k (5*k-2) ∧ x%2 = 1 := by
  simp only [leaves,mem_image,mem_range,Y,P]
  exact ⟨fun ⟨i,h,e⟩ => by omega,fun h => ⟨(x-(6*k+11))/2,by omega⟩⟩

theorem body_size (hk : 2 ≤ k) : (body k).card = 7*k-3 := by
  have dis : Disjoint (range (3*k-2)) ((range (4*k-2)).image (P k)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    rw [mem_range] at hx
    unfold P at hx; omega
  have ne : sinkNode (k-1) ∉ range (3*k-2) ∪ (range (4*k-2)).image (P k) := by
    simp only [mem_union,mem_range,mem_image,sinkNode,P]
    rintro (h|⟨i,m,e⟩) <;> omega
  have inj : Function.Injective (P k) := by intro a b; unfold P;omega
  rw [body,card_insert_of_notMem ne,card_union_of_disjoint dis,card_image_of_injective _ inj,
    card_range,card_range]
  omega

theorem body_cases (hk : 2 ≤ k) (h : x ∈ body k) :
    x = 0 ∨ (∃ j, j+1 < k ∧ x = leftNode j) ∨ (∃ j, j+1 < k ∧ x = rightNode j) ∨
    (∃ j < k, x = sinkNode j) ∨ (∃ i < 4*k-2, x = P k i) := by
  simp only [body,mem_insert,mem_union,mem_image,mem_range] at h
  rcases h with e|lt|⟨i,hi,eq⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k-1,by omega,e⟩)))
  · by_cases eq : x=0
    · exact Or.inl eq
    right
    by_cases a : x%3 = 1
    · exact Or.inl ⟨x/3,by omega,by unfold leftNode;omega⟩
    right
    by_cases b : x%3 = 2
    · exact Or.inl ⟨x/3,by omega,by unfold rightNode;omega⟩
    · exact Or.inr (Or.inl ⟨x/3-1,by omega,by unfold sinkNode;omega⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,eq.symm⟩)))

theorem sink_mem (hj : j < k) : sinkNode j ∈ sinks k :=
  mem_image_of_mem _ (mem_range.mpr hj)

theorem outside_sinks (k i : ℕ) : P k i ∉ sinks k := by
  rw [mem_sinks]; unfold P;omega

theorem tip_from (hk : 2 ≤ k) (hi : i < 4*k-2) :
    ∃ a b, segment k i a b ∧ b < P k 0 ∧ depth k a < depth k (P k i) := by
  have zero : depth k 0 = 0 := by simp [depth]
  obtain ⟨l,r⟩ := first hk
  by_cases a : i = 0
  · subst i
    exact ⟨_,_,l,by unfold leftNode P;omega,by rw [zero,depth_port];omega⟩
  by_cases b : i = 1
  · subst i
    exact ⟨_,_,r,by unfold rightNode P;omega,by rw [zero,depth_port];omega⟩
  let j := (i-2)/4
  have hj : j+1 < k := by dsimp [j];omega
  have h : i = 4*j+2 ∨ i = 4*j+3 ∨ i = 4*j+4 ∨ i = 4*j+5 := by dsimp [j];omega
  obtain ⟨e,f,g,q⟩ := row hk hj
  have dl := depth_l (show j<k by omega)
  have dr := depth_r (show j<k by omega)
  rcases h with eq|eq|eq|eq <;> rw [eq]
  · exact ⟨_,_,e,by unfold sinkNode P;omega,by rw [dl,depth_port];omega⟩
  · exact ⟨_,_,f,by unfold leftNode sinkNode P;split <;> omega,by rw [dl,depth_port];omega⟩
  · exact ⟨_,_,g,by unfold sinkNode P;omega,by rw [dr,depth_port];omega⟩
  · exact ⟨_,_,q,by unfold rightNode sinkNode P;split <;> omega,by rw [dr,depth_port];omega⟩

theorem lower_l (hk : 2 ≤ k) (hj : j+1 < k) :
    ∃ a, rises (frame k) (depth k) a (leftNode j) := by
  by_cases eq : j = 0
  · subst j
    exact ⟨_,(first hk).1.2.1,by rw [depth_port,depth_l (by omega)];omega⟩
  have low := (row hk (show j-1+1 < k by omega)).2.1.2.1
  rw [ite_eq_left (by omega : j-1+2<k),show j-1+1=j by omega] at low
  exact ⟨_,low,by rw [depth_port,depth_l (by omega)];omega⟩

theorem lower_r (hk : 2 ≤ k) (hj : j+1 < k) :
    ∃ a, rises (frame k) (depth k) a (rightNode j) := by
  by_cases eq : j = 0
  · subst j
    exact ⟨_,(first hk).2.2.1,by rw [depth_port,depth_r (by omega)];omega⟩
  have low := (row hk (show j-1+1 < k by omega)).2.2.2.2.1
  rw [ite_eq_left (by omega : j-1+2<k),show j-1+1=j by omega] at low
  exact ⟨_,low,by rw [depth_port,depth_r (by omega)];omega⟩

end Ladder

end AllLevelsAPX
