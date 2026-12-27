module
public import OrderlySplits.Pivot
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

variable {a b c d : α}

def probe (A B C D : Finset α) :=
  cut (A ∪ B) + cut (A ∪ B) + cut (A ∪ B) + cut (A ∪ C) + cut (B ∪ C) + cut D

theorem probe_in (s : pairings F A B C) (t : hasSide F D) : inCone F (probe A B C D) :=
  ((((s.1.cone.add s.1.cone).add s.1.cone).add s.2.1.cone).add s.2.2.cone).add t.cone

theorem probe_table (p : partition4 A B C D) (i : a ∈ A) (j : b ∈ B)
    (k : c ∈ C) (l : d ∈ D) (u : α) :
    (u ∈ A → probe A B C D a u = 0 ∧ probe A B C D b u = 2 ∧
      probe A B C D c u = 4 ∧ probe A B C D d u = 5) ∧
    (u ∈ B → probe A B C D a u = 2 ∧ probe A B C D b u = 0 ∧
      probe A B C D c u = 4 ∧ probe A B C D d u = 5) ∧
    (u ∈ C → probe A B C D a u = 4 ∧ probe A B C D b u = 4 ∧
      probe A B C D c u = 0 ∧ probe A B C D d u = 3) ∧
    (u ∈ D → probe A B C D a u = 5 ∧ probe A B C D b u = 5 ∧
      probe A B C D c u = 3 ∧ probe A B C D d u = 0) := by
  have aa := part_unique p i
  have bb := part_unique (part_flip p) j
  have cc := part_unique (part_flip (part_swap p)) k
  have dd := part_unique (part_back p) l
  rcases parts p u with v|v|v|v <;>
    norm_num [probe,cut,i,j,k,l,aa.1,aa.2.1,aa.2.2,bb.1,bb.2.1,bb.2.2,cc.1,cc.2.1,
      cc.2.2,dd.1,dd.2.1,dd.2.2,v.1,v.2.1,v.2.2.1,v.2.2.2]

theorem probe_values (p : partition4 A B C D) (i : a ∈ A) (j : b ∈ B)
    (k : c ∈ C) (l : d ∈ D) (u : α) :
    let M := probe A B C D
    (M b u = 2 ∧ M c u = 4 ∧ M d u = 5) ∨
    (M b u = 0 ∧ M c u = 4 ∧ M d u = 5) ∨
    (M b u = 4 ∧ M c u = 0 ∧ M d u = 3) ∨
    (M b u = 5 ∧ M c u = 3 ∧ M d u = 0) := by
  obtain ⟨r,s,t,q⟩ := probe_table p i j k l u
  rcases parts p u with v|v|v|v
  · exact Or.inl (r v.1).2
  · exact Or.inr (Or.inl (s v.2.1).2)
  · exact Or.inr (Or.inr (Or.inl (t v.2.2.1).2))
  exact Or.inr (Or.inr (Or.inr (q v.2.2.2).2))

theorem probe_forks (p : partition4 A B C D) (i : a ∈ A) (j : b ∈ B)
    (k : c ∈ C) (l : d ∈ D) :
    fork (delta (probe A B C D)) c b d < fork (delta (probe A B C D)) a b d := by
  unfold fork
  simp only [delta_sum,← sum_add_distrib,← sum_sub_distrib]
  let M := probe A B C D
  have r (u v : α) : fork (cut (strictSide M u v)) c b d = 0 := by
    rw [fork_cut]
    simp only [strictSide,mem_filter,mem_univ,true_and,M]
    rcases probe_values p i j k l u with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩ <;>
      rcases probe_values p i j k l v with ⟨g,h,t⟩|⟨g,h,t⟩|⟨g,h,t⟩|⟨g,h,t⟩ <;>
      norm_num [x,y,z,g,h,t]
  have s (u v : α) : fork (cut (strictSide M u v)) c b d ≤
      fork (cut (strictSide M u v)) a b d := by
    rw [r,fork_cut];split <;> norm_num
  apply sum_lt_sum (fun u _ => sum_le_sum fun v _ => s u v)
  refine ⟨a,mem_univ _,sum_lt_sum (fun v _ => s a v) ⟨b,mem_univ _,?_⟩⟩
  change fork (cut (strictSide M a b)) c b d < fork (cut (strictSide M a b)) a b d
  rw [r,fork_cut]
  obtain ⟨x,y,_,z⟩ := (probe_table p i j k l a).1 i
  obtain ⟨g,h,_,t⟩ := (probe_table p i j k l b).2.1 j
  norm_num [strictSide,M,x,y,z,g,h,t]

end OrderlySplits
