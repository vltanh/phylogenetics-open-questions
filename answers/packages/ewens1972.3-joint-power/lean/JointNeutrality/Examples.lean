module
public import JointNeutrality.Models
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

theorem spatial_law (t : ℚ) (h : t = 1 ∨ t = 4) :
    cells spatial t = if t = 1 then ⟨1240/4091,924/4091,924/4091,531/4091,472/4091⟩
    else ⟨943040405155528193/1781750589089300371,297985756126824723/1781750589089300371,
         297985756126824723/1781750589089300371,128508708536535564/1781750589089300371,
         114229963143587168/1781750589089300371⟩ := by
  rcases h with rfl | rfl <;>
    norm_num [cells,spatial,parent,child, Nat.choose, Mass.mk.injEq]

theorem spatial_power :
    let p := cells spatial 1
    let q := cells spatial 4
    p.total = 1 ∧ q.total = 1 ∧ wins p q ∧ savings p q ∧
      p.same / both p = 155/214 ∧ 41/50 < q.same / both q := by
  rw [spatial_law 1 (.inl rfl), spatial_law 4 (.inr rfl)]
  norm_num [Mass.total, wins, savings, first, second, both]

theorem serial_law (t : ℚ) (h : t = 1 ∨ t = 4) :
    cells serial t = if t = 1 then ⟨18/43,9/43,8/43,6/43,2/43⟩
    else ⟨3618095625/6258430978,376745625/3129215489,1165774337/6258430978,
         205724883/3129215489,154810000/3129215489⟩ := by
  rcases h with rfl | rfl <;>
    norm_num [cells,serial,parent,child, Nat.choose, Mass.mk.injEq]

theorem serial_power :
    let p := cells serial 1
    let q := cells serial 4
    p.total = 1 ∧ q.total = 1 ∧ wins p q ∧ savings p q ∧
      p.same / both p = 9/10 ∧ 9/10 < q.same / both q := by
  rw [serial_law 1 (.inl rfl), serial_law 4 (.inr rfl)]
  norm_num [Mass.total, wins, savings, first, second, both]

theorem loci_law (t : ℚ) (h : t = 1 ∨ t = 4) :
    cells loci t = if t = 1 then ⟨32/121,24/121,24/121,9/121,32/121⟩
    else ⟨289/800,51/400,51/400,9/400,289/800⟩ := by
  rcases h with rfl | rfl <;>
    norm_num [cells,loci,parent, Mass.mk.injEq]

theorem loci_power :
    let p := cells loci 1
    let q := cells loci 4
    p.total = 1 ∧ q.total = 1 ∧ p.same = p.diff ∧ q.same = q.diff ∧ savings p q := by
  rw [loci_law 1 (.inl rfl), loci_law 4 (.inr rfl)]
  norm_num [Mass.total, savings, first, second, both]

end JointNeutrality
