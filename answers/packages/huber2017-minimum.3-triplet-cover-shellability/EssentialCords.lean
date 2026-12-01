module
public import CaterpillarMedians

@[expose] public section
namespace TripletShelling

def Used (E : ℕ→ℕ→Prop) := ∀ x y, E x y → ∃ z, Triangle E x y z

theorem seed_used : Used seed.E := by
  have tab : ∀ x y : Fin 14, seedEdge x y → ∃ z : Fin 14, Triangle seedEdge x y z := by decide +kernel
  intro x y edge
  change seedEdge x y at edge
  obtain ⟨z,hz⟩ := tab ⟨x,edge.1⟩ ⟨y,edge.2.1⟩ edge
  exact ⟨z,hz⟩

theorem extend_used {m : ℕ} (S : Stage m) (used : Used S.E) : Used S.extend.E := by
  intro x y edge
  change adjoin S.E (stay m S.a) x y at edge
  change ∃ z, Triangle (adjoin S.E (stay m S.a)) x y z
  rcases edge with old | ⟨ne,kx,ky⟩
  · obtain ⟨z,ab,ac,bc⟩ := used x y old
    exact ⟨z,Or.inl ab,Or.inl ac,Or.inl bc⟩
  · have small := S.small.1
    have next : ∃ z, stay m S.a z ∧ x≠z ∧ y≠z := by
      unfold stay at *
      by_cases ex : x=m <;> by_cases ey : y=m <;> by_cases ax : x=S.a <;> by_cases ay : y=S.a <;>
        first | (use m; omega) | (use S.a; omega) | (use m+1; omega)
    obtain ⟨z,kz,xz,yz⟩ := next
    exact ⟨z,Or.inr ⟨ne,kx,ky⟩,Or.inr ⟨xz,kx,kz⟩,Or.inr ⟨yz,ky,kz⟩⟩

theorem stages_used (k : ℕ) : Used (allStages k).E := by
  induction k with
  | zero => exact seed_used
  | succ k ih => exact extend_used _ ih

def removeCord (E : ℕ→ℕ→Prop) (x y u v : ℕ) := E u v ∧ ¬((u=x ∧ v=y) ∨ (u=y ∧ v=x))

theorem loses_center {m : ℕ} (S : Stage m) (used : Used S.E) (x y : ℕ) (edge : S.E x y) :
    ∃ v, 0<v ∧ v<m ∧ ¬ ∃ p, Centered (removeCord S.E x y) v p := by
  obtain ⟨z,t⟩ := used x y edge
  obtain ⟨exy,exz,eyz⟩ := t
  have seq : x≠y ∧ x≠z ∧ y≠z := by have ir := S.irr; grind
  have sym := S.sym
  have sorted : ∃ a v b, Centered S.E v (a,b) ∧
      ((a=x ∧ v=y) ∨ (a=y ∧ v=x) ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x) ∨ (v=x ∧ b=y) ∨ (v=y ∧ b=x)) := by
    unfold Centered Triangle
    rcases lt_or_gt_of_ne seq.1 with h|h <;> rcases lt_or_gt_of_ne seq.2.1 with j|j <;>
      rcases lt_or_gt_of_ne seq.2.2 with f|f <;>
      first | omega | (exact ⟨x,y,z,by grind⟩) | (exact ⟨x,z,y,by grind⟩) |
        (exact ⟨y,x,z,by grind⟩) | (exact ⟨y,z,x,by grind⟩) |
        (exact ⟨z,x,y,by grind⟩) | (exact ⟨z,y,x,by grind⟩)
  obtain ⟨a,v,b,h,hit⟩ := sorted
  have vb := h.2.1
  have av := h.1
  have bound := (S.bound _ _ h.2.2.2.2).2
  have hv : 0<v := by omega
  have hm : v<m := by omega
  refine ⟨v,hv,hm,?_⟩
  rintro ⟨p,ap,pb,ep,eb,eq⟩
  have hp : Centered S.E v p := ⟨ap,pb,ep.1,eb.1,eq.1⟩
  have pp := (S.rows v hv hm).unique hp h
  subst p
  unfold removeCord at ep eb eq
  grind

theorem every_cord_essential (k x y : ℕ) (edge : (allStages k).E x y) :
    ∃ v, 0<v ∧ v<13+k ∧ ¬ ∃ p, Centered (removeCord (allStages k).E x y) v p :=
  loses_center _ (stages_used k) x y edge

end TripletShelling
