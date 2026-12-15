module
public import CoverTransfer.Schedule
public import CoverTransfer.Linear
@[expose] public noncomputable section
namespace CoverTransfer
open Finset
open scoped Classical

theorem validOrder {V E : Type} (H : E → Finset V) (occ : V → List (E × Bool))
    (f : V → E → Bool → Bool) (g : E → Bool → V) (r : E → Bool → List Bool)
    (listed : ∀ e i v, v ∈ H e → (e,i) ∈ occ v)
    (member : ∀ e i, g e i ∈ H e) :
    legal H (orderedTrace occ f g r) := by
  intro e i
  exact ⟨member e i,List.mem_map.mpr ⟨(e,i),listed e i _ (member e i),rfl⟩⟩

theorem optimizeRoute {V E : Type} (H : E → Finset V) (f : V → E → Bool → Bool)
    (e : E) (i : Bool) (nonempty : (H e).Nonempty) :
    (∃ v ∈ H e, path (f v e i) [] i = missCost H f e i) ∧
      ∀ v ∈ H e, ∀ r, missCost H f e i ≤ path (f v e i) r i := by
  unfold missCost
  split
  · rename_i h
    obtain ⟨v,m,a⟩ := h
    exact ⟨⟨v,m,by simp [a,path,flips,move]⟩,fun _ _ _ => Nat.zero_le _⟩
  rename_i h
  push Not at h
  obtain ⟨v,hv⟩ := nonempty
  exact ⟨⟨v,hv,by simp [path,flips,move,h v hv]⟩,fun w hw r => paid _ _ _ (h w hw)⟩

theorem exactEnergy {V E : Type} [Fintype V] [Fintype E]
    (H : E → Finset V) (occ : V → List (E × Bool)) (f : V → E → Bool → Bool)
    (nonempty : ∀ e, (H e).Nonempty) :
    IsLeast {s | ∃ g r, (∀ e i, g e i ∈ H e) ∧ layer (orderedTrace occ f g r) = s}
      (energy H occ f) := by
  constructor
  · choose g m eq using fun e i => (optimizeRoute H f e i (nonempty e)).1
    refine ⟨g,fun _ _ => [],m,?_⟩
    simp only [energy,layer,charge,orderedTrace,id_eq,eq]
  rintro _ ⟨g,r,m,rfl⟩
  apply Nat.add_le_add_left
  exact sum_le_sum fun e _ => Nat.add_le_add
    ((optimizeRoute H f e false (nonempty e)).2 _ (m e false) (r e false))
    ((optimizeRoute H f e true (nonempty e)).2 _ (m e true) (r e true))

theorem energyZero {V E : Type} [Fintype V] [Fintype E]
    (H : E → Finset V) (occ : V → List (E × Bool))
    (listed : ∀ e i v, v ∈ H e → (e,i) ∈ occ v)
    (nonempty : ∀ e, (H e).Nonempty) :
    (∃ f, energy H occ f = 0) ↔ ∃ g, proper H g := by
  constructor
  · rintro ⟨f,z⟩
    obtain ⟨g,r,m,q⟩ := (exactEnergy H occ f nonempty).1
    exact ⟨_,extract H _ (validOrder H occ f g r listed m) (q.trans z)⟩
  rintro ⟨g,h⟩
  refine ⟨fun v _ _ => g v,?_⟩
  have t (x : Bool) (l : List (E × Bool)) :
      flips x (l.map fun _ => x) = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,flips,ih]; simp [move]
  have u (v : V) : flips (firstState ((occ v).map fun _ => g v))
      ((occ v).map fun _ => g v) = 0 := by
    cases occ v with
    | nil => rfl
    | cons a l => simpa [firstState] using (t (g v) (a :: l))
  simp only [energy,u,missCost,ite_eq_left (h _ _),sum_const_zero,add_zero]

end CoverTransfer
