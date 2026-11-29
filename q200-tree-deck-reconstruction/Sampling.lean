module
public import Reconstruction
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight

theorem self_emb (t:Tree) : Emb t t := by induction t with
  | leaf=>exact .leaf _
  | node a b ia ib=>exact .branch ia ib

theorem emb_trans {S R H:Tree} (x:Emb S R) (y:Emb R H) : Emb S H := by
  induction y generalizing S with
  | leaf=>cases x;exact .leaf _
  | left _ ih=>exact .left (ih x)
  | right _ ih=>exact .right (ih x)
  | branch _ _ il ir=>cases x with
    | leaf=>exact .leaf _
    | left e=>exact .left (il e)
    | right e=>exact .right (ir e)
    | branch a b=>exact .branch (il a) (ir b)
    | flip b a=>exact .flip (il b) (ir a)
  | flip _ _ il ir=>cases x with
    | leaf=>exact .leaf _
    | left e=>exact .right (ir e)
    | right e=>exact .left (il e)
    | branch a b=>exact .flip (il b) (ir a)
    | flip b a=>exact .branch (il a) (ir b)

theorem select_order (H:Tree) {k:ℕ} (positive:0<k) (bound:k≤leaves H) :
    ∃t,leaves t=k ∧ Emb t H := by
  induction H generalizing k with
  | leaf=>exact ⟨.leaf,by change _≤1 at bound;change 1=k;omega,.leaf _⟩
  | node A B ia ib=>
    by_cases small:k≤leaves A
    · obtain ⟨t,sz,e⟩:=ia positive small;exact ⟨t,sz,.left e⟩
    · simp only [leaves] at bound
      obtain ⟨t,sz,e⟩:=ib (show 0<k-leaves A by omega) (by omega)
      exact ⟨.node A t,by simp only [leaves,sz];omega,.branch (self_emb A) e⟩

/-- Any selected set of s leaves can be extended to k sampled leaves
without losing the restricted shape. -/
theorem intermediate {t H:Tree} (e:Emb t H) (k:ℕ) (low:leaves t≤k) (high:k≤leaves H) :
    ∃u,leaves u=k ∧ Emb t u ∧ Emb u H := by
  induction e generalizing k with
  | leaf H=>obtain ⟨u,sz,h⟩:=select_order H (by have:=leaves_pos .leaf;omega) high;exact ⟨u,sz,.leaf _,h⟩
  | @left t A B a ia=>
    by_cases small:k≤leaves A
    · obtain ⟨u,sz,h,z⟩:=ia k low small;exact ⟨u,sz,h,.left z⟩
    · simp only [leaves] at high
      obtain ⟨b,sz,h⟩:=select_order B (show 0<k-leaves A by omega) (by omega)
      exact ⟨.node A b,by simp only [leaves,sz];omega,.left a,.branch (self_emb _) h⟩
  | @right t A B b ib=>
    by_cases small:k≤leaves B
    · obtain ⟨u,sz,h,z⟩:=ib k low small;exact ⟨u,sz,h,.right z⟩
    · simp only [leaves] at high
      obtain ⟨a,sz,h⟩:=select_order A (show 0<k-leaves B by omega) (by omega)
      exact ⟨.node a B,by simp only [leaves,sz];omega,.right b,.branch h (self_emb _)⟩
  | @branch s t A B ea eb ia ib=>
    simp only [leaves] at low high
    let i:=min (leaves A) (k-leaves t)
    have sa:=ea.leaves_le;have tb:=eb.leaves_le
    obtain ⟨u,su,us,ua⟩:=ia i (by dsimp [i];omega) (by dsimp [i];omega)
    obtain ⟨v,sv,vt,vb⟩:=ib (k-i) (by dsimp [i];omega) (by dsimp [i];omega)
    exact ⟨.node u v,by simp only [leaves,su,sv];dsimp[i];omega,.branch us vt,.branch ua vb⟩
  | @flip s t A B et es it is'=>
    simp only [leaves] at low high
    let i:=min (leaves A) (k-leaves s)
    have ta:=et.leaves_le;have sb:=es.leaves_le
    obtain ⟨u,su,ut,ua⟩:=it i (by dsimp [i];omega) (by dsimp [i];omega)
    obtain ⟨v,sv,vs,vb⟩:=is' (k-i) (by dsimp [i];omega) (by dsimp [i];omega)
    exact ⟨.node u v,by simp only [leaves,su,sv];dsimp[i];omega,.flip ut vs,.branch ua vb⟩

theorem set_down {i k:ℕ} {A B:Tree} (le:i≤k) (a:k≤leaves A) (b:k≤leaves B)
    (h:SameSet k A B) : SameSet i A B := by
  intro t size
  constructor
  · intro e;obtain ⟨u,sz,tu,ua⟩:=intermediate e k (by omega) a
    exact emb_trans tu ((h u sz).mp ua)
  · intro e;obtain ⟨u,sz,tu,ub⟩:=intermediate e k (by omega) b
    exact emb_trans tu ((h u sz).mpr ub)
end TreeReconstruction
