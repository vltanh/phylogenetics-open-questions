module
public import CherryDeficit.Wires
@[expose] public noncomputable section
namespace CherryDeficit
open Finset

def width (X : Finset ℕ) (D : Diagram) := (X.sup fun u => (D.slots u).length) + 1
def altitude (X : Finset ℕ) (D : Diagram) (z : ℕ) :=
  if z < offset X then D.order.idxOf z * width X D + (D.slots z).length + 1
  else
    let p := Nat.unpair (z - offset X)
    D.order.idxOf p.1 * width X D + p.2

variable {X : Finset ℕ} {D : Diagram} {v u r : ℕ} {p : Edge} {S : Finset Edge}

theorem altitude_ret (X D u) : altitude X D (ret X u) = D.order.idxOf u * width X D := by
  simp [altitude,ret]

theorem altitude_branch (X D p) :
    altitude X D (branch X p) = D.order.idxOf p.1 * width X D + p.2 + 1 := by
  simp [altitude,branch,add_assoc]

theorem altitude_point (m : u ∈ X) {i} (b : i ≤ (D.slots u).length) :
    altitude X D (point X D u i) = D.order.idxOf u * width X D + i + 1 := by
  unfold point
  split
  · exact altitude_branch ..
  next e =>
    have eq := Nat.le_antisymm b (le_of_not_gt e)
    simp [altitude,below m,eq]

theorem expansion_rank (h : Valid X D) (r) (a) (e : a ∈ (expansion X D r).arcs) :
    altitude X D a.1 < altitude X D a.2 := by
  obtain ⟨u,v⟩ := a
  change altitude X D u < altitude X D v
  rcases wire_mem.mp e with ⟨x,m,rfl,rfl⟩|⟨p,m,rfl,rfl⟩|⟨p,m,rfl,rfl⟩
  · rw [altitude_ret,altitude_point (mem_erase.mp m).2 (Nat.zero_le _)]
    omega
  · obtain ⟨t,k⟩ := site_mem.mp m
    rw [altitude_branch,altitude_point t k]
    omega
  obtain ⟨t,k⟩ := site_mem.mp m
  have l := (target_mem h m).2
  have b : (D.slots p.1).length ≤ X.sup (fun u => (D.slots u).length) := le_sup (f:=fun u => (D.slots u).length) t
  have g := Nat.mul_le_mul_right (width X D) l
  rw [Nat.succ_mul] at g
  rw [altitude_branch,altitude_ret]
  unfold width at *
  omega

theorem expansion_ends (h : Valid X D) (hd : D.order.head? = some r) (a)
    (e : a ∈ (expansion X D r).arcs) : a.1 ∈ frame X D r ∧ a.2 ∈ frame X D r := by
  rcases a with ⟨u,v⟩
  rcases wire_mem.mp e with ⟨x,m,rfl,rfl⟩|⟨p,m,rfl,rfl⟩|⟨p,m,rfl,rfl⟩
  · exact ⟨vertex_mem.mpr (.inr (.inl ⟨_,m,rfl⟩)),point_mem (mem_erase.mp m).2 ..⟩
  · exact ⟨vertex_mem.mpr (.inr (.inr ⟨_,m,rfl⟩)),point_mem (site_mem.mp m).1 ..⟩
  have g := mem_erase.mpr ⟨target_other h hd m,(target_mem h m).1⟩
  exact ⟨vertex_mem.mpr (.inr (.inr ⟨_,m,rfl⟩)),vertex_mem.mpr (.inr (.inl ⟨_,g,rfl⟩))⟩

theorem point_indeg (m : u ∈ X) {i} (b : i ≤ (D.slots u).length)
    (other : i ≠ 0 ∨ u ≠ r) :
    (before (wires X D r S) (point X D u i)).card = 1 := by
  rw [before_point m b];split_ifs <;> first | exact card_singleton _ | tauto

theorem full_tree (hn : 2 ≤ X.card) (h : Valid X D) (hd : D.order.head? = some r) :
    TreeChild X (expansion X D r) := by
  have m : r ∈ X := (valid_mem h).mp (List.mem_of_mem_head? hd)
  have hr := root_has hn h hd
  have eq : point X D r 0 = branch X (r,0) := ite_eq_left hr
  let A := wires X D r (sites X D)
  have both (p) (k : p ∈ sites X D) : (after A (branch X p)).card = 2 := by
    unfold A
    rw [after_branch k,ite_eq_left k,card_pair (point_ret (D:=D) (site_mem.mp k).1 (p.2+1) (child D p))]
  refine ⟨fun _ a => vertex_mem.mpr (.inl a),point_mem m r 0,?_,expansion_ends h hd,
    ⟨_,expansion_rank h r⟩,?_,?_⟩
  · change point X D r 0 ∉ X
    rw [eq]; exact fun x => branch_ne x _ rfl
  · intro v k
    change (if v = point X D r 0 then ((before A v).card,(after A v).card) = (0,2)
      else if v ∈ X then ((before A v).card,(after A v).card) = (1,0)
      else ((before A v).card,(after A v).card) = (1,2) ∨
        ((before A v).card,(after A v).card) = (2,1))
    split
    next e =>
      subst v
      have a : before A (point X D r 0) = ∅ := by simp [A,before_point m (Nat.zero_le _)]
      rw [a,eq,both _ (site_mem.mpr ⟨m,hr⟩)];rfl
    next ne =>
      split
      next tax =>
        have q : point X D v (D.slots v).length = v := by simp [point]
        have e : (D.slots v).length ≠ 0 ∨ v ≠ r := by
          by_cases p : v = r
          · subst v;exact .inl hr.ne'
          exact .inr p
        have a := point_indeg (S:=sites X D) tax (le_refl (D.slots v).length) e
        rw [q] at a
        simp [A,a,after_tax tax]
      next notTax =>
        rcases vertex_mem.mp k with t|⟨u,s,rfl⟩|⟨⟨u,i⟩,s,rfl⟩
        · contradiction
        · right
          obtain ⟨z,g⟩ := mem_erase.mp s
          unfold A
          rw [before_ret,card_image_of_injective _ (fun _ _ => br_eq.mp),
            site_count,load,h.2.2.2 _ g,hd,after_ret s]
          simp [Ne.symm z]
        left
        have a := site_mem.mp s
        have q : point X D u i = branch X (u,i) := ite_eq_left a.2
        have p : i ≠ 0 ∨ u ≠ r := by
          by_contra! w
          exact ne (by rw [←q,w.1,w.2])
        have z := point_indeg (S:=sites X D) a.1 a.2.le p
        rw [q] at z
        rw [both _ s]; exact Prod.ext z rfl
  intro v k nt
  rcases vertex_mem.mp k with t|⟨u,s,rfl⟩|⟨p,s,rfl⟩
  · contradiction
  · obtain ⟨z,g⟩ := mem_erase.mp s
    exact ⟨point X D u 0,by rw [show (expansion X D r).arcs = A from rfl,after_ret s];simp,
      point_indeg g (Nat.zero_le _) (.inr z)⟩
  have a := site_mem.mp s
  exact ⟨point X D p.1 (p.2+1),by rw [show (expansion X D r).arcs = A from rfl,after_branch s];simp [s],
    point_indeg a.1 a.2 (.inl (Nat.succ_ne_zero _))⟩

end CherryDeficit
