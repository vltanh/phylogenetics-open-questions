module

public import BlockCover.Together

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network

namespace Shape
open Layers

lemma nested_packed {X : Shape} (p : X.Packed) (k : Bool) : X.Nested k := by
  induction X generalizing k with
  | tip => trivial
  | fork r X Y ix iy | triangle r s v X Y ix iy =>
    exact ⟨ix p.1 _,iy p.2 _,Or.inl p.1⟩
  | shortcut r s t v X Y Z ix iy iz =>
    exact ⟨ix p.1 _,iy p.2.1 _,iz p.2.2 _,Or.inl p.1,Or.inr p.2.2⟩
  | diamond r s t v X Y Z ix iy iz =>
    exact ⟨ix p.1 _,iy p.2.1 _,iz p.2.2.1 _,Or.inl p.1,Or.inr p.2.2.1,
      Or.inr (Or.inl p.2.2.2)⟩

lemma thick_fits {X : Shape} {q l : ℕ} (e : X.Thick q l) :
    X.Nested false ∧ X.weight = (q+1)*l ∧ 1 < l := by
  obtain ⟨r,s,t,v,A,B,C,rfl,ha,hb,hc,u,w,y,rfl,rfl⟩ := e
  have h : A.weight + B.weight ≤ A.weight * B.weight * C.weight := by
    have h : A.weight + B.weight ≤ A.weight * B.weight := by nlinarith
    exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨⟨nested_packed ha _,nested_packed hb _,nested_packed hc _,
    Or.inl ha,Or.inr hc,Or.inr (Or.inr hc)⟩,?_,y⟩
  rw [weight,max_eq_left h]
  ring

lemma thick_exact {X : Shape} {q l : ℕ} (d : X.vertices.Nodup) (e : X.Thick q l) :
    Exact X.graph ((q+1)*l) X.Packed := by
  obtain ⟨z,h,_⟩ := thick_fits e
  rw [← h]
  exact (X.values d (nested_root z)).2 z

lemma layers {X : Shape} {q l : ℕ} (d : X.vertices.Nodup) (e : X.Thick q l) :
    Primal (tasks X.graph true) q l ∧ Dual (tasks X.graph true) q l ∧
      Grid (tasks X.graph true) q l := by
  obtain ⟨r,s,t,v,A,B,C,rfl,ha,hb,hc,u,w,y,rfl,rfl⟩ := e
  rw [vertices] at d
  have k := List.nodup_append.mp d
  have j := List.nodup_append.mp k.1
  have a := (values A (List.nodup_append.mp j.1).2.1 (nested_packed ha _)).2 (nested_packed ha _)
  have b := (values B j.2.1 (nested_packed hb _)).2 (nested_packed hb _)
  have c := (values C k.2.1 (nested_packed hc _)).2 (nested_packed hc _)
  obtain ⟨σ,f,g,x,q⟩ := diamond_ren
    (show [r,s,t,v,A.root,B.root,C.root].Nodup from header3 d)
  have p : Table (Network.diamond r s t v A.root B.root C.root) A.root B.root C.root false := by
    simpa only [f,g,x,q] using D_table.rename σ
  have h : Faces (Network.diamond r s t v A.root B.root C.root) A.root B.root C.root := by
    simpa only [f,g,x,q] using D_faces.rename D_binary σ
  have use : Uses (Network.diamond r s t v A.root B.root C.root)
      ([r,s,t,v] ++ [A.root,B.root,C.root]) := by simp [Uses,diamond_nodes]
  have dr := to_triple d a.binary b.binary c.binary use p
  rw [diamond_shape]
  obtain ⟨pr,gr⟩ := regular dr p h a.toSupply b.toSupply c.toSupply u w y
  exact ⟨pr,classify dr h a b c ha hb hc,gr⟩

lemma thick_packing {X : Shape} {q l : ℕ} (d : X.vertices.Nodup) (e : X.Thick q l) :
    (∃ F, IncompatibleFamily X.graph F ∧ F.card = q*l) ∧
      (∀ F, IncompatibleFamily X.graph F → F.card ≤ q*l) := by
  obtain ⟨_,u,g⟩ := layers d e
  exact ⟨realize (thick_exact d e).toSupply u.separate,fun _ => g.pack (binary d)⟩

lemma fork_paired {X Y : Shape} {a m b n r : ℕ}
    (d : (fork r X Y).vertices.Nodup) (p : X.Thick a m) (q : Y.Thick b n) :
    Optimal (fork r X Y).graph false false ((a*b+a+b)*m*n) ∧
      Optimal (fork r X Y).graph true false ((a*b+a+b)*m*n) := by
  rw [vertices] at d
  have h := List.nodup_append.mp d
  have u := (List.nodup_append.mp h.1).2.1
  have v := h.2.1
  obtain ⟨a₁,a₂,a₃⟩ := layers u p
  obtain ⟨b₁,b₂,b₃⟩ := layers v q
  have t₀ := couple_fork d
  have use : Uses (Network.fork r X.root Y.root)
      ([r] ++ [X.root,Y.root]) := by simp [Uses,fork_nodes]
  have z := to_double d (binary u) (binary v) use t₀
  rw [fork_shape]
  exact ⟨paired z t₀ a₁ b₁ a₂ b₂,fork_joint z t₀ a₁ b₁ a₂ b₂ a₃.2.1 b₃.2.1⟩

lemma triangle_paired {X Y : Shape} {a m b n r s t : ℕ}
    (d : (triangle r s t X Y).vertices.Nodup) (p : X.Thick a m) (q : Y.Thick b n) :
    Optimal (triangle r s t X Y).graph false false ((a*b+a+b)*m*n) ∧
      Optimal (triangle r s t X Y).graph true false ((a*b+a+b)*m*n+(b+1)*n) := by
  rw [vertices] at d
  have h := List.nodup_append.mp d
  have u := (List.nodup_append.mp h.1).2.1
  have v := h.2.1
  obtain ⟨a₁,a₂,a₃⟩ := layers u p
  obtain ⟨b₁,b₂,b₃⟩ := layers v q
  have t₀ := couple_triangle d
  have use : Uses (Network.triangle r s t X.root Y.root)
      ([r,s,t] ++ [X.root,Y.root]) := by simp [Uses,triangle_nodes]
  have z := to_double d (binary u) (binary v) use t₀
  rw [triangle_shape]
  exact ⟨paired z t₀ a₁ b₁ a₂ b₂,
    triangle_joint z t₀ a₁ b₁ a₂ b₂ a₃.2.1 b₃.2.1 (thick_exact v q)⟩

end Shape
end
end BlockCover
