module

public import TripletPareto.HierarchyData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {X : Type} {H K : Family X}

theorem side_mem {xs : List X} {C : Cluster X} {x : X} :
    x ∈ side xs C ↔ x ∈ xs ∧ C x := by simp [side]

theorem bounded_argmax {A : Type} {P : A → Prop} (f : A → Nat) (m : Nat)
    (bound : ∀ a, f a ≤ m) (existsP : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f b ≤ f a := by
  suffices ∀ k : Nat, (∀ a, P a → f a ≤ k) → ∃ a, P a ∧ ∀ b, P b → f b ≤ f a by
    exact this m (fun a _ => bound a)
  intro k
  induction k with
  | zero =>
    intro h
    obtain ⟨a,p⟩ := existsP
    exact ⟨a,p,fun b q => Nat.le_trans (h b q) (Nat.zero_le _)⟩
  | succ k ih =>
    intro h
    by_cases e : ∃ a, P a ∧ f a = k+1
    · obtain ⟨a,p,r⟩ := e
      exact ⟨a,p,fun b q => r ▸ h b q⟩
    apply ih
    intro b q
    have w := h b q
    have z : f b ≠ k + 1 := fun v => e ⟨b,q,v⟩
    omega

theorem side_sub {xs : List X} {C D : Cluster X} (h : Inside C D) :
    (side xs C).Sublist (side xs D) := by
  have e : side (side xs D) C = side xs C := by
    unfold side
    rw [List.filter_filter]
    apply congrArg (fun p => xs.filter p)
    funext x
    by_cases h' : C x
    · simp [h',h x h']
    simp [h']
  rw [← e]
  exact List.filter_sublist

theorem side_reverse {xs : List X} {C D : Cluster X} (h : Inside C D)
    (len : SideSize xs D ≤ SideSize xs C) {x} (atX : x ∈ xs) (d : D x) : C x := by
  have e := (side_sub (xs:=xs) h).eq_of_length_le len
  exact (side_mem.mp (e.symm ▸ (side_mem.mpr ⟨atX,d⟩ : x ∈ side xs D))).2

theorem flip_show {x y z : X} (h : Shows H x y z) : Shows H y x z := by
  obtain ⟨C,h,x,y,z⟩ := h
  exact ⟨C,h,y,x,z⟩

theorem combine_show (l : Laminar H) {x y z t : X}
    (a : Shows H x y t) (b : Shows H y z t) : Shows H x z t := by
  obtain ⟨A,u,x₁,y₁,t₁⟩ := a
  obtain ⟨B,v,y₂,z₂,t₂⟩ := b
  rcases l u v y y₁ y₂ with h|h
  · exact ⟨B,v,h x x₁,z₂,t₂⟩
  exact ⟨A,u,x₁,h z z₂,t₁⟩

theorem incompatible (l : Laminar H) {x y z : X} (a : Shows H x y z) :
    ¬ Shows H x z y := by
  obtain ⟨A,u,x₁,y₁,z₁⟩ := a
  rintro ⟨B,v,x₂,z₂,y₂⟩
  rcases l u v x x₁ x₂ with h|h
  · exact y₂ (h y y₁)
  exact z₁ (h z z₂)

/-- `lem:forced` Separations witnessed from one member of a proper set force that set to be a cluster. -/
theorem force_cluster (xs : List X) (all : ∀ x, x ∈ xs) (l : Laminar H)
    {C : Cluster X} (p : Proper C) {x : X} (_cx : C x)
    (pairs : ∀ y, C y → x ≠ y → ∀ z, ¬C z → Shows H x y z) : H C := by
  obtain ⟨⟨a,b,ca,cb,ne⟩,z,cz⟩ := p
  have one (y : X) (cy : C y) (e : x ≠ y) : ∃ S, H S ∧ S x ∧ S y ∧ Inside S C := by
    obtain ⟨B,hb,bx,by',_⟩ := pairs y cy e z cz
    obtain ⟨A,⟨ha,ax,ay⟩,m⟩ := bounded_argmax
      (P:=fun S => H S ∧ S x ∧ S y)
      (fun S => xs.length - SideSize xs S) xs.length (fun _ => Nat.sub_le _ _)
      ⟨B,hb,bx,by'⟩
    refine ⟨A,ha,ax,ay,fun u au => ?_⟩
    apply Classical.byContradiction
    intro u'
    obtain ⟨D,hd,dx,dy,nd⟩ := pairs y cy e u u'
    rcases l ha hd x ax dx with h|h
    · exact nd (h u au)
    have t := m D ⟨hd,dx,dy⟩
    have b₁ : SideSize xs A ≤ xs.length := List.length_filter_le _ _
    exact nd (side_reverse h (by omega) (all u) au)
  obtain ⟨y,cy,ny⟩ : ∃ y, C y ∧ x ≠ y := by
    by_cases e : x = a
    · exact ⟨b,cb,e ▸ ne⟩
    exact ⟨a,ca,e⟩
  obtain ⟨A,ha,ax,_,ac⟩ := one y cy ny
  obtain ⟨S,⟨hs,sx,sc⟩,m⟩ := bounded_argmax
    (P:=fun S => H S ∧ S x ∧ Inside S C) (SideSize xs) xs.length
    (fun _ => List.length_filter_le _ _) ⟨A,ha,ax,ac⟩
  have cs : Inside C S := by
    intro u cu
    by_cases e : x = u
    · exact e ▸ sx
    obtain ⟨D,hd,dx,du,dc⟩ := one u cu e
    rcases l hs hd x sx dx with h|h
    · exact side_reverse h (m D ⟨hd,dx,dc⟩) (all u) du
    exact h u du
  exact (funext fun u => propext (Iff.intro (sc u) (cs u)) : S = C) ▸ hs

/-- `lem:determine` Agreement with all resolved triples of a binary hierarchy determines the nontrivial clusters. -/
theorem same_from_triples (xs : List X) (all : ∀ x, x ∈ xs) (l : Laminar H) (b : Binary K)
    (sub : ∀ x y z, x ≠ y → Shows K x y z → Shows H x y z) : SameShape H K := by
  intro C p
  obtain ⟨x,y,cx,_,_⟩ := p.1
  constructor
  · intro hc
    apply force_cluster xs all b.1 p cx
    intro u cu ne v nv
    have xv : x ≠ v := fun e => nv (e ▸ cx)
    have uv : u ≠ v := fun e => nv (e ▸ cu)
    have r : Shows H x u v := ⟨C,hc,cx,cu,nv⟩
    rcases b.2 x u v ne xv uv with a|a|a
    · exact a
    · exact (incompatible l r (sub _ _ _ xv a)).elim
    exact (incompatible l (flip_show r) (sub _ _ _ uv a)).elim
  intro hc
  apply force_cluster xs all l p cx
  intro u cu ne v nv
  exact sub _ _ _ ne ⟨C,hc,cx,cu,nv⟩

end
end TripletPareto
