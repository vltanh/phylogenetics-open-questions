module
public import RankedDistance.Connect
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

theorem uniform.union (p : uniform C A) (q : uniform C B) : uniform C (A ∪ B) := by
  intro V i x r y t j
  rw [mem_union,members_iff p i t r,members_iff q i t r]
  exact mem_union.mp j

theorem input_constant (s : Step C D) (p : partition C) (j : H ∈ D) : uniform C H := by
  obtain ⟨B,F,t⟩ := s.fans
  rw [t.2.2.2] at j
  obtain ⟨A,i,rfl⟩ := mem_image.mp j
  have y := p.uniform (mem_erase.mp i).2
  unfold fan
  split
  · exact y.union (p.uniform t.1)
  exact y

theorem left_finer (l : packed P) (r : packed Q) (s : Step P C) (t : Step Q C)
    (h : ¬ partition C) : finer P Q := by
  rcases t with ⟨A,a,B,b,_,rfl⟩|⟨A,a,B,b,H,d,ab,bh,ah,rfl⟩
  · exact (h (r.merge a b).1).elim
  have i := input_constant s l.1 (mem_insert_self _ _)
  have j := input_constant s l.1 (mem_insert_of_mem (mem_insert_self _ _))
  have e := disjoint_left.mp (r.1 _ a _ b ab)
  have f := disjoint_left.mp (r.1 _ b _ d bh)
  have g := disjoint_left.mp (r.1 _ a _ d ah)
  intro U v V p x m y w z
  obtain ⟨K,k,q⟩ : ∃ K ∈ Q, x ∈ K := by
    by_cases va : x ∈ A
    · exact ⟨_,a,va⟩
    by_cases vb : x ∈ B
    · exact ⟨_,b,vb⟩
    by_cases vh : x ∈ H
    · exact ⟨_,d,vh⟩
    have point : ∃ F ∈ ternary Q A B H, x ∈ F := by
      obtain ⟨T,G,u⟩ := s.fans
      by_cases o : V = T
      · obtain ⟨L,y⟩ := u.2.1
        exact ⟨fan T G L,by rw [u.2.2.2];exact mem_image_of_mem _ (u.2.2.1 y),
          fan_mem.mpr (.inr ⟨y,o ▸ m⟩)⟩
      exact ⟨fan T G V,by rw [u.2.2.2];exact mem_image_of_mem _ (mem_erase.mpr ⟨o,p⟩),
        fan_mem.mpr (.inl m)⟩
    obtain ⟨F,i,j⟩ := point
    simp only [ternary,mem_insert,mem_erase] at i
    rcases i with rfl|rfl|⟨_,_,_,o⟩
    · simp [va,vb] at j
    · simp [vb,vh] at j
    exact ⟨_,o,j⟩
  refine v _ k x q y ?_ z
  have z1 := members_iff i p m w
  have z2 := members_iff j p m w
  simp only [mem_union] at z1 z2
  by_cases o : K = A
  · subst K
    exact (z1.mp (.inl q)).resolve_right
      (fun c => (z2.mpr (.inl c)).elim (e q) (g q))
  by_cases u : K = B
  · subst K
    exact (z1.mp (.inr q)).resolve_left
      (fun c => (z2.mp (.inl q)).elim (e c) (g c))
  by_cases z' : K = H
  · subst K
    exact (z2.mp (.inr q)).resolve_left
      (fun c => (z1.mpr (.inr c)).elim (fun l => g l q) (fun l => f l q))
  have m' : K ∈ ternary Q A B H := by simp [ternary,z',u,o,k]
  exact input_constant s l.1 m' V p x m y w q

theorem right_merge (m : markers C) (s : Step C D) (p : partition D)
    (h : A ∈ C) (j : B ∈ C) (ne : A ≠ B) (x : a ∈ A) (y : a ∈ B) :
    D = merge C A B := by
  rcases s with ⟨I,i,J,q,r,rfl⟩|⟨I,i,J,q,H,k,b,c,d,rfl⟩
  · have force {U V : Cluster n} (u : U ∈ C) (v : V ∈ C) (l : U ≠ V)
        (f : a ∈ U) (g : a ∈ V) : U = I ∨ U = J := by
      by_contra! w
      have t : U ∈ merge C I J := mem_merge.mpr (.inr ⟨w.2,w.1,u⟩)
      by_cases z : a ∈ I ∪ J
      · exact m.novel i q r ((p.eq t (mem_insert_self _ _) f z) ▸ u)
      have o : V ≠ I := fun e => z (mem_union_left _ (e ▸ g))
      have d : V ≠ J := fun e => z (mem_union_right _ (e ▸ g))
      exact l (p.eq t (mem_merge.mpr (.inr ⟨d,o,v⟩)) f g)
    rcases force h j ne x y with rfl|rfl <;> rcases force j h ne.symm y x with e|e
    · exact (ne e.symm).elim
    · rw [e]
    · rw [e,merge_comm]
    exact (ne e.symm).elim
  obtain ⟨z,r,_⟩ := m _ q
  have eq : I ∪ J = J ∪ H :=
    p.eq (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      (mem_union_right _ r) (mem_union_left _ r)
  obtain ⟨u,v,t⟩ := m _ i
  have g : u ∈ J ∪ H := eq ▸ (show u ∈ I ∪ J from mem_union_left _ v)
  exact ((mem_union.mp g).elim (fun a => b (t _ q a).symm) (fun a => d (t _ k a).symm)).elim

theorem forced_neighbors {n : ℕ} (L L' C R R' : Cover n)
    (hC : ¬ partition C) (hL : partition L) (hL' : partition L')
    (hR : partition R) (hR' : partition R')
    (left : Step L C) (left' : Step L' C) (right : Step C R) (right' : Step C R')
    (hne : ∀ U ∈ L, U.Nonempty) (hne' : ∀ U ∈ L', U.Nonempty) :
    L = L' ∧ R = R' := by
  have p : packed L := ⟨hL,hne⟩
  have q : packed L' := ⟨hL',hne'⟩
  have e := left_finer p q left left' hC
  have g := left_finer q p left' left hC
  have support {L C : Cover n} (s : Step L C) {x : Fin n}
      (u : ∃ A ∈ L, x ∈ A) : ∃ A ∈ C, x ∈ A := by
    obtain ⟨A,i,v⟩ := u
    obtain ⟨B,F,t⟩ := s.fans
    rw [t.2.2.2]
    by_cases b : A = B
    · obtain ⟨H,h⟩ := t.2.1
      exact ⟨_,mem_image_of_mem _ (t.2.2.1 h),fan_mem.mpr (.inr ⟨h,b ▸ v⟩)⟩
    exact ⟨_,mem_image_of_mem _ (mem_erase.mpr ⟨b,i⟩),fan_mem.mpr (.inl v)⟩
  have sub {P Q : Cover n} (t : Step P C) (s : Step Q C)
      (l : packed P) (r : packed Q) (a : finer P Q) (b : finer Q P) : P ⊆ Q := by
    intro A i
    obtain ⟨x,m⟩ := l.2 _ i
    obtain ⟨V,j,y⟩ := support t ⟨A,i,m⟩
    obtain ⟨B,F,h⟩ := s.fans
    rw [h.2.2.2] at j
    obtain ⟨H,k,rfl⟩ := mem_image.mp j
    have u : ∃ D ∈ Q, x ∈ D := (fan_mem.mp y).elim
      (fun z => ⟨_,(mem_erase.mp k).2,z⟩) (fun z => ⟨_,h.1,z.2⟩)
    obtain ⟨D,d,f⟩ := u
    have eq : A = D := Subset.antisymm ((a _ (r.1.uniform d)).sub i m f)
      ((b _ (l.1.uniform i)).sub d f m)
    exact eq.symm ▸ d
  refine ⟨Subset.antisymm (sub left left' p q e g) (sub left' left q p g e),?_⟩
  have m := p.markers.step left
  unfold partition at hC
  push Not at hC
  obtain ⟨A,h,B,j,ne,t⟩ := hC
  obtain ⟨a,x,y⟩ := not_disjoint_iff.mp t
  exact (right_merge m right hR h j ne x y).trans (right_merge m right' hR' h j ne x y).symm

end RankedDistance
