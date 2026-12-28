module

public import DistanceMoments.Graph

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H : Type} {N M : Cactus X V E H} {a b c d x y z w : V}
    {e f k : E} {h j : H} {u v : Bool} {es fs : List E} {vs : List V}
    {P T : E → Prop} {U W : V → Prop} {s : Switch H} {α β γ δ : X}

lemma Cactus.follows.append_edge (m : N.follows (x :: vs) es)
    (l : (x :: vs).getLast? = some y) (k : N.joins e y z) :
    N.follows (x :: vs ++ [z]) (es ++ [e]) := by
  induction es generalizing x vs with
  | nil =>
    cases vs with
    | nil => simp at l;subst y;exact ⟨k,trivial⟩
    | cons => contradiction
  | cons f es ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      change N.joins f x v ∧ N.follows (v :: vs) es at m
      exact ⟨m.1,ih m.2 l⟩

lemma Cactus.follows.reaches (m : N.follows (x :: vs) es) (p : ∀ e ∈ es, P e)
    (l : (x :: vs).getLast? = some y) : N.reach P x y := by
  induction es generalizing x vs with
  | nil =>
    cases vs with
    | nil => simp at l;subst y;exact .refl _ _ _
    | cons => contradiction
  | cons f es ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      change N.joins f x v ∧ N.follows (v :: vs) es at m
      exact (m.1.step (p f (by simp))).comp (ih m.2 (fun e g => p e (by simp [g])) l)

lemma Cactus.follows.visited (m : N.follows (x :: vs) es)
    (g : e ∈ es) (r : N.incident e z) : z ∈ x :: vs := by
  induction es generalizing x vs with
  | nil => contradiction
  | cons f es ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      change N.joins f x v ∧ N.follows (v :: vs) es at m
      rcases List.mem_cons.mp g with h|h
      · subst f
        rcases m.1.cases r with u|u <;> simp [u]
      exact List.mem_cons_of_mem _ (ih m.2 h)

lemma Cactus.follows.visit (m : N.follows (x :: vs) es) (p : ∀ e ∈ es, P e)
    (r : z ∈ x :: vs) : N.reach P x z := by
  induction es generalizing x vs with
  | nil =>
    cases vs with
    | nil => simp at r;subst z;exact .refl _ _ _
    | cons => contradiction
  | cons f es ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      change N.joins f x v ∧ N.follows (v :: vs) es at m
      rcases List.mem_cons.mp r with u|u
      · subst z;exact .refl _ _ _
      exact (m.1.step (p f (by simp))).comp (ih m.2 (fun e g => p e (by simp [g])) u)

lemma Cactus.follows.nodup (m : N.follows (x :: vs) es)
    (n : (x :: vs).Nodup) : es.Nodup := by
  induction es generalizing x vs with
  | nil => simp
  | cons f es ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      change N.joins f x v ∧ N.follows (v :: vs) es at m
      obtain ⟨a,b⟩ := List.nodup_cons.mp n
      exact List.nodup_cons.mpr ⟨fun k => a (m.2.visited k m.1.left),ih m.2 b⟩

lemma Cactus.simplePath.unpack (m : N.simplePath x y es) :
    ∃ vs, (x :: vs).Nodup ∧ (x :: vs).getLast? = some y ∧ N.follows (x :: vs) es := by
  obtain ⟨vs,n,h,k,r⟩ := m
  obtain ⟨vs,rfl⟩ := List.head?_eq_some_iff.mp h
  exact ⟨vs,n,k,r⟩

lemma Cactus.simplePath.nodup (m : N.simplePath x y es) : es.Nodup := by
  obtain ⟨vs,n,_,p⟩ := m.unpack
  exact p.nodup n

lemma Cactus.simplePath.reaches (m : N.simplePath x y es) (p : ∀ e ∈ es, P e) :
    N.reach P x y := by
  obtain ⟨vs,_,k,r⟩ := m.unpack
  exact r.reaches p k

lemma Cactus.simplePath.uncons (m : N.simplePath x y (e :: es)) :
    ∃ z, N.joins e x z ∧ N.simplePath z y es := by
  obtain ⟨vs,n,k,p⟩ := m.unpack
  cases vs with
  | nil => contradiction
  | cons z vs =>
    change N.joins e x z ∧ N.follows (z :: vs) es at p
    exact ⟨z,p.1,_,(List.nodup_cons.mp n).2,rfl,k,p.2⟩

lemma Cactus.simplePath.nil (m : N.simplePath x y []) : x = y := by
  obtain ⟨vs,_,k,p⟩ := m.unpack
  cases vs
  · simpa using k
  contradiction

lemma suffix_walk (m : N.follows (x :: vs) es) (n : (x :: vs).Nodup)
    (k : (x :: vs).getLast? = some y) (p : ∀ e ∈ es, P e) (u : z ∈ x :: vs) :
    ∃ fs, N.simplePath z y fs ∧ ∀ e ∈ fs, P e := by
  induction es generalizing x vs with
  | nil =>
    cases vs with
    | nil => simp at u;subst z;exact ⟨[],⟨_,n,rfl,k,m⟩,p⟩
    | cons => contradiction
  | cons f es ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rcases List.mem_cons.mp u with j|j
      · subst z;exact ⟨_,⟨_,n,rfl,k,m⟩,p⟩
      change N.joins f x v ∧ N.follows (v :: vs) es at m
      exact ih m.2 (List.nodup_cons.mp n).2 k (fun e g => p e (by simp [g])) j

lemma Cactus.reach.simple (m : N.reach P x y) :
    ∃ es, N.simplePath x y es ∧ ∀ e ∈ es, P e := by
  induction m using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],⟨[y],by simp,rfl,rfl,trivial⟩,by simp⟩
  | @head x z u _ ih =>
    obtain ⟨e,j,g⟩ := u
    obtain ⟨es,h,p⟩ := ih
    obtain ⟨vs,n,k,r⟩ := h.unpack
    by_cases q : x ∈ z :: vs
    · exact suffix_walk r n k p q
    exact ⟨e :: es,⟨x :: z :: vs,List.nodup_cons.mpr ⟨q,n⟩,rfl,k,g,r⟩,
      by simpa only [List.forall_mem_cons] using And.intro j p⟩

end
end DistanceMoments
