module

public import LinkedPattern.Clone

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X Y A : Type*} {t l r : Tree X} {q : Tree Y} {x : X}

variable {l' r' t' : Tree (X ⊕ Bool)} {c : Bool} {R : Tree X} {N : Network X}


variable {α : ℚ} {C : List (X → A)} {s T : Finset X} {v : ℚ}

theorem weighted_min {S : Set ℚ} (hα : 0 ≤ α) (ne : S.Nonempty)
    (form : ∀ z ∈ S, ∃ m n : ℕ, z = (m : ℚ) + α * n) :
    ∃ z, IsLeast S z := by
  let D := (α.den : ℚ)
  have pos : 0 < D := Nat.cast_pos.mpr α.den_pos
  have val (z : ℚ) (hz : z ∈ S) : ∃ k : ℕ, D * z = (k : ℚ) := by
    obtain ⟨m,n,rfl⟩ := form z hz
    refine ⟨α.den * m + α.num.toNat * n,?_⟩
    rw [mul_add,←mul_assoc,show D * α = _ from α.den_mul_eq_num]
    simp [D]
    left
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hα)).symm
  let K : Set ℕ := {k | ∃ z ∈ S, D * z = (k : ℚ)}
  have kn : K.Nonempty := by
    obtain ⟨z,hz⟩ := ne
    obtain ⟨k,h⟩ := val z hz
    exact ⟨k,z,hz,h⟩
  obtain ⟨z,hz,e⟩ := Nat.sInf_mem kn
  refine ⟨z,hz,fun y hy => ?_⟩
  obtain ⟨k,h⟩ := val y hy
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [e,h]
  exact Nat.cast_le.mpr (Nat.sInf_le (s := K) ⟨y,hy,h⟩)

theorem zip_le {I J : Type*} {f g : I → J → ℕ} (a : List I) (b : List J)
    (h : ∀ x ∈ a, ∀ y, f x y ≤ g x y) :
    (a.zipWith f b).sum ≤ (a.zipWith g b).sum := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      simp only [List.zipWith_cons_cons,List.sum_cons]
      exact Nat.add_le_add (h _ List.mem_cons_self y)
        (ih ys (fun z m => h z (List.mem_cons_of_mem _ m)))

theorem zip_eq {I J : Type*} {f g : I → J → ℕ} (a : List I) (b : List J)
    (h : ∀ x ∈ a, ∀ y, f x y = g x y) :
    (a.zipWith f b).sum = (a.zipWith g b).sum :=
  le_antisymm (zip_le a b (fun x m y => (h x m y).le))
    (zip_le a b (fun x m y => (h x m y).ge))

theorem map_switches (f : Bool → Bool) (p : List Bool) :
    switches (p.map f) ≤ switches p := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [List.map_cons,List.map_cons,switches,switches]
      apply Nat.add_le_add _ ih
      by_cases e : x = y <;> simp [e];split <;> omega

theorem tree_exists (l : List X) (ne : l ≠ []) : ∃ t : Tree X, tips t = l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : xs = []
    · subst xs;exact ⟨.tip x,rfl⟩
    obtain ⟨t,h⟩ := ih e
    exact ⟨.fork (.tip x) t,by simp [tips,h]⟩

variable [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]

theorem feasible_min (T : Finset X) (C : List (X → A)) (hα : 0 ≤ α) (hn : 4 ≤ T.card) :
    ∃ z, IsLeast (feasibleScores T C α) z := by
  apply weighted_min hα
  · have tl := T.length_toList
    obtain ⟨t,h⟩ := tree_exists T.toList (by intro z;rw [z,List.length_nil] at tl;omega)
    obtain ⟨N,v,_⟩ := tree_network A (t := t) (by rw [h,tl];exact hn) (h.symm ▸ T.nodup_toList)
    rw [h,toList_toFinset] at v
    exact ⟨_,N,List.replicate C.length false,v,List.length_replicate,rfl⟩
  rintro _ ⟨M,p,_,_,rfl⟩
  exact ⟨_,switches p,rfl⟩

theorem projection_le (sub : s ⊆ T) (hn : 4 ≤ s.card) (hα : 0 ≤ α)
    (hv : v ∈ feasibleScores T C α) : ∃ z ∈ feasibleScores s C α, z ≤ v := by
  obtain ⟨n,p,h,len,rfl⟩ := hv
  obtain ⟨m,f,hm,_,le⟩ := project sub hn h A
  refine ⟨_,⟨m,p.map f,hm,by simpa using len,rfl⟩,?_⟩
  rw [networkScore,networkScore,List.zipWith_map_right]
  exact add_le_add (Nat.cast_le.mpr (zip_le _ _ (fun col _ => le col)))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (map_switches f p)) hα)

def Covers (C : List (X → A)) (s T : Finset X) : Prop :=
  ∀ y ∈ T, ∃ x ∈ s, rowOf C x = rowOf C y

theorem widen_one {y : X} (hn : y ∉ s) (hx : x ∈ s) (eq : rowOf C x = rowOf C y)
    (hv : v ∈ feasibleScores s C α) : v ∈ feasibleScores (insert y s) C α := by
  obtain ⟨n,p,h,len,rfl⟩ := hv
  refine ⟨copied n x y,p,copied_ok h hx hn,len,?_⟩
  unfold networkScore
  rw [zip_eq C p (f := displayCost n) (g := displayCost (copied n x y))
    (fun _ m c => (copied_cost h hx hn (List.map_inj_left.mp eq _ m) c).symm)]

theorem extend (sub : s ⊆ T) (cov : Covers C s T) :
    feasibleScores s C α ⊆ feasibleScores T C α := by
  intro v hv
  suffices ∀ b : Finset X, b ⊆ T → v ∈ feasibleScores (b ∪ s) C α by
    simpa [Finset.union_eq_left.mpr sub] using this T (Subset.refl _)
  intro b
  induction b using Finset.induction_on with
  | empty => simp [hv]
  | @insert y b hy ih =>
    intro m
    have q := ih ((insert_subset_iff.mp m).2)
    obtain ⟨x,hx,e⟩ := cov y (insert_subset_iff.mp m).1
    rw [insert_union]
    by_cases n : y ∈ b ∪ s
    · rw [insert_eq_of_mem n];exact q
    exact widen_one n (mem_union_right _ hx) e q

theorem kernel_min (sub : s ⊆ T) (hn : 4 ≤ s.card) (hα : 0 ≤ α) (cov : Covers C s T) :
    ∃ z, IsLeast (feasibleScores T C α) z ∧ IsLeast (feasibleScores s C α) z := by
  obtain ⟨z,hs⟩ := feasible_min s C hα hn
  refine ⟨z,⟨extend sub cov hs.1,fun v hv => ?_⟩,hs⟩
  obtain ⟨_,m,l⟩ := projection_le sub hn hα hv
  exact (hs.2 m).trans l

omit [Fintype A] [Nonempty A] in
theorem cover_size (T : Finset X) (C : List (X → A)) (hn : 4 ≤ T.card) :
    ∃ s ⊆ T, Covers C s T ∧ s.card = max 4 (T.image (rowOf C)).card := by
  let B := T.image (rowOf C)
  obtain ⟨x,_⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have choose : ∀ b : List A, ∃ y : X, b ∈ B → y ∈ T ∧ rowOf C y = b := by
    intro b
    by_cases h : b ∈ B
    · obtain ⟨y,m,e⟩ := mem_image.mp h
      exact ⟨y,fun _ => ⟨m,e⟩⟩
    exact ⟨x,fun k => (h k).elim⟩
  let g : List A → X := fun b => (choose b).choose
  have pick (b) (hb : b ∈ B) : g b ∈ T ∧ rowOf C (g b) = b := (choose b).choose_spec hb
  have sub : B.image g ⊆ T := by
    intro y m
    obtain ⟨b,v,rfl⟩ := mem_image.mp m
    exact (pick b v).1
  have le := (card_image_le (s := B) (f := g)).trans (le_max_right 4 B.card)
  obtain ⟨s,ss,st,sz⟩ := exists_subsuperset_card_eq sub le (max_le hn card_image_le)
  refine ⟨s,st,fun y hy => ?_,sz⟩
  have my : rowOf C y ∈ B := mem_image_of_mem _ hy
  exact ⟨_,ss (mem_image_of_mem g my),(pick _ my).2⟩

omit [Fintype A] [Nonempty A] [DecidableEq X] in
theorem four_cap (sub : s ⊆ T) (hn : 4 ≤ T.card)
    (cap : ∀ r : List A, classSize s C r = min 4 (classSize T C r)) :
    4 ≤ s.card ∧ Covers C s T := by
  have pos (x : X) (m : x ∈ T) : 0 < classSize T C (rowOf C x) :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨m,rfl⟩⟩
  constructor
  · by_contra! h
    have rev : T ⊆ s := by
      intro x m
      let pred := fun y => rowOf C y = rowOf C x
      have b : classSize s C (rowOf C x) ≤ s.card := card_filter_le _ _
      have e := cap (rowOf C x)
      have ce : classSize T C (rowOf C x) ≤ classSize s C (rowOf C x) := by omega
      have eq := eq_of_subset_of_card_le (filter_subset_filter pred sub) ce
      have z : x ∈ s.filter pred := eq.symm ▸ mem_filter.mpr ⟨m,rfl⟩
      exact (mem_filter.mp z).1
    exact (not_le.mpr h) (hn.trans (card_le_card rev))
  intro y m
  have v : 0 < classSize s C (rowOf C y) := by
    rw [cap]
    exact lt_min (by decide) (pos y m)
  obtain ⟨x,t⟩ := card_pos.mp v
  exact ⟨x,mem_filter.mp t⟩

end
end LinkedPattern
