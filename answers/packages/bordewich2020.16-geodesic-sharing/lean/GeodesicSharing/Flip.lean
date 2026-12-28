module
public import GeodesicSharing.Gates
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {v c u b x a : V} {i j : ℕ}

def turnBit (x : V) (i : ℕ) : V := delta x {i}

@[simp] theorem turn_delta (x : V) (i : ℕ) : delta x (turnBit x i) = {i} := by
  ext j
  simp only [turnBit,mem_delta,mem_singleton]
  tauto

theorem turn_mem (n : j ≠ i) : j ∈ turnBit x i ↔ j ∈ x := by
  simp [turnBit,n]

theorem turn_sub (s : x ⊆ c) (m : i ∈ c) : turnBit x i ⊆ c :=
  delta_sub s (singleton_subset_iff.mpr m)

theorem turn_diff (m : i ∈ delta x b) : i ∈ turnBit x i ↔ i ∈ b := by
  simp only [turnBit,mem_delta,mem_singleton] at m ⊢
  tauto

theorem turn_erase (m : i ∈ delta x b) : delta (turnBit x i) b = (delta x b).erase i := by
  ext j
  by_cases n : j = i
  · simp [n,turn_diff m]
  simp [turn_mem n,n]

theorem Coherent.turn (h : Coherent D x) (m : i ∈ D.coords)
    (p : ∀ j ∈ D.coords, i ≠ j → ∃ y ∈ D.X,
      (i ∈ turnBit x i ↔ i ∈ y) ∧ (j ∈ x ↔ j ∈ y)) :
    Coherent D (turnBit x i) := by
  refine ⟨turn_sub h.1 m,?_⟩
  intro j a k b n
  by_cases d : j = i
  · subst j
    simpa only [turn_mem (Ne.symm n)] using p _ b n
  by_cases e : k = i
  · subst k
    obtain ⟨y,w,r,s⟩ := p _ a (Ne.symm n)
    exact ⟨y,w,(turn_mem d).trans s,r⟩
  simpa only [turn_mem d,turn_mem e] using h.2 j a k b n

theorem Coherent.next (h : Coherent D x) (k : Coherent D b) (n : x ≠ b) :
    ∃ i ∈ delta x b, Coherent D (turnBit x i) := by
  let F (i : ℕ) := D.X.filter fun y => (i ∈ b ↔ i ∈ y)
  obtain ⟨i,m,p⟩ := exists_max_image _ (fun j => (F j).card) (delta_ne n)
  have a := delta_sub h.1 k.1 m
  refine ⟨i,m,h.turn a ?_⟩
  intro j t ne
  rw [turn_diff m]
  by_cases l : j ∈ delta x b
  · by_contra! no
    have q := mem_delta.mp l
    have s : F i ⊆ F j := by
      intro y u
      obtain ⟨w,r⟩ := mem_filter.mp u
      have d := no y w r
      exact mem_filter.mpr ⟨w,by tauto⟩
    have eq := eq_of_subset_of_card_le s (p _ l)
    obtain ⟨z,r,e⟩ := different D b a t ne
    have f : z ∈ F i ↔ z ∈ F j := by rw [eq]
    simp only [F,mem_filter,r,true_and] at f
    simp only [mem_delta] at e
    tauto
  have q : j ∈ x ↔ j ∈ b := by simpa using l
  rw [q]
  exact k.2 i a j t ne

theorem Oct.change (o : Oct D v c) (h : survives D x) :
    ∃ i ∈ c, i ∈ delta v x := by
  by_contra! k
  have eq (y : V) : delta y x ∩ c = delta y v ∩ c := by
    ext i
    by_cases m : i ∈ c
    · have e : i ∈ v ↔ i ∈ x := by simpa using k i m
      simp [m,e]
    simp [m]
  have e : (fun y => delta y x ∩ c) = fun y => delta y v ∩ c := funext eq
  apply (alive.mp h).2 c
  exact ⟨o.1,o.2.1,fun y m => by rw [eq];exact o.2.2.1 _ m,by rw [e];exact o.2.2.2⟩

theorem Oct.touches (o : Oct D v c) (h : survives D x) (m : delta x v = {i}) : i ∈ c := by
  obtain ⟨j,a,b⟩ := o.change h
  rw [delta_symm,m,mem_singleton] at b
  exact b ▸ a

theorem Oct.detour (o : Oct D v c) (h : Coherent D v) (a : survives D x)
    (m : delta x v = {i}) (mj : j ∈ c) (ne : i ≠ j) : survives D (turnBit x j) := by
  have mi := o.touches a m
  have q : delta (turnBit x j) v = {i,j} := by
    ext k
    have z : k ∈ delta x v ↔ k = i := by rw [m,mem_singleton]
    simp only [turnBit,mem_delta,mem_insert,mem_singleton] at z ⊢
    grind
  have s := insert_subset mi (singleton_subset_iff.mpr mj)
  obtain ⟨w,g,t⟩ := o.gate s (card_pair ne)
  have eq (k) (n : k ∈ c) : k ∈ turnBit x j ↔ k ∈ w := by
    have p : k ∈ delta w v ∩ c ↔ k ∈ delta (turnBit x j) v := by rw [t,q]
    simp only [mem_delta,mem_inter,n,and_true] at p
    tauto
  apply alive.mpr
  constructor
  · apply (alive.mp a).1.turn (o.1 mj)
    intro k u z
    by_cases e : k ∈ c
    · exact ⟨w,g,eq _ mj,(turn_mem z.symm).symm.trans (eq _ e)⟩
    obtain ⟨y,r,p,b⟩ := (o.exterior h mj u e).1
    have f : k ∉ delta x v := by rw [m];exact fun y => e (mem_singleton.mp y ▸ mi)
    have l : j ∉ delta x v := by simp [m,ne.symm]
    refine ⟨y,r,?_⟩
    simp only [mem_delta,turnBit,mem_singleton] at p b f l ⊢
    tauto
  intro u r
  have cu := o.same_block h r mj (r.touches a (turn_delta ..))
  subst u
  have p := r.2.2.1 w g
  have z : delta w (turnBit x j) ∩ c = ∅ := by
    ext k
    by_cases e : k ∈ c
    · simp [e,eq k e]
    simp [e]
  simp [z] at p

theorem next_alive (a : survives D x) (h : survives D b) (n : x ≠ b) :
    ∃ i ∈ delta x b, survives D (turnBit x i) := by
  obtain ⟨i,m,k⟩ := (alive.mp a).1.next (alive.mp h).1 n
  by_cases s : ∀ c, ¬Oct D (turnBit x i) c
  · exact ⟨i,m,alive.mpr ⟨k,s⟩⟩
  push Not at s
  obtain ⟨c,o⟩ := s
  obtain ⟨j,g,w⟩ := o.change h
  rw [turn_erase m] at w
  obtain ⟨u,r⟩ := mem_erase.mp w
  exact ⟨j,r,o.detour k a (turn_delta ..) g (Ne.symm u)⟩

end GeodesicSharing
