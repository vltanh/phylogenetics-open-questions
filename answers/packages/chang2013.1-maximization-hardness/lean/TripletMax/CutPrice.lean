module

public import TripletMax.CutDefs
public import TripletMax.Costs
public import TripletMax.TreeBridge
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace TripletMax

open Finset
variable {t : Tree} {A B D X V : Clade} {E : Edges}

theorem crossing_tips (e : ℕ × ℕ) (ha : e.1 ∈ X) (hb : e.2 ∈ X) (ne : e.1 ≠ e.2) :
    (∑ i ∈ X, crosses e {i}) = 2 := by
  have eq (i : ℕ) : crosses e {i} =
      (if e.1 = i then 1 else 0) + (if e.2 = i then 1 else 0) := by
    by_cases h : e.1 = i
    · subst i
      simp [crosses, Ne.symm ne]
    · simp [crosses,h]
  simp_rw [eq]
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left ha, ite_eq_left hb]

theorem crossing_sum (ht : WellFormed t) (e : ℕ × ℕ)
    (ha : e.1 ∈ leaves t) (hb : e.2 ∈ leaves t) :
    (∑ C ∈ clusters t, crosses e C) = span t {e.1} {e.2} := by
  have eq : (∑ C ∈ clusters t, crosses e C) +
      2 * (∑ C ∈ clusters t, if ({e.1} : Clade) ∪ {e.2} ⊆ C then 1 else 0) =
      (∑ C ∈ clusters t, if ({e.1} : Clade) ⊆ C then 1 else 0) +
      (∑ C ∈ clusters t, if ({e.2} : Clade) ⊆ C then 1 else 0) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro C _
    by_cases x : e.1 ∈ C <;> by_cases y : e.2 ∈ C <;>
      simp [crosses, insert_subset_iff, x, y]
  have a := singleton_subset_iff.mpr ha
  have b := singleton_subset_iff.mpr hb
  rw [depth_count ht (show (({e.1} : Clade) ∪ {e.2}).Nonempty by simp),
    depth_count ht (singleton_nonempty e.1), depth_count ht (singleton_nonempty e.2),
    ite_eq_left (union_subset a b), ite_eq_left a, ite_eq_left b] at eq
  unfold span
  omega

theorem cherry_exact (ht : WellFormed t) (e : ℕ × ℕ)
    (ha : e.1 ∈ leaves t) (hb : e.2 ∈ leaves t) (ne : e.1 ≠ e.2) :
    duplications t (cherryGene e) = 0 ∧
    coalescence t (cherryGene e) = 2 + price (crosses e) t := by
  have a := singleton_subset_iff.mpr ha
  have b := singleton_subset_iff.mpr hb
  have u := union_subset a b
  have ia : e.1 ∈ ({e.1} : Clade) ∪ {e.2} := by simp
  have ib : e.2 ∈ ({e.1} : Clade) ∪ {e.2} := by simp
  have x := lca_nontrivial_ne_leaf t ht _ _ _ ia ib ne u
  have y := lca_nontrivial_ne_leaf t ht _ _ _ ib ia ne.symm u
  constructor
  · exact show 0 + 0 + nodeDup t {e.1} {e.2} = 0 by
      rw [nodeDup, ite_eq_right (not_or.mpr ⟨x,y⟩)]
  · change 0 + 0 + span t {e.1} {e.2} = _
    rw [zero_add, zero_add, ← crossing_sum ht e ha hb, cluster_sum _ _ ht,
      crossing_tips e ha hb ne, add_comm]

theorem cut_add (t : Tree) (e : ℕ × ℕ) (E : Edges) :
    price (cut (e :: E)) t = price (crosses e) t + price (cut E) t := by
  induction t with
  | leaf => rfl
  | fork l r il ir =>
    have h (C : Clade) : cut (e :: E) C = crosses e C + cut E C := rfl
    rw [price,price,price,il,ir,h]
    omega

/-- `thm:pairs` A pair profile sums the cut weights along the species tree. -/
theorem cut_identity (b : ℕ) (ht : WellFormed t) (h : GraphOn (leaves t) E) :
    utility 1 b t (pairs E) = 2 * E.length + price (cut E) t := by
  induction E with
  | nil =>
    have z : price (cut []) t = 0 := by
      clear h ht
      induction t <;> simp_all [price,cut]
    simp [utility,pairs,z]
  | cons e E ih =>
    obtain ⟨a,k,d⟩ := h e (by simp)
    obtain ⟨du,dc⟩ := cherry_exact ht e a k d
    change linear 1 b t (cherryGene e) + utility 1 b t (pairs E) = _
    rw [linear,du,dc,ih (fun x hx => h x (by simp [hx])),cut_add,
      List.length_cons,mul_zero,one_mul]
    omega

theorem cut_inter (h : GraphOn V E) (A : Clade) : cut E (A ∩ V) = cut E A := by
  exact congrArg List.sum (List.map_congr_left (fun e he => by
    simp [crosses,(h _ he).1,(h _ he).2.1]))

theorem cut_empty (E : Edges) : cut E ∅ = 0 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change crosses e ∅ + cut E ∅ = 0
    simp [ih,crosses]

theorem cut_full (h : GraphOn V E) : cut E V = 0 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change crosses e V + cut E V = 0
    obtain ⟨u,v,_⟩ := h e (by simp)
    simp [u,v,crosses,ih (fun x hx => h x (by simp [hx]))]

theorem cut_le (E : Edges) (A : Clade) : cut E A ≤ E.length := by
  induction E with
  | nil => exact le_rfl
  | cons e E ih =>
    change crosses e A + cut E A ≤ E.length + 1
    unfold crosses
    split_ifs <;> omega

theorem graph_mono (h : GraphOn V E) (m : V ⊆ X) : GraphOn X E := by
  exact fun _ he => ⟨m (h _ he).1, m (h _ he).2.1, (h _ he).2.2⟩

theorem internal_bound (w : Price) (k : ℕ) (h : ∀ A, w A ≤ k) (t : Tree) :
    price w t ≤ forks t * k := by
  induction t with
  | leaf => simp [price, forks]
  | fork l r il ir =>
    rw [price, forks, Nat.add_mul, Nat.one_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add il ir) (h _)

theorem upper_cut (g : GraphOn V E) (D : Clade) (big : width V E ≤ D.card)
    (b k : ℕ) (pos : 0 < k) (cap : k ≤ E.length) (no : ¬ CutAtLeast V E k)
    (t : Tree) (ht : On (V ∪ D) t) :
    utility 1 b t (pairs E) < D.card * k := by
  have upper (A : Clade) : cut E A ≤ k - 1 := by
    have v : cut E A < k :=
      Nat.lt_of_not_ge fun h => no ⟨A ∩ V,inter_subset_right,h.trans_eq (cut_inter g A).symm⟩
    omega
  have sub : V ⊆ leaves t := ht.2.symm ▸ subset_union_left
  rw [cut_identity b ht.1 (graph_mono g sub)]
  have count := forks_size ht.1
  rw [ht.2] at count
  have f : forks t ≤ V.card + D.card := by have := card_union_le V D; omega
  have hi := (internal_bound _ _ upper t).trans (Nat.mul_le_mul_right _ f)
  have l := Nat.mul_le_mul_left V.card (show k-1 ≤ E.length by omega)
  have eq : D.card * k = D.card * (k-1) + D.card := by
    conv => lhs; rw [show k = (k-1)+1 by omega]
    rw [Nat.mul_add,Nat.mul_one]
  rw [Nat.add_mul] at hi
  unfold width at big
  omega

end TripletMax
