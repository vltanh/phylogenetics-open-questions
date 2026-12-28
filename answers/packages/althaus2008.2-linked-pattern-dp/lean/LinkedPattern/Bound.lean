module

public import LinkedPattern.Greedy

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X Y A : Type*} {t l r : Tree X} {q : Tree Y} {x : X}

variable [Fintype A] [Nonempty A] [DecidableEq A] {f g : X → Finset A} {u v p : A}


omit [Fintype A] [Nonempty A] in
theorem fitch_congr (h : ∀ z ∈ tips t, f z = g z) : fitch f t = fitch g t := by
  induction t with
  | tip z => rw [fitch,h _ (by simp [tips])];rfl
  | fork a b ih jh =>
    rw [fitch_fork,ih (fun z m => h z (by simp [tips,m])),
      jh (fun z m => h z (by simp [tips,m]))];rfl

theorem bounded (d : (tips t).Nodup) (x : X) (b : ℕ)
    (h : ∀ z ∈ tips t, z ≠ x → f z = g z)
    (a : ∀ p, (if p ∈ f x then 0 else 1) ≤ (if p ∈ g x then 0 else 1) + b) :
    rootValue f t ≤ rootValue g t + b ∧ ∀ p, edgeValue f t p ≤ edgeValue g t p + b := by
  induction t generalizing b with
  | tip y =>
    refine ⟨by simp [rootValue],fun p => ?_⟩
    by_cases m : y = x
    · subst y;exact a p
    rw [edgeValue,edgeValue,h _ (by simp [tips]) m];omega
  | fork l r ih jh =>
    have ⟨dl,dr,sep⟩ := fork_nd d
    have lh := fun z m => h z (List.mem_append.mpr (.inl m))
    have rh := fun z m => h z (List.mem_append.mpr (.inr m))
    have equal (s : Tree X) (n : x ∉ tips s) (e : ∀ z ∈ tips s, z ≠ x → f z = g z) :
        ∀ p, edgeValue f s p = edgeValue g s p := by
      intro p
      clear ih jh
      induction s generalizing p with
      | tip z =>
        rw [edgeValue,edgeValue,e z (by simp [tips]) (by simpa [tips,ne_comm] using n)]
      | fork u v ku kv =>
        rw [tips,List.mem_append,not_or] at n
        have hu := ku n.1 (fun z m => e z (List.mem_append.mpr (.inl m)))
        have hv := kv n.2 (fun z m => e z (List.mem_append.mpr (.inr m)))
        simp only [edgeValue,hu,hv]
    have sum (p : A) :
        edgeValue f l p + edgeValue f r p ≤ edgeValue g l p + edgeValue g r p + b := by
      by_cases m : x ∈ tips l
      · rw [equal r (sep _ m) rh p]
        have := (ih dl b lh a).2 p
        omega
      rw [equal l m lh p]
      have := (jh dr b rh a).2 p
      omega
    constructor
    · obtain ⟨z,e⟩ := root_choice g l r
      rw [e]
      exact (root_at f l r z).trans (sum z)
    intro p
    obtain ⟨z,e⟩ := edge_choice g l r p
    have := sum z
    have := edge_at f l r p z
    omega

variable [DecidableEq X] {y : X} {S T : Finset X} {C : List (X → A)} {d : ℕ}

theorem clone_inc (m : x ∈ tips t) (n : y ∉ tips t) (nd : (tips t).Nodup) (col : X → A) :
    rootValue (fun z => {col z}) (clone x y t) ≤
      rootValue (fun z => {col z}) t + costChange (col x) (col y) := by
  let g := fun z => if z = y then col x else col z
  have c : (tips (clone x y t)).Nodup := by
    apply (clone_perm nd x y).nodup_iff.mpr
    rw [insertAt,ite_eq_left m]
    exact List.nodup_cons.mpr ⟨n,nd⟩
  have h : rootValue (fun z => {g z}) (clone x y t) = rootValue (fun z => {col z}) t := by
    rw [root_minimum (singleton_ok g _),root_minimum (singleton_ok col _)]
    have e : ({g x} : Finset A) = {g y} := by simp [g]
    rw [cloned_mask (fun z => {g z}) e (singleton_nonempty _) t]
    congr 1
    exact fitch_congr (fun z u => by simp [g,show z ≠ y from fun q => n (q ▸ u)])
  rw [←h]
  apply (bounded c y _ (g := fun z => {g z}) (f := fun z => {col z}) _ _).1
  · intro z _ a
    simp [g,a]
  intro a
  simp [g,costChange]
  split_ifs <;> grind

def treeCost (C : List (X → A)) (t : Tree X) :=
  (C.map (fun col => rootValue (fun z => {col z}) t)).sum

theorem clone_sum (m : x ∈ tips t) (n : y ∉ tips t) (nd : (tips t).Nodup) (C : List (X → A)) :
    treeCost C (clone x y t) ≤ treeCost C t + hamming C x y := by
  induction C with
  | nil => rfl
  | cons col C ih =>
    have := clone_inc m n nd col
    simp only [treeCost,hamming,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem seed_tree (greedy : Prim C T S d) (nd : (tips t).Nodup) (eq : (tips t).toFinset = S) :
    ∃ b, (tips b).Nodup ∧ (tips b).toFinset = T ∧ treeCost C b ≤ treeCost C t + d := by
  induction greedy generalizing t with
  | done => exact ⟨_,nd,eq,by simp⟩
  | @add S x y d hx hy fresh least rest ih =>
    rw [←eq,List.mem_toFinset] at hx fresh
    have p := clone_perm nd x y
    rw [insertAt,ite_eq_left hx] at p
    obtain ⟨b,u,v,k⟩ := ih (p.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,nd⟩))
      ((permFin p).trans (by rw [List.toFinset_cons,eq]))
    have := clone_sum hx fresh nd C
    exact ⟨_,u,v,by omega⟩

theorem seed_at (greedy : Prim C T {x} d) :
    ∃ b : Tree X, (tips b).Nodup ∧ (tips b).toFinset = T ∧ treeCost C b ≤ d := by
  obtain ⟨b,u,v,k⟩ := seed_tree greedy (t := .tip x) (by simp [tips]) (by simp [tips])
  have eq : treeCost C (.tip x) = 0 := by simp [treeCost,rootValue]
  exact ⟨_,u,v,by omega⟩

omit [DecidableEq X] [Nonempty A] in
theorem constant_score {N : Network X} (α : ℚ) (C : List (X → A)) (t : Tree X)
    (h : ∀ col : X → A, displayCost N col false = rootValue (fun z => {col z}) t) :
    networkScore α C N (List.replicate C.length false) = treeCost C t := by
  have z (n : ℕ) : switches (List.replicate n false) = 0 := by
    cases n with
    | zero => rfl
    | succ n =>
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ,List.replicate_succ,switches,←List.replicate_succ,ih];rfl
  have e : (C.zipWith (displayCost N) (List.replicate C.length false)).sum = treeCost C t := by
    induction C with
    | nil => rfl
    | cons col C ih =>
      simp only [treeCost,List.length_cons,List.replicate_succ,List.map_cons,List.sum_cons,
        List.zipWith_cons_cons,h] at *
      rw [ih]
  simp [networkScore,switchTerm,z,e]

theorem seed_valid_score (greedy : Prim C T {x} d) (size : 4 ≤ T.card) (α : ℚ) :
    ∃ N : Network X, N.admissible T ∧
      networkScore α C N (List.replicate C.length false) ≤ (d : ℚ) := by
  obtain ⟨b,u,v,k⟩ := seed_at greedy
  rw [←v,List.toFinset_card_of_nodup u] at size
  obtain ⟨N,h,z⟩ := tree_network A size u
  exact ⟨N,v ▸ h,(constant_score α C b z).trans_le (Nat.cast_le.mpr k)⟩

theorem greedy_certificate (greedy : Prim C T {x} d) (m : x ∈ T) {α v : ℚ} (hα : 0 ≤ α)
    (hv : v ∈ feasibleScores T C α) :
    (T.card : ℚ) * d ≤ 2 * ((T.card - 1 : ℕ) : ℚ) * v := by
  obtain ⟨N,p,h,len,rfl⟩ := hv
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hα (Nat.cast_nonneg (switches p)))) (by
      exact mul_nonneg (by decide) (Nat.cast_nonneg _)))
  exact_mod_cast mst_bound m greedy h p len

theorem greedy_approx (greedy : Prim C T {x} d) (m : x ∈ T) (size : 4 ≤ T.card)
    {α : ℚ} (hα : 0 ≤ α) :
    ∃ N : Network X, N.admissible T ∧
      networkScore α C N (List.replicate C.length false) ≤ (d : ℚ) ∧
      ∀ v ∈ feasibleScores T C α, (T.card : ℚ) * d ≤ 2 * ((T.card - 1 : ℕ) : ℚ) * v := by
  obtain ⟨N,v,q⟩ := seed_valid_score greedy size α
  exact ⟨N,v,q,fun _ z => greedy_certificate greedy m hα z⟩

end
end LinkedPattern
