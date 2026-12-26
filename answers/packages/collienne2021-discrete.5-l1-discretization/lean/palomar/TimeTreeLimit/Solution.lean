import Mathlib

/-! Standalone full proof replay. No Challenge or library import.
The canonical modules are also checked separately. -/

/- Source module: Defs.lean -/
/-! Canonical definitions for the finite chamber-walk model and clock program.
The chamber relation is instantiated by consecutive-rank NNI/rank adjacency.
All coordinates use zero-based occupied ranks. -/
namespace TimeTreeLimit

noncomputable section

abbrev Clock (N : ℕ) := Fin N → ℝ
abbrev IClock (N : ℕ) := Fin N → ℤ
abbrev Slot (N : ℕ) := {i : ℕ // i + 1 < N}

def Slot.lo {N : ℕ} (i : Slot N) : Fin N := ⟨i.1, by have := i.2; omega⟩
def Slot.hi {N : ℕ} (i : Slot N) : Fin N := ⟨i.1 + 1, i.2⟩

def Cone {N : ℕ} (u : Clock N) : Prop :=
  (∀ i, 0 ≤ u i) ∧ Monotone u

def IValid {N : ℕ} (u : IClock N) : Prop :=
  (∀ i, (i.val : ℤ) + 1 ≤ u i) ∧
  (∀ i j, i ≤ j → u i + (j.val : ℤ) - (i.val : ℤ) ≤ u j)

def l1 {N : ℕ} (u v : Clock N) : ℝ := ∑ i, |u i - v i|
def l2 {N : ℕ} (u v : Clock N) : ℝ := Real.sqrt (∑ i, (u i - v i)^2)
def il1 {N : ℕ} (u v : IClock N) : ℝ :=
  ∑ i, |(u i : ℝ) - (v i : ℝ)|

def stair {N : ℕ} (δ : ℝ) (u : Clock N) : Clock N :=
  fun i => u i + (i.val : ℝ) * δ
def embed {N : ℕ} (δ : ℝ) (u : IClock N) : Clock N :=
  fun i => δ * (u i : ℝ)
def slack {N : ℕ} (δ : ℝ) (u : IClock N) : Clock N :=
  fun i => δ * ((u i : ℝ) - (i.val : ℝ))
def quantize {N : ℕ} (δ : ℝ) (u : Clock N) : IClock N :=
  fun i => Int.floor (u i / δ) + (i.val : ℤ) + 1
def roundedSlack {N : ℕ} (δ : ℝ) (u : Clock N) : Clock N :=
  slack δ (quantize δ u)

/-- Finite walks in the actual glued chamber model. A segment lies in one
ordered-time cone; a facet step changes the ranked chamber at an equal-time face. -/
inductive Walk {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop) :
    (C × Clock N) → (C × Clock N) → Type _
  | nil (c : C) (u : Clock N) (hu : Cone u) : Walk Adj (c,u) (c,u)
  | segment (c : C) (u v : Clock N) (hu : Cone u) (hv : Cone v)
      {z : C × Clock N} (tail : Walk Adj (c,v) z) : Walk Adj (c,u) z
  | facet (c d : C) (i : Slot N) (u : Clock N) (hu : Cone u)
      (tie : u i.lo = u i.hi) (edge : Adj i c d)
      {z : C × Clock N} (tail : Walk Adj (d,u) z) : Walk Adj (c,u) z

def walkCost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ) {x y} : Walk Adj x y → ℝ
  | .nil _ _ _ => 0
  | .segment _ u v _ _ tail => norm u v + walkCost norm tail
  | .facet _ _ _ _ _ _ _ tail => walkCost norm tail

def walkSegments {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : Walk Adj x y → ℕ
  | .nil _ _ _ => 0
  | .segment _ _ _ _ _ tail => walkSegments tail + 1
  | .facet _ _ _ _ _ _ _ tail => walkSegments tail

def walkFacets {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : Walk Adj x y → ℕ
  | .nil _ _ _ => 0
  | .segment _ _ _ _ _ tail => walkFacets tail
  | .facet _ _ _ _ _ _ _ tail => walkFacets tail + 1

def distance {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (norm : Clock N → Clock N → ℝ) (x y : C × Clock N) : ℝ :=
  sInf {r | ∃ w : Walk Adj x y, walkCost norm w = r}

/-- Integer-grid walks with exact Manhattan segments. Each such segment
expands to ordinary unit length moves, so this is a compact DCT path model. -/
inductive GridWalk {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop) :
    (C × IClock N) → (C × IClock N) → Type _
  | nil (c : C) (u : IClock N) (hu : IValid u) : GridWalk Adj (c,u) (c,u)
  | segment (c : C) (u v : IClock N) (hu : IValid u) (hv : IValid v)
      {z : C × IClock N} (tail : GridWalk Adj (c,v) z) : GridWalk Adj (c,u) z
  | facet (c d : C) (i : Slot N) (u : IClock N) (hu : IValid u)
      (unit : u i.hi = u i.lo + 1) (edge : Adj i c d)
      {z : C × IClock N} (tail : GridWalk Adj (d,u) z) : GridWalk Adj (c,u) z

def gridCost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : GridWalk Adj x y → ℝ
  | .nil _ _ _ => 0
  | .segment _ u v _ _ tail => il1 u v + gridCost tail
  | .facet _ _ _ _ _ _ _ tail => 1 + gridCost tail

/-- Topology is determined by the ranked FindPath schedule, independently of
clock values. A crossing lowers the active MRCA by one occupied rank. -/
inductive Event (N : ℕ)
  | raise (i : Fin N)
  | cross (i : Slot N)
  | settle (i : Fin N)

def stepClock {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) : Clock N :=
  match e with
  | .raise i => fun j => if i ≤ j then max (u j) (v i + ((j.val : ℝ) - i.val)*δ) else u j
  | .cross i => Function.update u i.hi (u i.lo + δ)
  | .settle i => Function.update u i (v i)

def stepCost {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) : ℝ :=
  match e with
  | .raise _ => ∑ j, (stepClock δ e u v j - u j)
  | .cross i => u i.hi - u i.lo
  | .settle i => u i - v i

def crossings {N : ℕ} : List (Event N) → ℕ
  | [] => 0
  | .cross _ :: es => crossings es + 1
  | _ :: es => crossings es

def eventCross {N : ℕ} : Event N → ℝ
  | .cross _ => 1
  | _ => 0

def execute {N : ℕ} (δ : ℝ) : List (Event N) → Clock N → Clock N → Clock N × ℝ
  | [], u, _ => (u,0)
  | e::es, u, v =>
      let tail := execute δ es (stepClock δ e u v) v
      (tail.1, stepCost δ e u v + tail.2)

def value {N : ℕ} (es : List (Event N)) (u v : Clock N) : ℝ :=
  (execute 0 es u v).2

/-- The standard coalescent-chain encoding of an actual ranked tree. Each
partition is the set of extant lineages after a specified number of merges. -/
abbrev Taxa (N : ℕ) := Fin (N+1)
abbrev Lineages (N : ℕ) := Finset (Finset (Taxa N))

def LineagePartition {N : ℕ} (p : Lineages N) : Prop :=
  (∀ A ∈ p, A.Nonempty) ∧
  (∀ A ∈ p, ∀ B ∈ p, A ≠ B → Disjoint A B) ∧
  p.biUnion id = Finset.univ

def Merge {N : ℕ} (p q : Lineages N) : Prop :=
  ∃ A ∈ p, ∃ B ∈ p, A ≠ B ∧ q = insert (A ∪ B) ((p.erase A).erase B)

structure RankedChamber (N : ℕ) where
  chain : Fin (N+1) → Lineages N
  partitions : ∀ i, LineagePartition (chain i)
  first : chain ⟨0,by omega⟩ = Finset.univ.image (fun a : Taxa N => {a})
  last : chain ⟨N,by omega⟩ = {Finset.univ}
  merges : ∀ i : Fin N,
    Merge (chain ⟨i.val,by omega⟩) (chain ⟨i.val+1,by omega⟩)

/-- Consecutive-rank NNI/rank adjacency: the two maximal coalescent chains
differ in precisely one intermediate partition. This is the published chain
description of RNNI, and identifies the actual shared equal-time facet. -/
def ChamberAdj {N : ℕ} (i : Slot N) (c d : RankedChamber N) : Prop :=
  c.chain ≠ d.chain ∧ ∀ k : Fin (N+1), k.val ≠ i.1+1 → c.chain k = d.chain k

end

end TimeTreeLimit

/- Source module: Norms.lean -/
namespace TimeTreeLimit
noncomputable section

theorem l1_nonneg {N : ℕ} (u v : Clock N) : 0 ≤ l1 u v :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem l1_self {N : ℕ} (u : Clock N) : l1 u u = 0 := by simp [l1]

theorem l1_symm {N : ℕ} (u v : Clock N) : l1 u v = l1 v u := by
  unfold l1
  apply Finset.sum_congr rfl
  intro i hi
  exact abs_sub_comm _ _

theorem l1_triangle {N : ℕ} (u v w : Clock N) :
    l1 u w ≤ l1 u v + l1 v w := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_sub_le (u i) (v i) (w i))

theorem l1_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u v : Clock N) :
    l1 (fun i => a*u i) (fun i => a*v i) = a*l1 u v := by
  simp only [l1,← mul_sub,abs_mul,abs_of_nonneg ha,Finset.mul_sum]

theorem l1_translate {N : ℕ} (b : ℝ) (u v : Clock N) :
    l1 (fun i => u i+b) (fun i => v i+b) = l1 u v := by simp [l1]

theorem l2_nonneg {N : ℕ} (u v : Clock N) : 0 ≤ l2 u v := Real.sqrt_nonneg _

theorem l2_self {N : ℕ} (u : Clock N) : l2 u u = 0 := by simp [l2]

theorem l2_symm {N : ℕ} (u v : Clock N) : l2 u v = l2 v u := by
  unfold l2
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem l2_sq {N : ℕ} (u v : Clock N) :
    (l2 u v)^2 = ∑ i, (u i-v i)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem l2_le_l1 {N : ℕ} (u v : Clock N) : l2 u v ≤ l1 u v := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i : Fin N => |u i-v i|)
    (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at h
  have hs := l2_sq u v
  have hn := l1_nonneg u v
  have hp := l2_nonneg u v
  change (∑ i, (u i-v i)^2) ≤ (l1 u v)^2 at h
  nlinarith

theorem l1_le_sqrt_mul_l2 {N : ℕ} (u v : Clock N) :
    l1 u v ≤ Real.sqrt N * l2 u v := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin N => |u i-v i|) (fun _ : Fin N => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs] at hc
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hr := Real.sq_sqrt hn
  have hs := l2_sq u v
  have hprod : (Real.sqrt N * l2 u v)^2 = (N:ℝ)*∑ i, (u i-v i)^2 := by
    rw [mul_pow,hr,hs]
  have hp := mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (l2_nonneg u v)
  have hl := l1_nonneg u v
  change (l1 u v)^2 ≤ (∑ i, (u i-v i)^2)*(N:ℝ) at hc
  nlinarith

theorem l2_triangle {N : ℕ} (u v w : Clock N) :
    l2 u w ≤ l2 u v + l2 v w := by
  let a : Clock N := fun i => u i-v i
  let b : Clock N := fun i => v i-w i
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hs1 := l2_sq u v
  have hs2 := l2_sq v w
  have hs3 := l2_sq u w
  have hp1 := l2_nonneg u v
  have hp2 := l2_nonneg v w
  have hp3 := l2_nonneg u w
  have inner : (∑ i, a i*b i) ≤ l2 u v*l2 v w := by
    have hprod : 0 ≤ l2 u v*l2 v w := mul_nonneg hp1 hp2
    have hsprod : (l2 u v*l2 v w)^2 =
        (∑ i, a i^2)*(∑ i, b i^2) := by
      rw [mul_pow,hs1,hs2]
    nlinarith
  have expand : (∑ i, (u i-w i)^2) =
      (∑ i, a i^2)+(∑ i, b i^2)+2*(∑ i, a i*b i) := by
    calc
      (∑ i, (u i-w i)^2) = ∑ i, (a i^2+b i^2+2*(a i*b i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [a,b]
        ring
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum]
  change (l2 u v)^2 = ∑ i, a i^2 at hs1
  change (l2 v w)^2 = ∑ i, b i^2 at hs2
  nlinarith

/-- Both norm comparisons persist along every genuine chamber walk. -/
theorem walk_cost_comparison {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (w : Walk Adj x y) :
    walkCost l2 w ≤ walkCost l1 w ∧
      walkCost l1 w ≤ Real.sqrt N * walkCost l2 w := by
  induction w with
  | nil c u hu => simp [walkCost]
  | segment c u v hu hv tail ih =>
      have h0 := l2_le_l1 u v
      have h1 := l1_le_sqrt_mul_l2 u v
      simp only [walkCost]
      constructor <;> nlinarith [ih.1,ih.2]
  | facet c d i u hu tie edge tail ih => exact ih

theorem walk_cost_nonneg {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y}
    (norm : Clock N → Clock N → ℝ) (hn : ∀ u v, 0 ≤ norm u v)
    (w : Walk Adj x y) : 0 ≤ walkCost norm w := by
  induction w with
  | nil => simp [walkCost]
  | segment c u v hu hv tail ih => exact add_nonneg (hn u v) ih
  | facet c d i u hu tie edge tail ih => exact ih

/-- The ordered-time projection is nonexpanding for either chamber norm. -/
theorem walk_projection_lower {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ)
    (self : ∀ u, norm u u = 0)
    (triangle : ∀ u v w, norm u w ≤ norm u v+norm v w)
    {x y} (w : Walk Adj x y) : norm x.2 y.2 ≤ walkCost norm w := by
  induction w with
  | nil c u hu => simpa [walkCost] using le_of_eq (self u)
  | @segment c u v hu hv z tail ih =>
      exact le_trans (triangle u v z.2) (add_le_add le_rfl ih)
  | facet c d i u hu tie edge tail ih => exact ih

theorem translated_l1 {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Clock N) :
    l1 u (fun i => u i+a) = (N:ℝ)*a := by
  simp [l1,abs_of_nonneg ha]

theorem translated_l2 {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Clock N) :
    l2 u (fun i => u i+a) = Real.sqrt N*a := by
  have hs := l2_sq u (fun i => u i+a)
  simp only [sub_add_cancel_left,neg_sq,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hr := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hp := l2_nonneg u (fun i => u i+a)
  have hprod := mul_nonneg (Real.sqrt_nonneg (N:ℝ)) ha
  nlinarith

/-- A chamber is isometric for either norm: the globally defined ordered-time
projection excludes shorter detours through other topologies. -/
theorem distance_in_one_chamber {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {u v : Clock N}
    (hu : Cone u) (hv : Cone v)
    (norm : Clock N → Clock N → ℝ)
    (nonneg : ∀ x y, 0 ≤ norm x y) (self : ∀ x, norm x x = 0)
    (triangle : ∀ x y z, norm x z ≤ norm x y+norm y z) :
    distance Adj norm (c,u) (c,v) = norm u v := by
  let direct : Walk Adj (c,u) (c,v) := .segment c u v hu hv (.nil c v hv)
  have hcost : walkCost norm direct = norm u v := by simp [direct,walkCost]
  apply le_antisymm
  · rw [← hcost]
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro r ⟨w,rfl⟩
      exact walk_cost_nonneg norm nonneg w
    · exact ⟨direct,rfl⟩
  · apply le_csInf
    · exact ⟨walkCost norm direct,⟨direct,rfl⟩⟩
    · rintro r ⟨w,rfl⟩
      exact walk_projection_lower norm self triangle w

theorem cone_translate {N : ℕ} {u : Clock N} (hu : Cone u)
    {a : ℝ} (ha : 0 ≤ a) : Cone (fun i => u i+a) := by
  exact ⟨fun i => add_nonneg (hu.1 i) ha,fun i j hij => add_le_add (hu.2 hij) le_rfl⟩

/-- The dimension factor sqrt(N) is attained within every ranked chamber. -/
theorem sharp_dimension_example {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {u : Clock N} (hu : Cone u) :
    distance Adj l1 (c,u) (c,fun i => u i+1) = (N:ℝ) ∧
    distance Adj l2 (c,u) (c,fun i => u i+1) = Real.sqrt N := by
  have hv := cone_translate hu (show (0:ℝ) ≤ 1 by norm_num)
  constructor
  · rw [distance_in_one_chamber c hu hv l1 l1_nonneg l1_self l1_triangle,
      translated_l1 (by norm_num)]
    ring
  · rw [distance_in_one_chamber c hu hv l2 l2_nonneg l2_self l2_triangle,
      translated_l2 (by norm_num)]
    ring

theorem distance_norm_comparison {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y : C × Clock N}
    (paths : Nonempty (Walk Adj x y)) :
    distance Adj l2 x y ≤ distance Adj l1 x y ∧
      distance Adj l1 x y ≤ Real.sqrt N * distance Adj l2 x y := by
  have nonempty (norm : Clock N → Clock N → ℝ) :
      {r | ∃ w : Walk Adj x y, walkCost norm w = r}.Nonempty := by
    rcases paths with ⟨w⟩
    exact ⟨walkCost norm w,⟨w,rfl⟩⟩
  have bdd (norm : Clock N → Clock N → ℝ) (hn : ∀ u v, 0 ≤ norm u v) :
      BddBelow {r | ∃ w : Walk Adj x y, walkCost norm w = r} := by
    refine ⟨0,?_⟩
    rintro r ⟨w,rfl⟩
    exact walk_cost_nonneg norm hn w
  have lewalk (norm : Clock N → Clock N → ℝ) (hn : ∀ u v, 0 ≤ norm u v)
      (w : Walk Adj x y) : distance Adj norm x y ≤ walkCost norm w :=
    csInf_le (bdd norm hn) ⟨w,rfl⟩
  constructor
  · apply le_csInf (nonempty l1)
    rintro r ⟨w,rfl⟩
    exact le_trans (lewalk l2 l2_nonneg w) (walk_cost_comparison w).1
  · have hs : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    have hdiv : distance Adj l1 x y / Real.sqrt N ≤ distance Adj l2 x y := by
      apply le_csInf (nonempty l2)
      rintro r ⟨w,rfl⟩
      apply (div_le_iff₀ hs).mpr
      have h0 := lewalk l1 l1_nonneg w
      have h1 := (walk_cost_comparison w).2
      nlinarith
    have h := (div_le_iff₀ hs).mp hdiv
    nlinarith

theorem root_raise_cone {N : ℕ} {u : Clock (N+1)} (hu : Cone u) :
    Cone (Function.update u (Fin.last N) (u (Fin.last N)+1)) := by
  constructor
  · intro i
    by_cases hi : i = Fin.last N
    · simp only [Function.update_apply,hi,if_pos]
      linarith [hu.1 (Fin.last N)]
    · simpa [Function.update_apply,hi] using hu.1 i
  · intro i j hij
    by_cases hi : i = Fin.last N
    · have hj : j = Fin.last N := le_antisymm (Fin.le_last j) (hi ▸ hij)
      simp [hi,hj]
    · by_cases hj : j = Fin.last N
      · have h := hu.2 (show i ≤ Fin.last N by exact Fin.le_last i)
        simp only [Function.update_apply,hi,if_false,hj,if_pos]
        linarith
      · simpa [Function.update_apply,hi,hj] using hu.2 hij

theorem root_raise_l1 {N : ℕ} (u : Clock (N+1)) :
    l1 u (Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  calc
    _ = ∑ i : Fin (N+1), if i = Fin.last N then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i = Fin.last N <;> simp [Function.update_apply,h]
    _ = 1 := by simp

theorem root_raise_l2 {N : ℕ} (u : Clock (N+1)) :
    l2 u (Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  have hs : (∑ i : Fin (N+1),
      (u i-Function.update u (Fin.last N) (u (Fin.last N)+1) i)^2) = 1 := by
    calc
      _ = ∑ i : Fin (N+1), if i = Fin.last N then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : i = Fin.last N <;> simp [Function.update_apply,h]
      _ = 1 := by simp
  have h := l2_sq u (Function.update u (Fin.last N) (u (Fin.last N)+1))
  rw [hs] at h
  nlinarith [l2_nonneg u (Function.update u (Fin.last N) (u (Fin.last N)+1))]

theorem sharp_single_coordinate {N : ℕ} {C : Type*}
    {Adj : Slot (N+1) → C → C → Prop} (c : C) {u : Clock (N+1)} (hu : Cone u) :
    distance Adj l1 (c,u) (c,Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 ∧
    distance Adj l2 (c,u) (c,Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  constructor
  · rw [distance_in_one_chamber c hu (root_raise_cone hu) l1 l1_nonneg l1_self l1_triangle]
    exact root_raise_l1 u
  · rw [distance_in_one_chamber c hu (root_raise_cone hu) l2 l2_nonneg l2_self l2_triangle]
    exact root_raise_l2 u

/-- In every dimension at least two, the two intrinsic metrics admit no
single scalar conversion, already on one chamber. -/
theorem no_scalar_conversion (N : ℕ) {C : Type*}
    {Adj : Slot (N+2) → C → C → Prop} (c : C) :
    ¬ ∃ a : ℝ, ∀ u v : Clock (N+2), Cone u → Cone v →
      a*distance Adj l1 (c,u) (c,v) = distance Adj l2 (c,u) (c,v) := by
  rintro ⟨a,h⟩
  let u : Clock (N+2) := fun _ => 0
  have hu : Cone u := ⟨by intro i; simp [u],by intro i j hij; simp [u]⟩
  have hs := sharp_single_coordinate (Adj := Adj) c hu
  have he := h u _ hu (root_raise_cone hu)
  rw [hs.1,hs.2] at he
  have ha : a = 1 := by linarith
  have ht := sharp_dimension_example (Adj := Adj) c hu
  have he' := h u (fun i => u i+1) hu (cone_translate hu (by norm_num))
  rw [ht.1,ht.2,ha,one_mul] at he'
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ N+2 by positivity)
  have hn : (0:ℝ) ≤ N := by positivity
  norm_num only [Nat.cast_add,Nat.cast_ofNat] at he'
  nlinarith

end

end TimeTreeLimit

/- Source module: Walks.lean -/
/-! The finite chamber-walk transfer.  Its hypotheses contain only ordinary
integer-grid shortestness and a real limit, not the desired continuous metric
identification.  Metric.lean proves that limit for the clock program. -/
namespace TimeTreeLimit

noncomputable section

theorem quantize_valid {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : IValid (quantize δ u) := by
  constructor
  · intro i
    have hf : 0 ≤ Int.floor (u i / δ) :=
      Int.floor_nonneg.mpr (div_nonneg (hu.1 i) (le_of_lt hδ))
    dsimp [quantize]
    omega
  · intro i j hij
    have hf := Int.floor_mono (div_le_div_of_nonneg_right (hu.2 hij) (le_of_lt hδ))
    dsimp [quantize]
    omega

theorem slack_cone {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {u : IClock N} (hu : IValid u) : Cone (slack δ u) := by
  constructor
  · intro i
    have hr : (i.val : ℝ) + 1 ≤ (u i : ℝ) := by exact_mod_cast hu.1 i
    exact mul_nonneg hδ (by linarith)
  · intro i j hij
    have hr : (u i : ℝ) + (j.val : ℝ) - (i.val : ℝ) ≤ (u j : ℝ) := by
      exact_mod_cast hu.2 i j hij
    exact mul_le_mul_of_nonneg_left (by linarith) hδ

theorem quantize_facet {N : ℕ} {δ : ℝ} {u : Clock N} (i : Slot N)
    (htie : u i.lo = u i.hi) :
    quantize δ u i.hi = quantize δ u i.lo + 1 := by
  simp only [quantize, ← htie]
  simp only [Slot.hi, Slot.lo, Nat.cast_add, Nat.cast_one]
  ring

theorem slack_facet {N : ℕ} (δ : ℝ) {u : IClock N} (i : Slot N)
    (hunit : u i.hi = u i.lo + 1) : slack δ u i.lo = slack δ u i.hi := by
  have hr : (u i.hi : ℝ) = (u i.lo : ℝ) + 1 := by exact_mod_cast hunit
  unfold slack
  rw [hr]
  simp only [Slot.lo, Slot.hi, Nat.cast_add, Nat.cast_one]
  ring

theorem l1_slack {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (u v : IClock N) :
    l1 (slack δ u) (slack δ v) = δ * il1 u v := by
  unfold l1 il1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : slack δ u i - slack δ v i = δ * ((u i : ℝ) - (v i : ℝ)) := by
    unfold slack
    ring
  rw [h, abs_mul, abs_of_nonneg hδ]

theorem roundedSlack_formula {N : ℕ} (δ : ℝ) (u : Clock N) (i : Fin N) :
    roundedSlack δ u i = δ * ((Int.floor (u i / δ) : ℝ) + 1) := by
  simp only [roundedSlack, slack, quantize, Int.cast_add, Int.cast_natCast,
    Int.cast_one]
  ring

theorem roundedSlack_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) (i : Fin N) : |roundedSlack δ u i - u i| ≤ δ := by
  have hf := Int.floor_le (u i / δ)
  have hc := Int.lt_floor_add_one (u i / δ)
  have hlo : (Int.floor (u i / δ) : ℝ) * δ ≤ u i := (le_div_iff₀ hδ).mp hf
  have hhi : u i < ((Int.floor (u i / δ) : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp hc
  rw [roundedSlack_formula]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem roundedSlack_l1_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) : l1 u (roundedSlack δ u) ≤ (N : ℝ) * δ := by
  calc
    _ ≤ ∑ _i : Fin N, δ := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [abs_sub_comm] using roundedSlack_error hδ u i
    _ = _ := by simp

theorem roundedSlack_cone {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : Cone (roundedSlack δ u) :=
  slack_cone (le_of_lt hδ) (quantize_valid hδ hu)

theorem quantize_segment_bound {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u v : Clock N) :
    δ * il1 (quantize δ u) (quantize δ v) ≤ l1 u v + 2 * (N : ℝ) * δ := by
  rw [← l1_slack (le_of_lt hδ)]
  change l1 (roundedSlack δ u) (roundedSlack δ v) ≤ _
  have h1 := l1_triangle (roundedSlack δ u) u (roundedSlack δ v)
  have h2 := l1_triangle u v (roundedSlack δ v)
  have h3 := roundedSlack_l1_error hδ u
  have h4 := roundedSlack_l1_error hδ v
  rw [l1_symm (roundedSlack δ u) u] at h1
  linarith

def liftWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y : C × Clock N} (δ : ℝ) (hδ : 0 < δ) :
    Walk Adj x y → GridWalk Adj (x.1, quantize δ x.2) (y.1, quantize δ y.2)
  | .nil c u hu => .nil c (quantize δ u) (quantize_valid hδ hu)
  | .segment c u v hu hv tail =>
      .segment c (quantize δ u) (quantize δ v) (quantize_valid hδ hu)
        (quantize_valid hδ hv) (liftWalk δ hδ tail)
  | .facet c d i u hu tie edge tail =>
      .facet c d i (quantize δ u) (quantize_valid hδ hu) (quantize_facet i tie)
        edge (liftWalk δ hδ tail)

def projectGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y : C × IClock N} (δ : ℝ) (hδ : 0 ≤ δ) :
    GridWalk Adj x y → Walk Adj (x.1, slack δ x.2) (y.1, slack δ y.2)
  | .nil c u hu => .nil c (slack δ u) (slack_cone hδ hu)
  | .segment c u v hu hv tail =>
      .segment c (slack δ u) (slack δ v) (slack_cone hδ hu)
        (slack_cone hδ hv) (projectGridWalk δ hδ tail)
  | .facet c d i u hu unit edge tail =>
      .facet c d i (slack δ u) (slack_cone hδ hu) (slack_facet δ i unit)
        edge (projectGridWalk δ hδ tail)

def walkError {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : ℝ :=
  2 * (N : ℝ) * (walkSegments w : ℝ) + (walkFacets w : ℝ)

theorem walkError_nonneg {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : 0 ≤ walkError w := by unfold walkError; positivity

theorem liftWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} {δ : ℝ} (hδ : 0 < δ)
    (w : Walk Adj x y) :
    δ * gridCost (liftWalk δ hδ w) ≤ walkCost l1 w + δ * walkError w := by
  induction w with
  | nil c u hu =>
      change δ * 0 ≤ 0 + δ * (2 * (N : ℝ) * (0 : ℕ) + (0 : ℕ))
      simp
  | @segment c u v hu hv z tail ih =>
      have h := quantize_segment_bound hδ u v
      change δ * (il1 (quantize δ u) (quantize δ v) + gridCost (liftWalk δ hδ tail)) ≤
        l1 u v + walkCost l1 tail +
          δ * (2 * (N : ℝ) * ((walkSegments tail + 1 : ℕ) : ℝ) + (walkFacets tail : ℝ))
      unfold walkError at ih
      push_cast
      nlinarith
  | @facet c d i u hu tie edge z tail ih =>
      change δ * (1 + gridCost (liftWalk δ hδ tail)) ≤ walkCost l1 tail +
        δ * (2 * (N : ℝ) * (walkSegments tail : ℝ) + ((walkFacets tail + 1 : ℕ) : ℝ))
      unfold walkError at ih
      push_cast
      nlinarith

theorem projectGridWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} {δ : ℝ} (hδ : 0 ≤ δ)
    (w : GridWalk Adj x y) :
    walkCost l1 (projectGridWalk δ hδ w) ≤ δ * gridCost w := by
  induction w with
  | nil c u hu => simp [projectGridWalk, gridCost, walkCost]
  | @segment c u v hu hv z tail ih =>
      simp only [projectGridWalk, gridCost, walkCost, l1_slack hδ]
      nlinarith
  | @facet c d i u hu unit edge z tail ih =>
      simp only [projectGridWalk, gridCost, walkCost]
      nlinarith

def appendWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y z} : Walk Adj x y → Walk Adj y z → Walk Adj x z
  | .nil _ _ _, q => q
  | .segment c u v hu hv tail, q => .segment c u v hu hv (appendWalk tail q)
  | .facet c d i u hu tie edge tail, q => .facet c d i u hu tie edge (appendWalk tail q)

theorem appendWalk_cost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ) {x y z} (p : Walk Adj x y) (q : Walk Adj y z) :
    walkCost norm (appendWalk p q) = walkCost norm p + walkCost norm q := by
  induction p with
  | nil c u hu => simp [appendWalk, walkCost]
  | @segment c u v hu hv z tail ih => simp [appendWalk, walkCost, ih, add_assoc]
  | @facet c d i u hu tie edge z tail ih => simp [appendWalk, walkCost, ih]

def closeGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {c d : C} {u v : Clock N} (hu : Cone u) (hv : Cone v) (δ : ℝ) (hδ : 0 < δ)
    (q : GridWalk Adj (c, quantize δ u) (d, quantize δ v)) :
    Walk Adj (c,u) (d,v) :=
  .segment c u (roundedSlack δ u) hu (roundedSlack_cone hδ hu)
    (appendWalk (projectGridWalk δ (le_of_lt hδ) q)
      (.segment d (roundedSlack δ v) v (roundedSlack_cone hδ hv) hv (.nil d v hv)))

theorem closeGridWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v : Clock N}
    (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ)
    (q : GridWalk Adj (c, quantize δ u) (d, quantize δ v)) :
    walkCost l1 (closeGridWalk hu hv δ hδ q) ≤ δ * gridCost q + 2 * (N : ℝ) * δ := by
  have hq := projectGridWalk_cost_bound (le_of_lt hδ) q
  have hu' := roundedSlack_l1_error hδ u
  have hv' := roundedSlack_l1_error hδ v
  let p := projectGridWalk δ (le_of_lt hδ) q
  let r : Walk Adj (d, roundedSlack δ v) (d,v) :=
    .segment d (roundedSlack δ v) v (roundedSlack_cone hδ hv) hv (.nil d v hv)
  change l1 u (roundedSlack δ u) + walkCost l1 (appendWalk p r) ≤ _
  rw [appendWalk_cost l1 p r]
  change l1 u (roundedSlack δ u) + (walkCost l1 p + (l1 (roundedSlack δ v) v + 0)) ≤ _
  rw [l1_symm (roundedSlack δ v) v]
  change walkCost l1 p ≤ _ at hq
  linarith

theorem walkCost_l1_nonneg {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : 0 ≤ walkCost l1 w := by
  induction w with
  | nil c u hu => simp [walkCost]
  | @segment c u v hu hv z tail ih => exact add_nonneg (l1_nonneg u v) ih
  | @facet c d i u hu tie edge z tail ih => exact ih

theorem distance_l1_le_walk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : distance Adj l1 x y ≤ walkCost l1 w := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨p, rfl⟩
    exact walkCost_l1_nonneg p
  · exact ⟨w, rfl⟩

def adjustWalkEndpoints {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (w : Walk Adj (c,u') (d,v')) : Walk Adj (c,u) (d,v) :=
  .segment c u u' hu hu'
    (appendWalk w (.segment d v' v hv' hv (.nil d v hv)))

theorem distance_l1_endpoint_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (paths : Nonempty (Walk Adj (c,u') (d,v'))) :
    distance Adj l1 (c,u) (d,v) ≤
      distance Adj l1 (c,u') (d,v') + l1 u u' + l1 v v' := by
  have hb : distance Adj l1 (c,u) (d,v) - l1 u u' - l1 v v' ≤
      distance Adj l1 (c,u') (d,v') := by
    apply le_csInf
    · rcases paths with ⟨w⟩
      exact ⟨walkCost l1 w, ⟨w, rfl⟩⟩
    · rintro r ⟨w, rfl⟩
      have h := distance_l1_le_walk (adjustWalkEndpoints hu hv hu' hv' w)
      simp only [adjustWalkEndpoints, walkCost, appendWalk_cost, add_zero] at h
      rw [l1_symm v' v] at h
      linarith
  linarith

/-- Endpoint perturbations stay in their respective chambers. No assumption
about the minimizing itinerary, or symmetry of the chamber relation, is used. -/
theorem distance_l1_endpoints_lipschitz {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (paths : Nonempty (Walk Adj (c,u) (d,v)))
    (paths' : Nonempty (Walk Adj (c,u') (d,v'))) :
    |distance Adj l1 (c,u) (d,v) - distance Adj l1 (c,u') (d,v')| ≤
      l1 u u' + l1 v v' := by
  have h1 := distance_l1_endpoint_bound hu hv hu' hv' paths'
  have h2 := distance_l1_endpoint_bound hu' hv' hu hv paths
  rw [l1_symm u' u, l1_symm v' v] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact original integer-grid shortestness, stated with a realized path. -/
def GridMinimum {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (x y : C × IClock N) (D : ℝ) : Prop :=
  (∃ q : GridWalk Adj x y, gridCost q = D) ∧
    ∀ q : GridWalk Adj x y, D ≤ gridCost q

theorem le_of_scaled_small_errors {a b K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + K * ε) : a ≤ b := by
  by_contra hn
  have hab : 0 < a - b := by linarith
  have hp : 0 < K + 1 := by linarith
  let ε := (a - b) / (K + 1)
  have he : 0 < ε := div_pos hab hp
  have heq : ε * (K + 1) = a - b := div_mul_cancel₀ _ (ne_of_gt hp)
  have hh := h ε he
  nlinarith

/-- A concrete grid approximation identifies the intrinsic L1 metric.
The limit hypothesis is proved for FindPath's fixed clock program in Metric.lean. -/
theorem distance_eq_grid_limit {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v : Clock N}
    (hu : Cone u) (hv : Cone v) (D : ℝ → ℝ) (L : ℝ)
    (shortest : ∀ δ : ℝ, 0 < δ →
      GridMinimum Adj (c,quantize δ u) (d,quantize δ v) (D δ))
    (limit : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
      0 < δ ∧ δ ≤ ε ∧ |δ * D δ - L| ≤ ε) :
    distance Adj l1 (c,u) (d,v) = L := by
  have lower : ∀ w : Walk Adj (c,u) (d,v), L ≤ walkCost l1 w := by
    intro w
    apply le_of_scaled_small_errors (K := walkError w + 1) (by
      have h := walkError_nonneg w
      linarith)
    intro ε hε
    rcases limit ε hε with ⟨δ, hδ, hδε, herr⟩
    have hg := mul_le_mul_of_nonneg_left ((shortest δ hδ).2 (liftWalk δ hδ w))
      (le_of_lt hδ)
    have hl := liftWalk_cost_bound hδ w
    have he := mul_le_mul_of_nonneg_right hδε (walkError_nonneg w)
    have ha := (abs_le.mp herr).1
    nlinarith
  have upper : distance Adj l1 (c,u) (d,v) ≤ L := by
    apply le_of_scaled_small_errors (K := 2 * (N : ℝ) + 1) (by positivity)
    intro ε hε
    rcases limit ε hε with ⟨δ, hδ, hδε, herr⟩
    rcases (shortest δ hδ).1 with ⟨q, hq⟩
    have hw := distance_l1_le_walk (closeGridWalk hu hv δ hδ q)
    have hc := closeGridWalk_cost_bound hu hv hδ q
    rw [hq] at hc
    have he := mul_le_mul_of_nonneg_left hδε (show 0 ≤ 2 * (N : ℝ) by positivity)
    have ha := (abs_le.mp herr).2
    nlinarith
  apply le_antisymm upper
  apply le_csInf
  · rcases (shortest 1 (by norm_num)).1 with ⟨q, hq⟩
    exact ⟨walkCost l1 (closeGridWalk hu hv 1 (by norm_num) q),
      ⟨closeGridWalk hu hv 1 (by norm_num) q, rfl⟩⟩
  · rintro r ⟨w, rfl⟩
    exact lower w

end

end TimeTreeLimit

/- Source module: Height.lean -/
/-! Clipping paths proves that an optional common root-height ceiling does
not change either intrinsic metric between endpoints below the ceiling. -/
namespace TimeTreeLimit

noncomputable section

def clipClock {N : ℕ} (H : ℝ) (u : Clock N) : Clock N := fun i => min (u i) H

def walkBounded {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) {x y} : Walk Adj x y → Prop
  | .nil _ u _ => ∀ i, u i ≤ H
  | .segment _ u _ _ _ tail => (∀ i, u i ≤ H) ∧ walkBounded H tail
  | .facet _ _ _ u _ _ _ tail => (∀ i, u i ≤ H) ∧ walkBounded H tail

theorem clip_clock_cone {N : ℕ} {H : ℝ} (hH : 0 ≤ H)
    {u : Clock N} (hu : Cone u) : Cone (clipClock H u) := by
  exact ⟨fun i => le_min (hu.1 i) hH,
    fun i j hij => min_le_min (hu.2 hij) le_rfl⟩

theorem clip_clock_fixed {N : ℕ} {H : ℝ} {u : Clock N}
    (hu : ∀ i, u i ≤ H) : clipClock H u = u := by
  funext i
  exact min_eq_left (hu i)

theorem clip_abs_le (H a b : ℝ) : |min a H-min b H| ≤ |a-b| := by
  by_cases ha : a ≤ H
  · by_cases hb : b ≤ H
    · simp [min_eq_left ha,min_eq_left hb]
    · have hb' : H ≤ b := le_of_lt (lt_of_not_ge hb)
      rw [min_eq_left ha,min_eq_right hb',abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
  · have ha' : H ≤ a := le_of_lt (lt_of_not_ge ha)
    by_cases hb : b ≤ H
    · rw [min_eq_right ha',min_eq_left hb,abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · have hb' : H ≤ b := le_of_lt (lt_of_not_ge hb)
      simp [min_eq_right ha',min_eq_right hb',abs_nonneg]

theorem clip_l1_le {N : ℕ} (H : ℝ) (u v : Clock N) :
    l1 (clipClock H u) (clipClock H v) ≤ l1 u v := by
  exact Finset.sum_le_sum (fun i hi => clip_abs_le H (u i) (v i))

theorem clip_l2_le {N : ℕ} (H : ℝ) (u v : Clock N) :
    l2 (clipClock H u) (clipClock H v) ≤ l2 u v := by
  have hs : (∑ i, (clipClock H u i-clipClock H v i)^2) ≤
      ∑ i, (u i-v i)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    have h := clip_abs_le H (u i) (v i)
    have hc := sq_abs (clipClock H u i-clipClock H v i)
    have hd := sq_abs (u i-v i)
    have h0 := abs_nonneg (clipClock H u i-clipClock H v i)
    have h1 := abs_nonneg (u i-v i)
    change |clipClock H u i-clipClock H v i| ≤ |u i-v i| at h
    nlinarith
  have h0 := l2_nonneg (clipClock H u) (clipClock H v)
  have h1 := l2_nonneg u v
  have h2 := l2_sq (clipClock H u) (clipClock H v)
  have h3 := l2_sq u v
  nlinarith

def clipWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) (hH : 0 ≤ H) {x y} :
    Walk Adj x y → Walk Adj (x.1,clipClock H x.2) (y.1,clipClock H y.2)
  | .nil c u hu => .nil c (clipClock H u) (clip_clock_cone hH hu)
  | .segment c u v hu hv tail =>
      .segment c (clipClock H u) (clipClock H v)
        (clip_clock_cone hH hu) (clip_clock_cone hH hv) (clipWalk H hH tail)
  | .facet c d i u hu tie edge tail =>
      .facet c d i (clipClock H u) (clip_clock_cone hH hu)
        (by simp only [clipClock,tie]) edge (clipWalk H hH tail)

theorem clip_walk_bounded {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) (hH : 0 ≤ H) {x y} (w : Walk Adj x y) :
    walkBounded H (clipWalk H hH w) := by
  induction w with
  | nil c u hu => exact fun i => min_le_right _ _
  | segment c u v hu hv tail ih => exact ⟨fun i => min_le_right _ _,ih⟩
  | facet c d i u hu tie edge tail ih => exact ⟨fun i => min_le_right _ _,ih⟩

theorem clip_walk_cost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) (hH : 0 ≤ H) (norm : Clock N → Clock N → ℝ)
    (contract : ∀ u v, norm (clipClock H u) (clipClock H v) ≤ norm u v)
    {x y} (w : Walk Adj x y) :
    walkCost norm (clipWalk H hH w) ≤ walkCost norm w := by
  induction w with
  | nil c u hu => simp [clipWalk,walkCost]
  | segment c u v hu hv tail ih => exact add_le_add (contract u v) ih
  | facet c d i u hu tie edge tail ih => exact ih

/-- Every competitor has an endpoint-preserving bounded competitor no longer
than it. Instantiating norm with l1 or l2 gives height-cap invariance of infima. -/
theorem bounded_competitor {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (H : ℝ) (hH : 0 ≤ H) (norm : Clock N → Clock N → ℝ)
    (contract : ∀ u v, norm (clipClock H u) (clipClock H v) ≤ norm u v)
    {x y : C × Clock N} (hx : ∀ i, x.2 i ≤ H) (hy : ∀ i, y.2 i ≤ H)
    (w : Walk Adj x y) :
    ∃ q : Walk Adj x y, walkBounded H q ∧ walkCost norm q ≤ walkCost norm w := by
  have h : ∃ q : Walk Adj (x.1,clipClock H x.2) (y.1,clipClock H y.2),
      walkBounded H q ∧ walkCost norm q ≤ walkCost norm w :=
    ⟨clipWalk H hH w,clip_walk_bounded H hH w,clip_walk_cost H hH norm contract w⟩
  have ex : (x.1,clipClock H x.2) = x := Prod.ext rfl (clip_clock_fixed hx)
  have ey : (y.1,clipClock H y.2) = y := Prod.ext rfl (clip_clock_fixed hy)
  rwa [ex, ey] at h

end

end TimeTreeLimit

/- Source module: IntegerPaths.lean -/
/-! Exact unit expansion of a same-chamber integer Manhattan segment.
This closes the connection between GridWalk's compact segments and the
ordinary single-event-time moves in DCT. -/
namespace TimeTreeLimit

noncomputable section

def clockSteps {N : ℕ} (u v : IClock N) : ℕ :=
  ∑ i, (u i - v i).natAbs

def UnitClockStep {N : ℕ} (u v : IClock N) : Prop :=
  ∃ i : Fin N,
    v = Function.update u i (u i - 1) ∨ v = Function.update u i (u i + 1)

inductive UnitClockPath {N : ℕ} : IClock N → IClock N → Type
  | nil (u : IClock N) (hu : IValid u) : UnitClockPath u u
  | step (u v : IClock N) (hu : IValid u) (hv : IValid v)
      (move : UnitClockStep u v) {z : IClock N} (tail : UnitClockPath v z) :
      UnitClockPath u z

def unitClockLength {N : ℕ} {u v : IClock N} : UnitClockPath u v → ℕ
  | .nil _ _ => 0
  | .step _ _ _ _ _ tail => unitClockLength tail + 1

theorem clockSteps_cast {N : ℕ} (u v : IClock N) :
    (clockSteps u v : ℝ) = il1 u v := by
  unfold clockSteps il1
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]

theorem lower_leftmost_valid {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (i : Fin N) (hi : v i < u i)
    (left : ∀ j, j < i → u j ≤ v j) :
    IValid (Function.update u i (u i - 1)) := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      have h := hv.1 i
      omega
    · simpa only [Function.update_of_ne hj] using hu.1 j
  · intro a b hab
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp only [Function.update_self]
        omega
      · simp only [Function.update_self, Function.update_of_ne hb]
        have h := hu.2 i b hab
        omega
    · by_cases hb : b = i
      · subst b
        have hai : a < i := lt_of_le_of_ne hab ha
        have hleft := left a hai
        have h := hv.2 a i hab
        simp only [Function.update_of_ne ha, Function.update_self]
        omega
      · simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hu.2 a b hab

theorem raise_rightmost_valid {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (i : Fin N) (hi : u i < v i)
    (right : ∀ j, i < j → v j ≤ u j) :
    IValid (Function.update u i (u i + 1)) := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      have h := hu.1 i
      omega
    · simpa only [Function.update_of_ne hj] using hu.1 j
  · intro a b hab
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp only [Function.update_self]
        omega
      · have hib : i < b := lt_of_le_of_ne hab (Ne.symm hb)
        have hright := right b hib
        have h := hv.2 i b hab
        simp only [Function.update_self, Function.update_of_ne hb]
        omega
    · by_cases hb : b = i
      · subst b
        have h := hu.2 a i hab
        simp only [Function.update_of_ne ha, Function.update_self]
        omega
      · simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hu.2 a b hab

theorem lower_potential {N : ℕ} (u v : IClock N) (i : Fin N) (hi : v i < u i) :
    clockSteps (Function.update u i (u i - 1)) v + 1 = clockSteps u v := by
  have hri : (v i : ℝ) + 1 ≤ (u i : ℝ) := by
    exact_mod_cast (show v i + 1 ≤ u i by omega)
  have each : ∀ j : Fin N,
      |(u j : ℝ) - (v j : ℝ)| =
      |((Function.update u i (u i - 1)) j : ℝ) - (v j : ℝ)| +
        if j = i then 1 else 0 := by
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, Int.cast_sub, Int.cast_one, eq_self, ite_true]
      rw [abs_of_nonneg (by linarith : 0 ≤ (u i : ℝ) - (v i : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ (u i : ℝ) - 1 - (v i : ℝ))]
      ring
    · simp [Function.update_of_ne hj, hj]
  have he : il1 u v = il1 (Function.update u i (u i - 1)) v + 1 := by
    unfold il1
    simp_rw [each]
    rw [Finset.sum_add_distrib]
    simp
  have hc : (clockSteps (Function.update u i (u i - 1)) v : ℝ) + 1 =
      (clockSteps u v : ℝ) := by rw [clockSteps_cast, clockSteps_cast]; exact he.symm
  exact_mod_cast hc

theorem raise_potential {N : ℕ} (u v : IClock N) (i : Fin N) (hi : u i < v i) :
    clockSteps (Function.update u i (u i + 1)) v + 1 = clockSteps u v := by
  have hri : (u i : ℝ) + 1 ≤ (v i : ℝ) := by
    exact_mod_cast (show u i + 1 ≤ v i by omega)
  have each : ∀ j : Fin N,
      |(u j : ℝ) - (v j : ℝ)| =
      |((Function.update u i (u i + 1)) j : ℝ) - (v j : ℝ)| +
        if j = i then 1 else 0 := by
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, Int.cast_add, Int.cast_one, eq_self, ite_true]
      rw [abs_of_nonpos (by linarith : (u i : ℝ) - (v i : ℝ) ≤ 0),
        abs_of_nonpos (by linarith : (u i : ℝ) + 1 - (v i : ℝ) ≤ 0)]
      ring
    · simp [Function.update_of_ne hj, hj]
  have he : il1 u v = il1 (Function.update u i (u i + 1)) v + 1 := by
    unfold il1
    simp_rw [each]
    rw [Finset.sum_add_distrib]
    simp
  have hc : (clockSteps (Function.update u i (u i + 1)) v : ℝ) + 1 =
      (clockSteps u v : ℝ) := by rw [clockSteps_cast, clockSteps_cast]; exact he.symm
  exact_mod_cast hc

/-- One legal greedy step reduces the exact integer Manhattan potential. -/
theorem decreasing_clock_step {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (hne : u ≠ v) :
    ∃ u' : IClock N, IValid u' ∧ UnitClockStep u u' ∧
      clockSteps u' v + 1 = clockSteps u v := by
  classical
  let excess : Finset (Fin N) := Finset.univ.filter fun i => v i < u i
  by_cases ho : excess.Nonempty
  · let i := excess.min' ho
    have him : i ∈ excess := Finset.min'_mem excess ho
    have hi : v i < u i := (Finset.mem_filter.mp him).2
    have hleft : ∀ j, j < i → u j ≤ v j := by
      intro j hji
      by_contra hj
      have hju : v j < u j := lt_of_not_ge hj
      have hjm : j ∈ excess := by simp [excess, hju]
      have hij : i ≤ j := Finset.min'_le excess j hjm
      exact (not_le_of_gt hji) hij
    exact ⟨Function.update u i (u i - 1), lower_leftmost_valid hu hv i hi hleft,
      ⟨i, Or.inl rfl⟩, lower_potential u v i hi⟩
  · let under : Finset (Fin N) := Finset.univ.filter fun i => u i < v i
    have hun : under.Nonempty := by
      by_contra hnone
      apply hne
      funext i
      have hlo : ¬v i < u i := by
        intro hi
        exact ho ⟨i, by simp [excess, hi]⟩
      have hhi : ¬u i < v i := by
        intro hi
        exact hnone ⟨i, by simp [under, hi]⟩
      omega
    let i := under.max' hun
    have him : i ∈ under := Finset.max'_mem under hun
    have hi : u i < v i := (Finset.mem_filter.mp him).2
    have hright : ∀ j, i < j → v j ≤ u j := by
      intro j hij
      by_contra hj
      have hju : u j < v j := lt_of_not_ge hj
      have hjm : j ∈ under := by simp [under, hju]
      have hji : j ≤ i := Finset.le_max' under j hjm
      exact (not_le_of_gt hij) hji
    exact ⟨Function.update u i (u i + 1), raise_rightmost_valid hu hv i hi hright,
      ⟨i, Or.inr rfl⟩, raise_potential u v i hi⟩

/-- Every compact integer segment expands to exactly its Manhattan number of
ordinary unit time changes, staying strictly ordered and positive throughout. -/
theorem integer_manhattan_expansion {N : ℕ} (u v : IClock N)
    (hu : IValid u) (hv : IValid v) :
    ∃ p : UnitClockPath u v, (unitClockLength p : ℝ) = il1 u v := by
  have main : ∀ k : ℕ, ∀ u : IClock N, IValid u → clockSteps u v = k →
      ∃ p : UnitClockPath u v, unitClockLength p = clockSteps u v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro a ha hk
        by_cases heq : a = v
        · subst a
          exact ⟨.nil v hv, by simp [unitClockLength, clockSteps]⟩
        · rcases decreasing_clock_step ha hv heq with ⟨b, hb, hmove, hdrop⟩
          have hlt : clockSteps b v < k := by omega
          rcases ih (clockSteps b v) hlt b hb rfl with ⟨p, hp⟩
          refine ⟨.step a b ha hb hmove p, ?_⟩
          simp only [unitClockLength, hp]
          exact hdrop
  rcases main (clockSteps u v) u hu rfl with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  rw [hp, clockSteps_cast]

end

end TimeTreeLimit

/- Source module: Program.lean -/
namespace TimeTreeLimit
noncomputable section

/-- The elementary algebra behind the rank-slack change of variables. -/
theorem max_translate (a b c : ℝ) : max (a+c) (b+c) = max a b + c := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left hba, max_eq_left (by linarith)]

theorem stair_embed {N : ℕ} (δ : ℝ) (u : IClock N) :
    stair δ (slack δ u) = embed δ u := by
  funext i
  simp only [stair,slack,embed]
  ring

/-- Every actual raise/cross/settle clock operation is conjugated to its
zero-unit version by subtracting the occupied-rank staircase. -/
theorem step_clock_stair {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock δ e (stair δ u) (stair δ v) =
      stair δ (stepClock 0 e u v) := by
  cases e with
  | raise i =>
      funext j
      by_cases hij : i ≤ j
      · simp only [stepClock,stair,if_pos hij,mul_zero,add_zero]
        have h : v i + (i.val:ℝ)*δ + ((j.val:ℝ)-i.val)*δ =
            v i + (j.val:ℝ)*δ := by ring
        rw [h,max_translate]
      · simp [stepClock,stair,hij]
  | cross i =>
      funext j
      by_cases e : j = i.hi
      · subst j
        simp only [stepClock,stair,Function.update_self,add_zero]
        simp only [Slot.lo,Slot.hi]
        push_cast
        ring
      · simp [stepClock,stair,Function.update,e]
  | settle i =>
      funext j
      by_cases e : j = i
      · subst j; simp [stepClock,stair]
      · simp [stepClock,stair,Function.update,e]

/-- Length changes keep their cost; a crossing adds exactly the mesh width. -/
theorem step_cost_stair {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost δ e (stair δ u) (stair δ v) =
      stepCost 0 e u v + δ*eventCross e := by
  cases e with
  | raise i =>
      simp only [stepCost,step_clock_stair,eventCross,mul_zero,add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [stair]
      ring
  | cross i =>
      simp only [stepCost,stair,eventCross,mul_one,Slot.lo,Slot.hi]
      push_cast
      ring
  | settle i => simp [stepCost,stair,eventCross]

/-- Exact full-program identity, including its final clock state. This is an
algebraic theorem for every finite schedule, with no validity assumptions. -/
theorem execute_stair {N : ℕ} (δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute δ es (stair δ u) (stair δ v) =
      (stair δ (execute 0 es u v).1,
        (execute 0 es u v).2 + δ*(crossings es : ℝ)) := by
  induction es generalizing u with
  | nil => simp [execute,crossings]
  | cons e es ih =>
      simp only [execute,step_clock_stair]
      rw [ih,step_cost_stair]
      apply Prod.ext
      · rfl
      · cases e <;> simp only [crossings,eventCross,Nat.cast_add,Nat.cast_one] <;>
          ring

/-- The graph's extra rank charge is exactly the number of ranked crossings. -/
theorem grid_program_decomposition {N : ℕ} (δ : ℝ) (es : List (Event N))
    (u v : IClock N) :
    (execute δ es (embed δ u) (embed δ v)).2 =
      value es (slack δ u) (slack δ v) + δ*(crossings es : ℝ) := by
  rw [← stair_embed δ u,← stair_embed δ v,execute_stair]
  rfl

theorem continuous_step_clock {N : ℕ} (δ : ℝ) (e : Event N) :
    Continuous (fun p : Clock N × Clock N => stepClock δ e p.1 p.2) := by
  apply continuous_pi
  intro j
  cases e with
  | raise i =>
      by_cases h : i ≤ j
      · simp only [stepClock,if_pos h]
        fun_prop
      · simp only [stepClock,if_neg h]
        fun_prop
  | cross i =>
      by_cases h : j = i.hi
      · subst j
        simp only [stepClock,Function.update_self]
        fun_prop
      · simp only [stepClock,Function.update_of_ne h]
        fun_prop
  | settle i =>
      by_cases h : j = i
      · subst j
        simp only [stepClock,Function.update_self]
        fun_prop
      · simp only [stepClock,Function.update_of_ne h]
        fun_prop

theorem continuous_step_cost {N : ℕ} (δ : ℝ) (e : Event N) :
    Continuous (fun p : Clock N × Clock N => stepCost δ e p.1 p.2) := by
  have hs := continuous_step_clock δ e
  cases e with
  | raise i =>
      simp only [stepCost]
      apply continuous_finsetSum
      intro j hj
      exact ((continuous_apply j).comp hs).sub (by fun_prop)
  | cross i => simp only [stepCost]; fun_prop
  | settle i => simp only [stepCost]; fun_prop

/-- The zero-unit value is continuous even at simultaneous-time faces. -/
theorem continuous_execute {N : ℕ} (δ : ℝ) (es : List (Event N)) :
    Continuous (fun p : Clock N × Clock N => execute δ es p.1 p.2) := by
  induction es with
  | nil => simp only [execute]; fun_prop
  | cons e es ih =>
      have ht : Continuous (fun p : Clock N × Clock N =>
          execute δ es (stepClock δ e p.1 p.2) p.2) :=
        ih.comp ((continuous_step_clock δ e).prodMk continuous_snd)
      exact ht.fst.prodMk ((continuous_step_cost δ e).add ht.snd)

theorem continuous_value {N : ℕ} (es : List (Event N)) :
    Continuous (fun p : Clock N × Clock N => value es p.1 p.2) :=
  (continuous_execute 0 es).snd

theorem max_scale {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    max (a*x) (a*y) = a*max x y := by
  by_cases h : x ≤ y
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h ha)]
  · have h' : y ≤ x := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left h',max_eq_left (mul_le_mul_of_nonneg_left h' ha)]

theorem step_clock_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock (a*δ) e (fun j => a*u j) (fun j => a*v j) =
      fun j => a*stepClock δ e u v j := by
  cases e with
  | raise i =>
      funext j
      by_cases h : i ≤ j
      · simp only [stepClock,if_pos h]
        rw [show a*v i + ((j.val:ℝ)-i.val)*(a*δ) =
          a*(v i + ((j.val:ℝ)-i.val)*δ) by ring,max_scale ha]
      · simp [stepClock,h]
  | cross i =>
      funext j
      by_cases h : j = i.hi
      · subst j; simp [stepClock,mul_add]
      · simp [stepClock,Function.update,h]
  | settle i =>
      funext j
      by_cases h : j = i
      · subst j; simp [stepClock]
      · simp [stepClock,Function.update,h]

theorem step_cost_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost (a*δ) e (fun j => a*u j) (fun j => a*v j) =
      a*stepCost δ e u v := by
  cases e with
  | raise i =>
      simp only [stepCost,step_clock_scale ha,mul_sub,Finset.mul_sum]
  | cross i => simp [stepCost,mul_sub]
  | settle i => simp [stepCost,mul_sub]

theorem execute_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute (a*δ) es (fun j => a*u j) (fun j => a*v j) =
      ((fun j => a*(execute δ es u v).1 j), a*(execute δ es u v).2) := by
  induction es generalizing u with
  | nil => simp [execute]
  | cons e es ih =>
      simp only [execute,step_clock_scale ha]
      rw [ih,step_cost_scale ha]
      simp only [mul_add]

theorem value_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (es : List (Event N)) (u v : Clock N) :
    value es (fun j => a*u j) (fun j => a*v j) = a*value es u v := by
  have h := congrArg Prod.snd (execute_scale ha 0 es u v)
  simpa only [value,mul_zero] using h

/-- Adding the same age to all internal nodes changes neither event costs
nor their total, including at degenerate faces. -/
theorem step_clock_translate {N : ℕ} (b δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock δ e (fun j => u j+b) (fun j => v j+b) =
      fun j => stepClock δ e u v j+b := by
  cases e with
  | raise i =>
      funext j
      by_cases h : i ≤ j
      · simp only [stepClock,if_pos h]
        rw [show v i+b+((j.val:ℝ)-i.val)*δ = v i+((j.val:ℝ)-i.val)*δ+b by ring,
          max_translate]
      · simp [stepClock,h]
  | cross i =>
      funext j
      by_cases h : j = i.hi
      · subst j; simp [stepClock]; ring
      · simp [stepClock,Function.update,h]
  | settle i =>
      funext j
      by_cases h : j = i
      · subst j; simp [stepClock]
      · simp [stepClock,Function.update,h]

theorem step_cost_translate {N : ℕ} (b δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost δ e (fun j => u j+b) (fun j => v j+b) = stepCost δ e u v := by
  cases e with
  | raise i =>
      simp only [stepCost,step_clock_translate]
      apply Finset.sum_congr rfl
      intro j hj
      ring
  | cross i => simp [stepCost]
  | settle i => simp [stepCost]

theorem execute_translate {N : ℕ} (b δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute δ es (fun j => u j+b) (fun j => v j+b) =
      ((fun j => (execute δ es u v).1 j+b), (execute δ es u v).2) := by
  induction es generalizing u with
  | nil => simp [execute]
  | cons e es ih =>
      simp only [execute,step_clock_translate]
      rw [ih,step_cost_translate]

theorem value_translate {N : ℕ} (b : ℝ) (es : List (Event N)) (u v : Clock N) :
    value es (fun j => u j+b) (fun j => v j+b) = value es u v := by
  have h := congrArg Prod.snd (execute_translate b 0 es u v)
  exact h

theorem max_close {a b c d ε : ℝ}
    (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) :
    |max a b-max c d| ≤ ε := by
  rcases abs_le.mp ha with ⟨ha0,ha1⟩
  rcases abs_le.mp hb with ⟨hb0,hb1⟩
  have h0 : max a b ≤ max c d+ε := by
    apply max_le
    · have := le_max_left c d; linarith
    · have := le_max_right c d; linarith
  have h1 : max c d ≤ max a b+ε := by
    apply max_le
    · have := le_max_left a b; linarith
    · have := le_max_right a b; linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem difference_close {a b c d ε : ℝ}
    (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) :
    |(a-b)-(c-d)| ≤ 2*ε := by
  rcases abs_le.mp ha with ⟨ha0,ha1⟩
  rcases abs_le.mp hb with ⟨hb0,hb1⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem step_clock_close {N : ℕ} (e : Event N) {u v u' v' : Clock N} {ε : ℝ}
    (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    ∀ i, |stepClock 0 e u v i-stepClock 0 e u' v' i| ≤ ε := by
  intro j
  cases e with
  | raise i =>
      by_cases h : i ≤ j
      · simpa [stepClock,h] using max_close (hu j) (hv i)
      · simpa [stepClock,h] using hu j
  | cross i =>
      by_cases h : j = i.hi
      · subst j; simpa [stepClock] using hu i.lo
      · simpa [stepClock,Function.update,h] using hu j
  | settle i =>
      by_cases h : j = i
      · subst j; simpa [stepClock] using hv i
      · simpa [stepClock,Function.update,h] using hu j

theorem step_cost_close {N : ℕ} (e : Event N) {u v u' v' : Clock N} {ε : ℝ}
    (hε : 0 ≤ ε) (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    |stepCost 0 e u v-stepCost 0 e u' v'| ≤ 2*((N:ℝ)+1)*ε := by
  have hs := step_clock_close e hu hv
  cases e with
  | raise i =>
      simp only [stepCost,← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ j : Fin N, |(stepClock 0 (.raise i) u v j-u j)-
            (stepClock 0 (.raise i) u' v' j-u' j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, 2*ε := Finset.sum_le_sum (fun j _ => difference_close (hs j) (hu j))
        _ ≤ _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; nlinarith
  | cross i =>
      have h := difference_close (hu i.hi) (hu i.lo)
      have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
      change |(u i.hi-u i.lo)-(u' i.hi-u' i.lo)| ≤ _
      nlinarith [mul_nonneg hN hε]
  | settle i =>
      have h := difference_close (hu i) (hv i)
      have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
      change |(u i-v i)-(u' i-v' i)| ≤ _
      nlinarith [mul_nonneg hN hε]

/-- An explicit perturbation bound, valid through every branch and every tie.
It supplies the analytic limit used in the metric-transfer theorem. -/
theorem execute_close {N : ℕ} (es : List (Event N))
    {u v u' v' : Clock N} {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    (∀ i, |(execute 0 es u v).1 i-(execute 0 es u' v').1 i| ≤ ε) ∧
    |(execute 0 es u v).2-(execute 0 es u' v').2| ≤
      2*((N:ℝ)+1)*(es.length:ℝ)*ε := by
  induction es generalizing u u' with
  | nil => simpa [execute] using And.intro hu (show |(0:ℝ)-0| ≤ 0 by norm_num)
  | cons e es ih =>
      have hclock := step_clock_close e hu hv
      have htail := ih hclock
      have hcost := step_cost_close e hε hu hv
      constructor
      · exact htail.1
      · have hadd := abs_add_le
          (stepCost 0 e u v-stepCost 0 e u' v')
          ((execute 0 es (stepClock 0 e u v) v).2-
            (execute 0 es (stepClock 0 e u' v') v').2)
        simp only [execute,List.length_cons,Nat.cast_add,Nat.cast_one]
        have heq : stepCost 0 e u v+(execute 0 es (stepClock 0 e u v) v).2-
            (stepCost 0 e u' v'+(execute 0 es (stepClock 0 e u' v') v').2) =
            (stepCost 0 e u v-stepCost 0 e u' v')+
            ((execute 0 es (stepClock 0 e u v) v).2-
            (execute 0 es (stepClock 0 e u' v') v').2) := by ring
        rw [heq]
        nlinarith [htail.2]

end

end TimeTreeLimit

/- Source module: Metric.lean -/
namespace TimeTreeLimit
noncomputable section

def gridValue {N : ℕ} (es : List (Event N)) (δ : ℝ) (u v : Clock N) : ℝ :=
  (execute 1 es (embed 1 (quantize δ u)) (embed 1 (quantize δ v))).2

theorem scaled_grid_program {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (es : List (Event N)) (u v : IClock N) :
    δ*(execute 1 es (embed 1 u) (embed 1 v)).2 =
      value es (slack δ u) (slack δ v)+δ*(crossings es:ℝ) := by
  calc
    _ = (execute δ es (embed δ u) (embed δ v)).2 := by
      have h := congrArg Prod.snd (execute_scale hδ 1 es (embed 1 u) (embed 1 v))
      have hu : (fun j => δ * embed 1 u j) = embed δ u := by
        funext j
        simp only [embed, one_mul]
      have hv : (fun j => δ * embed 1 v j) = embed δ v := by
        funext j
        simp only [embed, one_mul]
      change (execute (δ * 1) es (fun j => δ * embed 1 u j) (fun j => δ * embed 1 v j)).2 = _ at h
      rw [mul_one, hu, hv] at h
      exact h.symm
    _ = _ := grid_program_decomposition δ es u v

/-- Quantitative convergence follows from proved program perturbation bounds;
no analytic approximation hypothesis is left external. -/
theorem grid_value_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (es : List (Event N)) (u v : Clock N) :
    |δ*gridValue es δ u v-value es u v| ≤
      (2*((N:ℝ)+1)*(es.length:ℝ)+(crossings es:ℝ))*δ := by
  have h := (execute_close es (le_of_lt hδ)
    (fun i => roundedSlack_error hδ u i)
    (fun i => roundedSlack_error hδ v i)).2
  change |value es (roundedSlack δ u) (roundedSlack δ v)-value es u v| ≤ _ at h
  unfold gridValue
  rw [scaled_grid_program (le_of_lt hδ)]
  change |value es (roundedSlack δ u) (roundedSlack δ v)+δ*(crossings es:ℝ)-
      value es u v| ≤ _
  have hadd := abs_add_le
    (value es (roundedSlack δ u) (roundedSlack δ v)-value es u v)
    (δ*(crossings es:ℝ))
  rw [abs_of_nonneg (mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg _))] at hadd
  have heq : value es (roundedSlack δ u) (roundedSlack δ v)+δ*(crossings es:ℝ)-
      value es u v =
      (value es (roundedSlack δ u) (roundedSlack δ v)-value es u v)+δ*(crossings es:ℝ) := by ring
  rw [heq]
  nlinarith

theorem grid_value_small_error {N : ℕ} (es : List (Event N)) (u v : Clock N) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
      0 < δ ∧ δ ≤ ε ∧ |δ*gridValue es δ u v-value es u v| ≤ ε := by
  intro ε hε
  let B : ℝ := 2*((N:ℝ)+1)*(es.length:ℝ)+(crossings es:ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBp : 0 < B+1 := by linarith
  let δ := ε/(B+1)
  have hδ : 0 < δ := div_pos hε hBp
  have heq : δ*(B+1) = ε := div_mul_cancel₀ _ (ne_of_gt hBp)
  have hbδ : 0 ≤ B*δ := mul_nonneg hB (le_of_lt hδ)
  refine ⟨δ,hδ,by nlinarith,?_⟩
  have h := grid_value_error hδ es u v
  change |δ*gridValue es δ u v-value es u v| ≤ B*δ at h
  exact le_trans h (by nlinarith)

/-- Only the published integer FindPath+ shortestness is an external premise.
The continuous L1 metric identification, including tied times, is proved here. -/
theorem distance_eq_value {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance Adj l1 (c,u) (d,v) = value es u v := by
  apply distance_eq_grid_limit hu hv (gridValue es · u v) (value es u v)
  · intro δ hδ
    exact source _ _ (quantize_valid hδ hu) (quantize_valid hδ hv)
  · exact grid_value_small_error es u v

/-- The theorem is instantiated on the actual maximal coalescent-chain
encoding of ranked phylogenetic trees, not only an unnamed graph. -/
theorem ranked_tree_l1_value {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum ChamberAdj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance ChamberAdj l1 (c,u) (d,v) = value es u v :=
  distance_eq_value es source hu hv

/-- Exact rank-slack decomposition for arbitrary discrete inputs. -/
theorem grid_distance_decomposition {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {p q : IClock N} (hp : IValid p) (hq : IValid q) :
    (execute 1 es (embed 1 p) (embed 1 q)).2 =
      distance Adj l1 (c,slack 1 p) (d,slack 1 q)+(crossings es:ℝ) := by
  rw [grid_program_decomposition,
    ← distance_eq_value es source (slack_cone (by norm_num) hp) (slack_cone (by norm_num) hq)]
  simp

def centeredClock {N : ℕ} (δ : ℝ) (u : Clock N) : Clock N :=
  fun i => δ*((Int.floor (u i/δ):ℝ)+1/2)

theorem centered_clock_cone {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : Cone (centeredClock δ u) := by
  constructor
  · intro i
    have hf : (0:ℤ) ≤ Int.floor (u i/δ) :=
      Int.floor_nonneg.mpr (div_nonneg (hu.1 i) (le_of_lt hδ))
    have hr : (0:ℝ) ≤ (Int.floor (u i/δ):ℝ) := by exact_mod_cast hf
    exact mul_nonneg (le_of_lt hδ) (by linarith)
  · intro i j hij
    have hf := Int.floor_mono (div_le_div_of_nonneg_right (hu.2 hij) (le_of_lt hδ))
    have hr : (Int.floor (u i/δ):ℝ) ≤ (Int.floor (u j/δ):ℝ) := by exact_mod_cast hf
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ)

theorem centered_clock_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) (i : Fin N) : |centeredClock δ u i-u i| ≤ δ/2 := by
  have hf := Int.floor_le (u i/δ)
  have hc := Int.lt_floor_add_one (u i/δ)
  have hlo : (Int.floor (u i/δ):ℝ)*δ ≤ u i := (le_div_iff₀ hδ).mp hf
  have hhi : u i < ((Int.floor (u i/δ):ℝ)+1)*δ := (div_lt_iff₀ hδ).mp hc
  unfold centeredClock
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem centered_clock_l1_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) : l1 u (centeredClock δ u) ≤ (N:ℝ)*δ/2 := by
  calc
    _ ≤ ∑ _i : Fin N, δ/2 := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [abs_sub_comm] using centered_clock_error hδ u i
    _ = _ := by simp; ring

theorem rounded_centered {N : ℕ} (δ : ℝ) (u : Clock N) :
    roundedSlack δ u = fun i => centeredClock δ u i+δ/2 := by
  funext i
  rw [roundedSlack_formula]
  simp only [centeredClock]
  ring

/-- Centering the same grid values removes the common translation. -/
theorem corrected_grid_value {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (es : List (Event N)) (u v : Clock N) :
    δ*gridValue es δ u v-δ*(crossings es:ℝ) =
      value es (centeredClock δ u) (centeredClock δ v) := by
  unfold gridValue
  rw [scaled_grid_program hδ]
  change value es (roundedSlack δ u) (roundedSlack δ v)+δ*(crossings es:ℝ)-
    δ*(crossings es:ℝ) = _
  rw [rounded_centered,rounded_centered,value_translate]
  ring

theorem walk_exists_from_source {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    Nonempty (Walk Adj (c,u) (d,v)) := by
  rcases (source _ _ (quantize_valid (by norm_num : (0:ℝ)<1) hu)
    (quantize_valid (by norm_num : (0:ℝ)<1) hv)).1 with ⟨q,hq⟩
  exact ⟨closeGridWalk hu hv 1 (by norm_num) q⟩

/-- The corrected discretization error is at most N*delta. The coefficient N
is sharp; the factor 2 from independent uncentered rounding is unnecessary. -/
theorem corrected_grid_error {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    |δ*gridValue es δ u v-δ*(crossings es:ℝ)-distance Adj l1 (c,u) (d,v)| ≤
      (N:ℝ)*δ := by
  have hcu := centered_clock_cone hδ hu
  have hcv := centered_clock_cone hδ hv
  have h := distance_l1_endpoints_lipschitz hu hv hcu hcv
    (walk_exists_from_source es source hu hv)
    (walk_exists_from_source es source hcu hcv)
  have eu := centered_clock_l1_error hδ u
  have ev := centered_clock_l1_error hδ v
  rw [corrected_grid_value (le_of_lt hδ),
    ← distance_eq_value es source hcu hcv]
  rw [abs_sub_comm]
  linarith

theorem uncorrected_grid_interval {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    ((crossings es:ℝ)-N)*δ ≤ δ*gridValue es δ u v-distance Adj l1 (c,u) (d,v) ∧
    δ*gridValue es δ u v-distance Adj l1 (c,u) (d,v) ≤ ((crossings es:ℝ)+N)*δ := by
  have h := abs_le.mp (corrected_grid_error es source hu hv hδ)
  constructor <;> nlinarith [h.1,h.2]

/-- A computable exact L1 value brackets the original Euclidean metric. -/
theorem euclidean_value_certificate {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    value es u v / Real.sqrt N ≤ distance Adj l2 (c,u) (d,v) ∧
      distance Adj l2 (c,u) (d,v) ≤ value es u v := by
  have h := distance_norm_comparison hN (walk_exists_from_source es source hu hv)
  rw [distance_eq_value es source hu hv] at h
  have hs : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  refine ⟨?_,h.1⟩
  apply (div_le_iff₀ hs).mpr
  nlinarith [h.2]

end

end TimeTreeLimit

/- Source module: UnitGrid.lean -/
/-! Ordinary DCT unit moves and the exact bridge to compact GridWalk paths. -/
namespace TimeTreeLimit

noncomputable section

inductive UnitGridWalk {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop) :
    (C × IClock N) → (C × IClock N) → Type _
  | nil (c : C) (u : IClock N) (hu : IValid u) : UnitGridWalk Adj (c,u) (c,u)
  | time (c : C) (u v : IClock N) (hu : IValid u) (hv : IValid v)
      (move : UnitClockStep u v) {z : C × IClock N}
      (tail : UnitGridWalk Adj (c,v) z) : UnitGridWalk Adj (c,u) z
  | facet (c d : C) (i : Slot N) (u : IClock N) (hu : IValid u)
      (unit : u i.hi = u i.lo + 1) (edge : Adj i c d)
      {z : C × IClock N} (tail : UnitGridWalk Adj (d,u) z) :
      UnitGridWalk Adj (c,u) z

def unitGridCost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : UnitGridWalk Adj x y → ℝ
  | .nil _ _ _ => 0
  | .time _ _ _ _ _ _ tail => 1 + unitGridCost tail
  | .facet _ _ _ _ _ _ _ tail => 1 + unitGridCost tail

def prependClockPath {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {c : C} {u v : IClock N} {z : C × IClock N} :
    UnitClockPath u v → UnitGridWalk Adj (c,v) z → UnitGridWalk Adj (c,u) z
  | .nil _ _, q => q
  | .step a b ha hb move tail, q => .time c a b ha hb move (prependClockPath tail q)

theorem prependClockPath_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c : C} {u v : IClock N} {z : C × IClock N}
    (p : UnitClockPath u v) (q : UnitGridWalk Adj (c,v) z) :
    unitGridCost (prependClockPath p q) = (unitClockLength p : ℝ) + unitGridCost q := by
  induction p with
  | nil a ha => simp [prependClockPath, unitClockLength]
  | @step a b ha hb move v tail ih =>
      change 1 + unitGridCost (prependClockPath tail q) =
        ((unitClockLength tail + 1 : ℕ) : ℝ) + unitGridCost q
      rw [ih, Nat.cast_add, Nat.cast_one]
      ring

def expandGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : GridWalk Adj x y → UnitGridWalk Adj x y
  | .nil c u hu => .nil c u hu
  | .segment c u v hu hv tail =>
      prependClockPath (Classical.choose (integer_manhattan_expansion u v hu hv))
        (expandGridWalk tail)
  | .facet c d i u hu unit edge tail =>
      .facet c d i u hu unit edge (expandGridWalk tail)

theorem expandGridWalk_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (p : GridWalk Adj x y) :
    unitGridCost (expandGridWalk p) = gridCost p := by
  induction p with
  | nil c u hu => rfl
  | @segment c u v hu hv z tail ih =>
      simp only [expandGridWalk, gridCost, prependClockPath_cost, ih,
        Classical.choose_spec (integer_manhattan_expansion u v hu hv)]
  | @facet c d i u hu unit edge z tail ih =>
      change 1 + unitGridCost (expandGridWalk tail) = 1 + gridCost tail
      rw [ih]

theorem unit_clock_step_l1 {N : ℕ} {u v : IClock N} (move : UnitClockStep u v) :
    il1 u v = 1 := by
  classical
  rcases move with ⟨i, heq | heq⟩
  · subst v
    have each : ∀ j : Fin N,
        |(u j : ℝ) - ((Function.update u i (u i - 1)) j : ℝ)| =
          if j = i then 1 else 0 := by
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self, Int.cast_sub, Int.cast_one, if_pos rfl]
        rw [show (u i : ℝ) - ((u i : ℝ) - 1) = 1 by ring]
        norm_num
      · simp [Function.update_of_ne hj, hj]
    unfold il1
    simp_rw [each]
    simp
  · subst v
    have each : ∀ j : Fin N,
        |(u j : ℝ) - ((Function.update u i (u i + 1)) j : ℝ)| =
          if j = i then 1 else 0 := by
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self, Int.cast_add, Int.cast_one, if_pos rfl]
        rw [show (u i : ℝ) - ((u i : ℝ) + 1) = -1 by ring]
        norm_num
      · simp [Function.update_of_ne hj, hj]
    unfold il1
    simp_rw [each]
    simp

def compressUnitGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : UnitGridWalk Adj x y → GridWalk Adj x y
  | .nil c u hu => .nil c u hu
  | .time c u v hu hv _ tail => .segment c u v hu hv (compressUnitGridWalk tail)
  | .facet c d i u hu unit edge tail => .facet c d i u hu unit edge (compressUnitGridWalk tail)

theorem compressUnitGridWalk_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (p : UnitGridWalk Adj x y) :
    gridCost (compressUnitGridWalk p) = unitGridCost p := by
  induction p with
  | nil c u hu => rfl
  | @time c u v hu hv move z tail ih =>
      change il1 u v + gridCost (compressUnitGridWalk tail) = 1 + unitGridCost tail
      rw [unit_clock_step_l1 move, ih]
  | @facet c d i u hu unit edge z tail ih =>
      change 1 + gridCost (compressUnitGridWalk tail) = 1 + unitGridCost tail
      rw [ih]

def UnitGridMinimum {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (x y : C × IClock N) (D : ℝ) : Prop :=
  (∃ q : UnitGridWalk Adj x y, unitGridCost q = D) ∧
    ∀ q : UnitGridWalk Adj x y, D ≤ unitGridCost q

/-- Thus the only shortestness premise in the metric theorem can be the
published statement for literal unit DCT moves, with no extra macro premise. -/
theorem grid_minimum_iff_unit_minimum {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y : C × IClock N} {D : ℝ} :
    GridMinimum Adj x y D ↔ UnitGridMinimum Adj x y D := by
  constructor
  · rintro ⟨⟨p, hp⟩, hmin⟩
    refine ⟨⟨expandGridWalk p, by rw [expandGridWalk_cost, hp]⟩, ?_⟩
    intro q
    simpa only [compressUnitGridWalk_cost] using hmin (compressUnitGridWalk q)
  · rintro ⟨⟨p, hp⟩, hmin⟩
    refine ⟨⟨compressUnitGridWalk p, by rw [compressUnitGridWalk_cost, hp]⟩, ?_⟩
    intro q
    simpa only [expandGridWalk_cost] using hmin (expandGridWalk q)

/-- Full continuous-distance conclusion with original unit-move shortestness
as the sole imported algorithmic premise. -/
theorem distance_eq_value_from_unit {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance Adj l1 (c,u) (d,v) = value es u v := by
  apply distance_eq_value es _ hu hv
  intro p q hp hq
  exact grid_minimum_iff_unit_minimum.mpr (source p q hp hq)

end

end TimeTreeLimit

/- Source module: Quotient.lean -/
/-! Independence of ranked binary refinements at glued zero-time faces. -/
namespace TimeTreeLimit

noncomputable section

theorem chamber_adj_symm {N : ℕ} {i : Slot N} {c d : RankedChamber N}
    (h : ChamberAdj i c d) : ChamberAdj i d c := by
  exact ⟨Ne.symm h.1,fun k hk => (h.2 k hk).symm⟩

def reverseWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (symm : ∀ i c d, Adj i c d → Adj i d c) {x y} :
    Walk Adj x y → Walk Adj y x
  | .nil c u hu => .nil c u hu
  | .segment c u v hu hv tail =>
      appendWalk (reverseWalk symm tail) (.segment c v u hv hu (.nil c u hu))
  | .facet c d i u hu tie edge tail =>
      appendWalk (reverseWalk symm tail)
        (.facet d c i u hu tie (symm i c d edge) (.nil c u hu))

theorem reverseWalk_l1_cost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (symm : ∀ i c d, Adj i c d → Adj i d c) {x y} (w : Walk Adj x y) :
    walkCost l1 (reverseWalk symm w) = walkCost l1 w := by
  induction w with
  | nil c u hu => simp [reverseWalk,walkCost]
  | segment c u v hu hv tail ih =>
      simp only [reverseWalk,appendWalk_cost,walkCost,add_zero,ih]
      rw [l1_symm v u]
      ring
  | facet c d i u hu tie edge tail ih =>
      simp [reverseWalk,appendWalk_cost,walkCost,ih]

theorem distance_l1_prepend_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x z y}
    (pfx : Walk Adj x z) (paths : Nonempty (Walk Adj z y)) :
    distance Adj l1 x y ≤ walkCost l1 pfx + distance Adj l1 z y := by
  have h : distance Adj l1 x y-walkCost l1 pfx ≤ distance Adj l1 z y := by
    apply le_csInf
    · rcases paths with ⟨w⟩
      exact ⟨walkCost l1 w,⟨w,rfl⟩⟩
    · rintro r ⟨w,rfl⟩
      have h := distance_l1_le_walk (appendWalk pfx w)
      rw [appendWalk_cost] at h
      linarith
  linarith

theorem distance_l1_append_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x z y}
    (suffix : Walk Adj z y) (paths : Nonempty (Walk Adj x z)) :
    distance Adj l1 x y ≤ distance Adj l1 x z + walkCost l1 suffix := by
  have h : distance Adj l1 x y-walkCost l1 suffix ≤ distance Adj l1 x z := by
    apply le_csInf
    · rcases paths with ⟨w⟩
      exact ⟨walkCost l1 w,⟨w,rfl⟩⟩
    · rintro r ⟨w,rfl⟩
      have h := distance_l1_le_walk (appendWalk w suffix)
      rw [appendWalk_cost] at h
      linarith
  linarith

/-- Any finite sequence of zero-time face identifications leaves distances
unchanged, at both endpoints. -/
theorem zero_refinement_invariance {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop}
    (symm : ∀ i c d, Adj i c d → Adj i d c) {x x' y y'}
    (px : Walk Adj x x') (py : Walk Adj y y')
    (hx : walkCost l1 px = 0) (hy : walkCost l1 py = 0)
    (paths : Nonempty (Walk Adj x' y')) :
    distance Adj l1 x y = distance Adj l1 x' y' := by
  let rx := reverseWalk symm px
  let ry := reverseWalk symm py
  have hrx : walkCost l1 rx = 0 := by exact (reverseWalk_l1_cost symm px).trans hx
  have hry : walkCost l1 ry = 0 := by exact (reverseWalk_l1_cost symm py).trans hy
  have pxy : Nonempty (Walk Adj x y) := by
    rcases paths with ⟨w⟩
    exact ⟨appendWalk px (appendWalk w ry)⟩
  have px'y : Nonempty (Walk Adj x' y) := by
    rcases paths with ⟨w⟩
    exact ⟨appendWalk w ry⟩
  have pxy' : Nonempty (Walk Adj x y') := by
    rcases pxy with ⟨w⟩
    exact ⟨appendWalk w py⟩
  have h1 := distance_l1_prepend_bound px px'y
  have h2 := distance_l1_append_bound ry paths
  have h3 := distance_l1_prepend_bound rx pxy'
  have h4 := distance_l1_append_bound py pxy
  rw [hx] at h1
  rw [hry] at h2
  rw [hrx] at h3
  rw [hy] at h4
  linarith

end

end TimeTreeLimit

/- Source module: Sharp.lean -/
/-! Explicit sharpness of the centered grid error. No source shortest-path
hypothesis is needed: both endpoints remain in a single ranked chamber. -/
namespace TimeTreeLimit

noncomputable section

def nearSource {N : ℕ} (ε : ℝ) : Clock N := fun i => 2*(i.val:ℝ)+1-ε
def nearTarget {N : ℕ} (ε : ℝ) : Clock N := fun i => 2*(i.val:ℝ)+2+ε

theorem floor_of_bounds {x : ℝ} {k : ℤ}
    (lower : (k:ℝ) ≤ x) (upper : x < (k:ℝ)+1) : Int.floor x = k := by
  have hleR : (Int.floor x:ℝ) < (k:ℝ)+1 := lt_of_le_of_lt (Int.floor_le x) upper
  have hgeR : (k:ℝ) < (Int.floor x:ℝ)+1 := lt_of_le_of_lt lower (Int.lt_floor_add_one x)
  have hle : Int.floor x < k+1 := by exact_mod_cast hleR
  have hge : k < Int.floor x+1 := by exact_mod_cast hgeR
  omega

theorem near_source_cone {N : ℕ} {ε : ℝ} (hε : ε < 1/2) :
    Cone (nearSource (N:=N) ε) := by
  constructor
  · intro i
    have hi : (0:ℝ) ≤ i.val := by positivity
    dsimp [nearSource]
    linarith
  · intro i j hij
    have hi : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
    dsimp [nearSource]
    linarith

theorem near_target_translate {N : ℕ} (ε : ℝ) :
    nearTarget (N:=N) ε = fun i => nearSource ε i+(1+2*ε) := by
  funext i
  dsimp [nearSource,nearTarget]
  ring

theorem near_source_floor {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (i : Fin N) : Int.floor (nearSource ε i) = 2*(i.val:ℤ) := by
  unfold nearSource
  apply floor_of_bounds <;> push_cast <;> linarith

theorem near_target_floor {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (i : Fin N) : Int.floor (nearTarget ε i) = 2*(i.val:ℤ)+2 := by
  unfold nearTarget
  apply floor_of_bounds <;> push_cast <;> linarith

theorem near_centered_translate {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    centeredClock 1 (nearTarget (N:=N) ε) =
      fun i => centeredClock 1 (nearSource ε) i+2 := by
  funext i
  simp only [centeredClock,div_one,one_mul,
    near_source_floor hε hε',near_target_floor hε hε']
  push_cast
  ring

/-- The error approaches N from below as epsilon tends to zero. -/
theorem sharp_rounding_family {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    distance Adj l1 (c,centeredClock 1 (nearSource (N:=N) ε))
      (c,centeredClock 1 (nearTarget ε)) -
    distance Adj l1 (c,nearSource ε) (c,nearTarget ε) = (N:ℝ)*(1-2*ε) := by
  have hu := near_source_cone (N:=N) hε'
  have ha : 0 ≤ 1+2*ε := by linarith
  have hv : Cone (nearTarget (N:=N) ε) := by
    rw [near_target_translate]
    exact cone_translate hu ha
  have hcu := centered_clock_cone (by norm_num : (0:ℝ)<1) hu
  have hcv := centered_clock_cone (by norm_num : (0:ℝ)<1) hv
  rw [distance_in_one_chamber c hcu hcv l1 l1_nonneg l1_self l1_triangle,
    distance_in_one_chamber c hu hv l1 l1_nonneg l1_self l1_triangle,
    near_centered_translate hε hε',translated_l1 (by norm_num : (0:ℝ)≤2),
    near_target_translate,translated_l1 ha]
  ring

/-- No nonnegative coefficient below N uniformly bounds centered rounding. -/
theorem sharp_rounding_coefficient {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {a : ℝ}
    (ha : 0 ≤ a) (haN : a < N) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      a < distance Adj l1 (c,centeredClock 1 (nearSource (N:=N) ε))
        (c,centeredClock 1 (nearTarget ε)) -
      distance Adj l1 (c,nearSource ε) (c,nearTarget ε) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let ε : ℝ := ((N:ℝ)-a)/(4*N)
  have he : 0 < ε := div_pos (sub_pos.mpr haN) (by positivity)
  have he' : ε < 1/2 := by
    apply (div_lt_iff₀ (show (0:ℝ)<4*N by positivity)).mpr
    nlinarith
  have hmul : 4*(N:ℝ)*ε = (N:ℝ)-a := by
    dsimp [ε]
    field_simp [ne_of_gt hn] <;> ring
  refine ⟨ε,he,he',?_⟩
  rw [sharp_rounding_family c he he']
  nlinarith

end

end TimeTreeLimit

/- Source module: Main.lean -/
/-! Headline statements with only the literal published unit-move minimum as
the external source premise. All new metric and approximation steps are proved. -/
namespace TimeTreeLimit

noncomputable section

theorem ranked_l1_from_unit {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum ChamberAdj (c,p) (d,q)
        ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance ChamberAdj l1 (c,u) (d,v) = value es u v :=
  distance_eq_value_from_unit es source hu hv

theorem exact_scaled_decomposition {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum ChamberAdj (c,p) (d,q)
        ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {δ : ℝ} (hδ : 0 ≤ δ) {p q : IClock N} (hp : IValid p) (hq : IValid q) :
    δ*(execute 1 es (embed 1 p) (embed 1 q)).2 =
      distance ChamberAdj l1 (c,slack δ p) (d,slack δ q)+δ*(crossings es:ℝ) := by
  rw [scaled_grid_program hδ,
    ← ranked_l1_from_unit es source (slack_cone hδ hp) (slack_cone hδ hq)]

theorem ranked_corrected_grid_error {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum ChamberAdj (c,p) (d,q)
        ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    |δ*gridValue es δ u v-δ*(crossings es:ℝ)-
      distance ChamberAdj l1 (c,u) (d,v)| ≤ (N:ℝ)*δ := by
  apply corrected_grid_error es _ hu hv hδ
  intro p q hp hq
  exact grid_minimum_iff_unit_minimum.mpr (source p q hp hq)

theorem ranked_euclidean_certificate {N : ℕ} (hN : 0 < N)
    {c d : RankedChamber N} (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum ChamberAdj (c,p) (d,q)
        ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    value es u v / Real.sqrt N ≤ distance ChamberAdj l2 (c,u) (d,v) ∧
      distance ChamberAdj l2 (c,u) (d,v) ≤ value es u v := by
  apply euclidean_value_certificate hN es _ hu hv
  intro p q hp hq
  exact grid_minimum_iff_unit_minimum.mpr (source p q hp hq)

end

end TimeTreeLimit
