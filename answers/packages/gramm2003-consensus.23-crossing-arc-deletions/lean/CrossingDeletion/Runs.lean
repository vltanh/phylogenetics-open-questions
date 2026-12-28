module
public import CrossingDeletion.Reduction
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {es M N : List Pair} {pss : List (Pair × Choice)} {F : Finset Pair}


def tag (M : List Pair) (i : ℕ) := (M.find? fun p => p.1 == i).map Prod.snd

def width (M : List Pair) (K i : ℕ) := if (tag M i).isSome then K+1 else 1

def pack (K i j : ℕ) := i*(K+1)+j

def src (K x : ℕ) := x / (K+1)

def off (K x : ℕ) := x % (K+1)

def proj (K : ℕ) (p : Pair) : Pair := (src K p.1,src K p.2)

theorem width_pos (M K i) : 0 < width M K i := by unfold width; split <;> omega

theorem width_le (M K i) : width M K i ≤ K+1 := by unfold width; split <;> omega

theorem unroll (K x) : pack K (src K x) (off K x) = x := by
  unfold pack src off
  rw [mul_comm,Nat.div_add_mod]

theorem run_code (i) (h : j < K+1) : src K (pack K i j) = i ∧ off K (pack K i j) = j := by
  unfold pack src off
  rw [mul_comm,Nat.mul_add_div (by omega),Nat.mul_add_mod,Nat.div_eq_of_lt h,
    Nat.mod_eq_of_lt h,add_zero]
  exact ⟨rfl,rfl⟩

theorem earlier_src (h : src K i < src K j) : i < j :=
  lt_of_not_ge fun e => (Nat.not_le.mpr h) (Nat.div_le_div_right e)

theorem zero_src (K i) : src K (pack K i 0) = i := (run_code _ (by omega)).1

theorem expand_mem : i ∈ (expand s M K).pos ↔
    src K i ∈ s.pos ∧ off K i < width M K (src K i) := by
  change i ∈ s.pos.flatMap (fun j => (List.range (width M K j)).map (pack K j)) ↔ _
  constructor
  · intro hi
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have ht := List.mem_range.mp hy
    obtain ⟨a,b⟩ := run_code x (ht.trans_le (width_le ..))
    rw [a,b]
    exact ⟨hx,ht⟩
  rintro ⟨h,e⟩
  exact List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,List.mem_range.mpr e,unroll ..⟩⟩

theorem expand_arc : (expand s M K).arc i j ↔
    tag M (src K i) = none ∧ tag M (src K j) = none ∧ s.arc (src K i) (src K j) := by
  change (tag M (src K i)).isNone = true ∧ (tag M (src K j)).isNone = true ∧
    s.arc (src K i) (src K j) ↔ _
  simp

theorem expand_letter :
    (expand s M K).letter i = (expand t N K).letter j ↔
    (tag M (src K i) = none ∧ tag N (src K j) = none ∧
      s.letter (src K i) = t.letter (src K j)) ∨
      ∃ z, tag M (src K i) = some z ∧ tag N (src K j) = some z := by
  let value (s : Word) (M : List Pair) (x : ℕ) :=
    match tag M x with
    | some z => 2*z+1
    | none => 2*s.letter x
  change value s M (src K i) = value t N (src K j) ↔ _
  unfold value
  cases tag M (src K i) <;> cases tag N (src K j) <;> simp <;> omega

theorem expand_order (hs : Valid s) (M K) : (expand s M K).pos.Pairwise (· < ·) := by
  change (s.pos.flatMap (fun j => (List.range (width M K j)).map (pack K j))).Pairwise _
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun e =>
    Nat.add_lt_add_left e _)),hs.1.imp ?_⟩
  intro i j e x hx y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  apply earlier_src (K := K)
  rw [(run_code i ((List.mem_range.mp ha).trans_le (width_le ..))).1,
    (run_code j ((List.mem_range.mp hb).trans_le (width_le ..))).1]
  exact e

theorem plain (hi : i ∈ (expand s M K).pos) (he : tag M (src K i) = none) :
    i = pack K (src K i) 0 := by
  have h := (expand_mem.mp hi).2
  have eq : off K i = 0 := by simpa [width,he] using h
  exact (eq ▸ unroll K i : pack K (src K i) 0 = i).symm

theorem Valid.expand (hs : Valid s) (M K) : Valid (CrossingDeletion.expand s M K) := by
  refine ⟨expand_order hs M K,fun i j e hi hj => earlier_src
    (hs.2.1 (expand_arc.mp e).2.2 (expand_mem.mp hi).1 (expand_mem.mp hj).1),?_⟩
  intro p hp x hx y hy a b
  have ne (z) (h : (CrossingDeletion.expand s M K).arc p z ∨
      (CrossingDeletion.expand s M K).arc z p) :
      tag M (src K z) = none ∧ (s.arc (src K p) (src K z) ∨ s.arc (src K z) (src K p)) := by
    simp only [expand_arc] at h
    tauto
  obtain ⟨nx,ex⟩ := ne x a
  obtain ⟨ny,ey⟩ := ne y b
  have eq := hs.2.2 _ (expand_mem.mp hp).1 _ (expand_mem.mp hx).1 _ (expand_mem.mp hy).1 ex ey
  exact (plain hx nx).trans ((congrArg (fun u => pack K u 0) eq).trans (plain hy ny).symm)

end CrossingDeletion
