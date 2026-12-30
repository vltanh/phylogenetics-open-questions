module

public import OrientedBlocks.InverseDefs
public import OrientedBlocks.Minimal

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {m : ℕ}

theorem insert_law (b : Parameters) (e : Emissions σ) (i : Fin 2) (x : List σ) :
    insertWeight b e i x = privateLaw b i x.length * wordWeight e x := by
  cases x <;> simp [insertWeight,privateLaw,wordWeight]

theorem private_residual (b : Parameters) (e : Emissions σ) :
    privatePair b e = residual e (fun i j => privateLaw b 0 i * privateLaw b 1 j) := by
  funext p
  rw [privatePair,insert_law,insert_law,residual,independentWord]
  ring

theorem private_convolution (b : Parameters) (e : Emissions σ) :
    convolve (firstInsertWeight b e) (secondInsertWeight b e) = privatePair b e := by
  funext p
  unfold convolve
  rw [sum_eq_single_of_mem p.1.length (by simp)]
  · rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [firstInsertWeight,secondInsertWeight,privatePair]
    · intro j hj ne
      have hl : (p.2.take j).length ≠ 0 := by
        rwa [List.length_take_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
      simp only [firstInsertWeight,hl,ite_false,zero_mul]
  · intro i hi ne
    have hlt : i < p.1.length := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) ne
    simp [secondInsertWeight,(Nat.sub_pos_of_lt hlt).ne']

theorem ancestral_split (b : Parameters) (e : Emissions σ) (hd : b.deletion 0 = 0) :
    ancestorWeight b e = residual e (unilateralLaw b) + jointBlock b e := by
  funext p
  obtain ⟨_|_,_|_⟩ := p <;>
    simp [ancestorWeight,residual,unilateralLaw,jointBlock,independentWord,sharedWord,
      wordWeight,hd]

theorem cycle_split (b : Parameters) (e : Emissions σ) (hd : b.deletion 0 = 0)
    (p : WordPair σ) :
    cycleWeight b e p = residual e (cycleLaw b) p +
      convolve (jointBlock b e) (privatePair b e) p := by
  rw [cycleWeight,convolve_assoc,private_convolution,ancestral_split b e hd,
    convolve_left_add,Pi.add_apply,private_residual,convolve_residual]
  rfl

theorem cycle_axis (b : Parameters) (e : Emissions σ) (hd : b.deletion 0 = 0)
    (x : List σ) : cycleWeight b e (x,[]) = cycleLaw b x.length 0 * wordWeight e x := by
  rw [cycle_split b e hd]
  have hj (u : List σ) : jointBlock b e (u,[]) = 0 := by
    cases u <;> simp [jointBlock,hd]
  simp [convolve,hj,residual,independentWord,wordWeight]

theorem joint_slice (b : Parameters) (e : Emissions σ) (hm : ∀ k < m, b.deletion k = 0)
    (u v xs ys : List σ) (hu : u.length = m) (hv : v.length = m)
    (he : xs = [] ∨ ys = []) :
    convolve (jointBlock b e) (privatePair b e) (u++xs,v++ys) =
      b.p 0*b.p 1*b.deletion m*sharedWord e (u,v)*privatePair b e (xs,ys) := by
  let p : WordPair σ := (u++xs,v++ys)
  have hp : p.1.length = m ∨ p.2.length = m := by
    rcases he with rfl|rfl <;> simp [p,hu,hv]
  have hz (i j : ℕ) (hi : i ∈ range (p.1.length+1)) (hj : j ∈ range (p.2.length+1))
      (hne : i ≠ m ∨ j ≠ m) : jointBlock b e (p.1.take i,p.2.take j) = 0 := by
    have ih := Nat.le_of_lt_succ (mem_range.mp hi)
    have jh := Nat.le_of_lt_succ (mem_range.mp hj)
    simp only [jointBlock,List.length_take_of_le ih,List.length_take_of_le jh]
    split
    · rw [hm i (by omega),mul_zero,zero_mul]
    · rfl
  change convolve _ _ p = _
  unfold convolve
  have mi : m ∈ range (p.1.length+1) := by simp [p,hu]
  have mj : m ∈ range (p.2.length+1) := by simp [p,hv]
  rw [sum_eq_single_of_mem m mi]
  · rw [sum_eq_single_of_mem m mj]
    · have et : (u++xs).take m = u := by rw [←hu,List.take_left]
      have ft : (v++ys).take m = v := by rw [←hv,List.take_left]
      have ed : (u++xs).drop m = xs := by rw [←hu,List.drop_left]
      have fd : (v++ys).drop m = ys := by rw [←hv,List.drop_left]
      simp [p,et,ft,ed,fd,jointBlock,hu,hv]
    · intro j hj ne
      rw [hz m j mi hj (.inr ne),zero_mul]
  · intro i hi ne
    refine sum_eq_zero fun j hj => ?_
    rw [hz i j hi hj (.inl ne),zero_mul]
end OrientedBlocks
