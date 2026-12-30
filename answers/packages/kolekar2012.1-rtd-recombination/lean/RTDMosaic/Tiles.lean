module

public import RTDMosaic.TileDefs
public import RTDMosaic.Arbitrary

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

theorem shift_separator (K : ℕ) (hK : 1 ≤ K) :
    List.replicate (K-1) Base.C ++ [Base.C] = List.replicate K Base.C := by
  rw [←List.replicate_succ',Nat.sub_add_cancel hK]

/-- `thm:tiles` Every coded string is a concatenation of fixed flanks and aligned tiles. -/
theorem tile_expansion (K : ℕ) (hK : 1 ≤ K) (x : List Bool) :
    code K x = front K ++ x.flatMap (tile K) ++ back K := by
  let f := fun a => List.replicate a Base.A ++ List.replicate K Base.C
  have step (b : Bool) : tile K b ++ [Base.C] = [Base.C] ++ (runPair K b).flatMap f := by
    rw [tile,List.append_assoc,shift_separator K hK]
    cases b <;> simp [runPair,f]
  have move : x.flatMap (tile K) ++ [Base.C] =
      [Base.C] ++ (x.flatMap (runPair K)).flatMap f := by
    induction x with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons,List.append_assoc,ih,←List.append_assoc,step,
        List.flatMap_cons,List.flatMap_append,List.append_assoc]
  have hm := congrArg (fun t => front K ++ t ++ f K) move
  simp only [front,←List.append_assoc] at hm
  rw [List.append_assoc _ (List.replicate (K-1) Base.C) [Base.C],
      shift_separator K hK] at hm
  simpa only [code,train,back,front,List.flatMap_cons,List.flatMap_append,
    List.flatMap_nil,List.append_nil,f,List.append_assoc] using hm.symm

/-- `thm:tiles` The tile width is independent of the label. -/
theorem tile_length (K : ℕ) (hK : 1 ≤ K) (b : Bool) :
    (tile K b).length = 4*K + 1 := by
  cases b <;> simp [tile] <;> omega

/-- `thm:tiles` The string length depends only on K and the number of tiles. -/
theorem code_length (K : ℕ) (hK : 1 ≤ K) (x : List Bool) :
    (code K x).length = 5*K + x.length * (4*K+1) := by
  have h : (x.flatMap (tile K)).length = x.length * (4*K+1) := by
    induction x with
    | nil => simp
    | cons b bs ih => simp only [List.flatMap_cons,List.length_append,tile_length K hK,
        ih,List.length_cons,Nat.succ_mul]; omega
  rw [tile_expansion K hK x]
  simp [h,front,back]
  omega

theorem equal_bag (K : ℕ) (x y : List Bool) (h : x.length = y.length) :
    (x.flatMap (runPair K)).Perm (y.flatMap (runPair K)) := by
  induction x generalizing y with
  | nil =>
    have hh : y = [] := List.length_eq_zero_iff.mp h.symm
    simp [hh]
  | cons b bs ih =>
    cases y with
    | nil => simp at h
    | cons a as =>
      have hp : (runPair K b).Perm (runPair K a) := by
        cases b <;> cases a
        · rfl
        · exact List.Perm.swap _ _ _
        · exact List.Perm.swap _ _ _
        · rfl
      rw [List.flatMap_cons,List.flatMap_cons]
      exact hp.append (ih as (by simpa using h))

theorem runs_long (K : ℕ) (x : List Bool) :
    ∀ a ∈ K :: (x.flatMap (runPair K) ++ [K]), K ≤ a := by
  simp only [List.mem_cons,List.mem_append,List.mem_flatMap,List.not_mem_nil,or_false]
  rintro a (rfl|⟨b,_,ha⟩|rfl)
  · exact le_rfl
  · cases b <;> simp [runPair] at ha <;> omega
  · exact le_rfl

/-- `thm:tiles` Every label history of a fixed length gives the same global observation. -/
theorem code_profiles (K : ℕ) (x y : List Bool) (h : x.length = y.length) :
    observe K (code K x) = observe K (code K y) := by
  exact short_equal_observe K _ _ (same_data_short_equal K K _ _ le_rfl
    (runs_long K x) (runs_long K y)
    (interior_permutation_data K K _ _ (equal_bag K x y h)))

end RTDMosaic
