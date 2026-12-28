module
public import QuartetApprox.TreeWordTripleStreamData
@[expose] public section
namespace QuartetApprox.TreeWordProfileData
open TreeWordTripleData (StrictTriple tripleQueries choose_range_triple)

def emission (a b c x y z : Nat) (value : Fin 3) : List Bool :=
  if x=a ∧ y=b ∧ z=c then tagBits value else []
def thirdWords (n a b c x y : Nat) (data : Profile) :=
  (List.range n).flatMap (fun z => if StrictTriple x y z then emission a b c x y z (data [x,y,z]) else [])
def secondWords (n a b c x : Nat) (data : Profile) :=
  (List.range n).flatMap (fun y => thirdWords n a b c x y data)
def allWords (n a b c : Nat) (data : Profile) :=
  (List.range n).flatMap (fun x => secondWords n a b c x data)

theorem allWords_order (n a b c : Nat) (data : Profile) :
    allWords n a b c data=(choose 3 (List.range n)).flatMap
      (fun tri => if tri=[a,b,c] then tagBits (data tri) else []) := by
  rw [choose_range_triple]
  simp only [allWords,secondWords,thirdWords,tripleQueries,List.flatMap_assoc]
  apply List.flatMap_congr
  intro x hx
  apply List.flatMap_congr
  intro y hy
  apply List.flatMap_congr
  intro z hz
  by_cases hs : StrictTriple x y z <;> simp [hs,emission]

theorem flatMap_single {α : Type} [DecidableEq α] (xs : List α) (unique : xs.Nodup)
    (target : α) (member : target∈xs) (word : List Bool) :
    xs.flatMap (fun x => if x=target then word else [])=word := by
  induction xs with
  | nil => simp at member
  | cons x xs ih =>
    have nd := List.nodup_cons.mp unique
    by_cases hx : x=target
    · subst x
      have tail : xs.flatMap (fun y => if y=target then word else [])=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro y hy
        have hne : y≠target := fun h => nd.1 (h ▸ hy)
        exact ite_eq_right hne
      simp only [List.flatMap_cons,ite_true,tail,List.append_nil]
    · have hm : target∈xs := (List.mem_cons.mp member).resolve_left (Ne.symm hx)
      simp only [List.flatMap_cons,ite_eq_right hx,List.nil_append,ih nd.2 hm]

/-- A proper covered target occurs exactly once in the original ordered
query stream, so emitting only its tag retrieves that literal profile entry. -/
theorem allWords_lookup (n a b c : Nat) (data : Profile) (ha : a<n) (hb : b<n) (hc : c<n)
    (strict : StrictTriple a b c) : allWords n a b c data=tagBits (data [a,b,c]) := by
  rw [allWords_order]
  have hf : (fun tri => if tri=[a,b,c] then tagBits (data tri) else [])=
      (fun tri => if tri=[a,b,c] then tagBits (data [a,b,c]) else []) := by
    funext tri
    by_cases he : tri=[a,b,c] <;> simp only [he,ite_true,ite_false]
  rw [hf]
  exact flatMap_single _ (choose_nodup 3 _ List.nodup_range) [a,b,c]
    (TreeWordTripleData.strictTriple_mem_choose n a b c ha hb hc strict) _

end QuartetApprox.TreeWordProfileData
