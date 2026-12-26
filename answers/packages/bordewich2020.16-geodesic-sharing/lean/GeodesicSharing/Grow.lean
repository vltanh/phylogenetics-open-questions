module
public import GeodesicSharing.Common
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {x y v : V} {t r : Hierarchy} {E : Finset Pair} {a : ℝ≥0}

def Grows (D : SplitData) (x v : V) (Y : Finset V) (a b : ℝ≥0) :=
  ∃ S ⊆ skeleton D, mass S ≤ b ∧
    ∀ y ∈ Y, ∃ u, WalkLen S v y u ∧ a + u = hamming D.w x y

theorem Grows.stem {u : V} {Y : Finset V} {a b c : ℝ≥0}
    (p : Grows D x v Y b c) (hu : survives D u) (hv : survives D v)
    (k : a + hamming D.w u v = b) : Grows D x u Y a (c + (b-a)) := by
  obtain ⟨S,s,t,w⟩ := p
  obtain ⟨R,r,g,l⟩ := skeleton_path hu hv
  refine ⟨S ∪ R,union_subset s r,(mass_subadd ..).trans (add_le_add t ?_),?_⟩
  · rw [← k,add_tsub_cancel_left,l]
  intro y h
  obtain ⟨q,p,m⟩ := w _ h
  exact ⟨_,(g.mono subset_union_right).add (p.mono subset_union_left),by rw [← add_assoc,k,m]⟩

theorem grow (hx : x ∈ D.X) (t : Hierarchy) (s : tips t ⊆ D.X) :
    Grows D x (joint D x (tips t)) (tips t) (depth D x t) (below D x t) := by
  induction t with
  | tip y =>
    have m : y ∈ D.X := s (mem_singleton_self _)
    refine ⟨∅,empty_subset _,by simp [below],?_⟩
    rw [tips,joint_single hx m]
    intro z i
    rw [mem_singleton] at i
    subst z
    exact ⟨0,.nil _,by simp only [depth,tips,common_single hx m,hamming,add_zero]⟩
  | join t r it ir =>
    have a : tips t ⊆ tips (.join t r) := subset_union_left
    have b : tips r ⊆ tips (.join t r) := subset_union_right
    have l := joint_alive hx s (tips_nonempty _)
    obtain ⟨L,i,m,u⟩ := (it (a.trans s)).stem l
      (joint_alive hx (a.trans s) (tips_nonempty _)) (joint_path a)
    obtain ⟨R,j,n,v⟩ := (ir (b.trans s)).stem l
      (joint_alive hx (b.trans s) (tips_nonempty _)) (joint_path b)
    refine ⟨L ∪ R,union_subset i j,(mass_subadd ..).trans ((add_le_add m n).trans_eq ?_),?_⟩
    · rw [below];ac_rfl
    intro y h
    rcases mem_union.mp h with p|p
    · obtain ⟨w,k,z⟩ := u y p
      exact ⟨w,k.mono subset_union_left,z⟩
    obtain ⟨w,k,z⟩ := v y p
    exact ⟨w,k.mono subset_union_right,z⟩

def targets (x : V) (E : Finset Pair) := (terminals E).erase x

theorem targets_sub (x : V) (s : E ⊆ pairs D.X) : targets x E ⊆ D.X :=
  (erase_subset ..).trans (terminals_sub s)

theorem targets_nonempty (x : V) (s : E ⊆ pairs D.X) (n : E.Nonempty) :
    (targets x E).Nonempty := by
  obtain ⟨p,m⟩ := n
  by_cases a : p.1 = x
  · exact ⟨_,mem_erase.mpr ⟨fun b => pair_ne (s m) (a.trans b.symm),term2 m⟩⟩
  exact ⟨_,mem_erase.mpr ⟨a,term1 m⟩⟩

theorem hierarchy_upper (hx : x ∈ D.X) (he : E ⊆ pairs D.X) (hs : star x E)
    (eq : tips t = targets x E) :
    hostOpt (skeleton D) (hamming D.w) E ≤ ↑(depth D x t + below D x t) := by
  have s : tips t ⊆ D.X := eq.symm ▸ targets_sub x he
  have d : 0 + hamming D.w x (joint D x (tips t)) = depth D x t := by
    rw [zero_add,hamming,joint_delta];rfl
  obtain ⟨S,i,m,u⟩ := (grow hx t s).stem (terminal_alive hx)
    (joint_alive hx s (tips_nonempty _)) d
  have k {y} (n : y ≠ x) (a : y ∈ terminals E) : WalkLen S x y (hamming D.w x y) := by
    obtain ⟨w,p,g⟩ := u y (eq.symm ▸ mem_erase.mpr ⟨n,a⟩)
    rwa [← g,zero_add]
  have r : realizes (hamming D.w) E S := by
    apply in_host i
    intro p h
    have n := pair_ne (he h)
    rcases hs p h with j|j
    · rw [j] at n ⊢
      exact k n.symm (term2 h)
    rw [j] at n ⊢
    rw [ham_symm]
    exact (k n (term1 h)).rev
  apply (host_le i r).trans
  rw [len_eq,ENNReal.coe_le_coe,add_comm]
  simpa only [tsub_zero] using m

end GeodesicSharing
