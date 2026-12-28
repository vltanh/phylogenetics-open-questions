module
public import OrderlySplits.Anchors
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

def signAt (A : Finset α) (x : α) : ℝ := if x ∈ A then -1 else 1

def star (x : α) (f : α → ℝ) (u v : α) : ℝ :=
  if u = x then (if v = x then 0 else f v) else (if v = x then f u else 0)

def ray (x : α) (S : Finset α) := star x (signAt S)

omit [Fintype α] in
theorem star_add (x : α) (f g : α → ℝ) : star x f + star x g = star x (f + g) := by
  funext u v
  simp only [star,Pi.add_apply]
  split_ifs <;> simp

omit [Fintype α] in
theorem ray_eq (m : x ∈ S) : ray x S = cut S - cut (S.erase x) := by
  funext u v
  simp only [ray,star,signAt,Pi.sub_apply,cut,mem_erase]
  by_cases h : u = x <;> by_cases k : v = x <;> simp [h,k,m] <;> split_ifs <;> norm_num

theorem Sep.coord (s : Sep F x y S) (a : Anchors F x y) :
    ∃ L : (α → α → ℝ) →ₗ[ℝ] ℝ,
    ∀ ⦃T⦄, Sep F x y T → L (ray x T) = if S = T then 1 else 0 := by
  obtain ⟨L,i,j⟩ := a.ind.coord s.side
  refine ⟨L,?_⟩
  intro T t
  have e : L (cut (T.erase x)) = 0 := by
    by_cases k : (T.erase x).Nonempty
    · apply j (t.project a k)
      apply sep_cut x y
      simp [s.left,s.right,t.right]
    have h : cut (T.erase x) = 0 := by
      funext u v;simp [cut,not_nonempty_iff_eq_empty.mp k]
    rw [h,map_zero]
  rw [ray_eq t.left,map_sub,e,sub_zero]
  split
  next h => rwa [← h]
  next n =>
    apply j t.side
    intro c
    rcases cut_eq_iff.mp c with c|c
    · exact n c
    have := s.left
    rw [c,mem_compl] at this
    exact this t.left

def wing (x : α) (S T : Finset α) := {x} ∪ (S \ T)

def belt (x : α) (S T : Finset α) := {x} ∪ ((S \ T) ∪ (T \ S))

theorem no_wings (a : Anchors F x y) (s : Sep F x y S) (t : Sep F x y T)
    (m : (S \ T).Nonempty) (k : ((S ∩ T).erase x).Nonempty)
    (p : Sep F x y (wing x S T)) (q : Sep F x y (wing x T S)) : False := by
  obtain ⟨L,c⟩ := s.coord a
  have u : ray x S + ray x (wing x T S) = ray x T + ray x (wing x S T) := by
    unfold ray
    rw [star_add,star_add]
    congr 1
    funext z
    have := s.left
    have := t.left
    simp only [Pi.add_apply,signAt,wing,mem_union,mem_sdiff,mem_singleton]
    by_cases e : z = x
    · subst z;simp [*]
    split_ifs <;> first | ring1 | tauto
  obtain ⟨z,h⟩ := m
  obtain ⟨w,l⟩ := k
  have n : S ≠ T := by intro e;rw [e] at h;simp at h
  have i : S ≠ wing x S T := by
    intro e
    have v := (mem_inter.mp (mem_erase.mp l).2).1
    rw [e] at v
    simp only [wing,mem_union,mem_singleton,mem_sdiff,mem_erase,mem_inter] at v l
    tauto
  have d := congrArg L u
  simp only [map_add,c s,c t,c p,c q,ite_true,ite_eq_right n,ite_eq_right i] at d
  split at d <;> norm_num at d

theorem no_cover (a : Anchors F x y) (s : Sep F x y S) (t : Sep F x y T)
    (m : (S \ T).Nonempty) (n : (T \ S).Nonempty) (h : ∀ z, z ∉ S → z ∉ T → z = y)
    (q : Sep F x y (belt x S T)) : False := by
  have p : Sep F x y {x} := ⟨a.tip,by simp,by simp [a.ne.symm]⟩
  have r := (show Sep F y x {y} from ⟨a.endTip,by simp,by simp [a.ne]⟩).flip
  have u : ray x S + ray x T + ray x (belt x S T) =
      ray x {y}ᶜ + ray x {y}ᶜ + ray x {x} := by
    unfold ray
    rw [star_add,star_add,star_add,star_add]
    congr 1
    funext z
    have := h z
    simp only [Pi.add_apply,signAt,belt,mem_union,mem_sdiff,mem_singleton,mem_compl]
    by_cases e : z = x
    · subst z;simp [s.left,t.left,a.ne]
    by_cases f : z = y
    · subst z;simp [s.right,t.right,a.ne.symm]
    split_ifs <;> first | ring1 | tauto
  obtain ⟨z,l⟩ := m
  obtain ⟨w,k⟩ := n
  have v : S ≠ {y}ᶜ := by
    intro e;rw [e] at k
    have := t.right
    simp only [mem_sdiff,mem_compl,mem_singleton] at k;grind
  have i : S ≠ {x} := by
    intro e;rw [e] at l
    have := t.left
    simp only [mem_sdiff,mem_singleton] at l;grind
  obtain ⟨L,c⟩ := s.coord a
  have d := congrArg L u
  simp only [map_add,c s,c t,c r,c q,c p,ite_true,ite_eq_right v,ite_eq_right i] at d
  split_ifs at d <;> norm_num at d

end OrderlySplits
