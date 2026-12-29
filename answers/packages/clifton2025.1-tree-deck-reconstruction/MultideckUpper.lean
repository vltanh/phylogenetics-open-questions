module
public import RootIntervals
public import RootMatching
public import MultideckSampling
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight

theorem same_multi_iff {k:ℕ} {A B:Tree} : SameMulti k A B ↔
    ∀t:Tree,leaves t=k → profile A t=profile B t := by
  simp [SameMulti,profile]

theorem same_swap_left {k A B H} (h:SameMulti k (.node A B) H) : SameMulti k (.node B A) H := by
  rw [same_multi_iff] at h ⊢
  simpa only [profile_combine,combine_comm (profile B) (profile A)] using h

theorem same_swap_right {k A B H} (h:SameMulti k H (.node A B)) : SameMulti k H (.node B A) := by
  rw [same_multi_iff] at h ⊢
  simpa only [profile_combine,combine_comm (profile B) (profile A)] using h

/-- A known root daughter cancels from every multiplicity through order k.
The contribution from two nonempty branches only involves smaller cards. -/
theorem cancel_daughter {n k:ℕ} {A B C D:Tree} (matchA:code A=code C)
    (lh:leaves (.node A B)=n) (rh:leaves (.node C D)=n) (enough:k≤n)
    (obs:SameMulti k (.node A B) (.node C D)) (i:ℕ) (below:i≤k) : SameMulti i B D := by
  have known:=host_invariant matchA
  have equal (t:Tree) (bound:leaves t≤k) : profile B t=profile D t := by
    have get (s:Tree) (le:leaves s≤k) :
        profile (.node A B) s=profile (.node C D) s :=
      same_multi_iff.mp (multi_down (leaves_pos _) le enough lh rh obs) _ rfl
    induction t with
    | leaf=>
      have q:=get .leaf bound
      simp only [profile_node,known,Pi.add_apply,mix,add_zero] at q;omega
    | node x y ix iy=>
      simp only [leaves] at bound
      have px:=leaves_pos x;have py:=leaves_pos y
      have vx:=ix (by omega);have vy:=iy (by omega)
      have q:=get (.node x y) bound
      simp only [profile_node,known,Pi.add_apply,mix,vx,vy] at q;omega
  apply same_multi_iff.mpr;intro t ht;exact equal _ (ht ▸ below)

theorem root_common {n k d:ℕ} {A B C D:Tree} (nd:n=k+d) (budget:3*d+2≤n)
    (high:4≤k) (sz:leaves A+leaves B=n) (sz':leaves C+leaves D=n)
    (h:SameMulti k (.node A B) (.node C D)) : Shares A B C D := by
  have sorted (P Q R S:Tree) (p:leaves P+leaves Q=n) (r:leaves R+leaves S=n)
      (left:leaves P≤leaves Q) (right:leaves R≤leaves S) (s:SameMulti k (.node P Q) (.node R S)) :=
    root_share nd budget high p r left right (root_interval_separated nd budget) (root_majority nd budget) s
  rcases le_total (leaves A) (leaves B) with a|a <;> rcases le_total (leaves C) (leaves D) with b|b
  · exact sorted _ _ _ _ sz sz' a b h
  · have v:=sorted _ _ _ _ sz (by omega : leaves D+leaves C=n) a b (same_swap_right h)
    unfold Shares at *;tauto
  · have v:=sorted _ _ _ _ (by omega : leaves B+leaves A=n) sz' a b (same_swap_left h)
    unfold Shares at *;tauto
  · have v:=sorted _ _ _ _ (by omega : leaves B+leaves A=n) (by omega : leaves D+leaves C=n)
      a b (same_swap_left (same_swap_right h))
    unfold Shares at *;tauto

/-- Sampling k≥4 leaves reconstructs every n-leaf host when 3k≥2n+2. -/
theorem multideck_upper (n k:ℕ) (minK:4≤k) (upto:k≤n) (budget:2*n+2≤3*k) :
    DeterminesMulti n k := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro H T lhs rhs obs
    cases H with
    | leaf=>simp only [leaves] at lhs;omega
    | node A B=>cases T with
      | leaf=>simp only [leaves] at rhs;omega
      | node C D=>
        have use (P Q R S:Tree) (p:leaves (.node P Q)=n) (r:leaves (.node R S)=n)
            (eq:code P=code R) (m:SameMulti k (.node P Q) (.node R S)) :
            code (.node P Q)=code (.node R S) := by
          have pr:=code_size eq
          have qs:leaves Q=leaves S:=by simp only [leaves] at p r;omega
          have same (i) (hi:i≤k):=cancel_daughter eq p r upto m i hi
          have result:code Q=code S:=by
            by_cases small:leaves Q≤k
            · have mult:=(same (leaves Q) small) Q rfl
              apply full_shape _ qs
              exact (positive_iff ..).mp (mult ▸ self_positive Q)
            · have pos:=leaves_pos P
              have lt:leaves Q<n:=by simp only [leaves] at p;omega
              exact ih (leaves Q) lt (by omega) (by omega) Q S rfl qs.symm (same _ le_rfl)
          simp only [code,eq,result]
        have share:=root_common (show n=k+(n-k) by omega) (by omega) minK lhs rhs obs
        rcases share with x|x|x|x
        · exact use A B C D lhs rhs x obs
        · have q:=use A B D C lhs (by change leaves D+leaves C=n;simp only [leaves] at rhs;omega) x (same_swap_right obs)
          simpa only [code,fork_comm (code D) (code C)] using q
        · have q:=use B A C D (by change leaves B+leaves A=n;simp only [leaves] at lhs;omega) rhs x (same_swap_left obs)
          simpa only [code,fork_comm (code B) (code A)] using q
        · have q:=use B A D C (by change leaves B+leaves A=n;simp only [leaves] at lhs;omega)
            (by change leaves D+leaves C=n;simp only [leaves] at rhs;omega) x (same_swap_left (same_swap_right obs))
          simpa only [code,fork_comm (code B) (code A),fork_comm (code D) (code C)] using q

theorem multideck_two_thirds (n:ℕ) (start:4≤n) : DeterminesMulti n ((2*n+4)/3) :=
  multideck_upper _ _ (by omega) (by omega) (by omega)

end TreeReconstruction
