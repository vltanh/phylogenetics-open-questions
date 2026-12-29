module
public import Reconstruction
import Mathlib.Tactic

@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight

def combine (F G:Series) := F+G+mix F G
theorem profile_combine (A B:Tree) : profile (.node A B)=combine (profile A) (profile B) := profile_node A B

theorem mix_comm (F G:Series) : mix F G=mix G F := by
  funext t;cases t with
  | leaf=>rfl
  | node a b=>simp only [mix];split_ifs <;> ring

theorem mix_left (F G J:Series) : mix (F+G) J=mix F J+mix G J := by
  funext t;cases t with
  | leaf=>rfl
  | node a b=>simp only [mix,Pi.add_apply];split_ifs <;> ring

theorem mix_right (F G J:Series) : mix F (G+J)=mix F G+mix F J := by
  rw [mix_comm F (G+J),mix_left,mix_comm G F,mix_comm J F]

/-- Vanishing for all card orders strictly below k. -/
def Vanish (k:ℕ) (F:Series) := ∀t:Tree,leaves t<k → F t=0

theorem Vanish.one (F:Series) : Vanish 1 F := fun t ht=>(Nat.not_lt.mpr (leaves_pos t) ht).elim
theorem Vanish.down {k m F} (h:Vanish k F) (hm:m≤k) : Vanish m F :=
  fun t ht=>h t (ht.trans_le hm)
theorem Vanish.sub {k F G} (h:Vanish k F) (g:Vanish k G) : Vanish k (F-G) := by
  intro t ht;simp [h t ht,g t ht]
theorem Vanish.add {k F G} (h:Vanish k F) (g:Vanish k G) : Vanish k (F+G) := by
  intro t ht;simp [h t ht,g t ht]

theorem Vanish.mix {k m F G} (f:Vanish k F) (g:Vanish m G) : Vanish (k+m) (mix F G) := by
  intro t ht;cases t with
  | leaf=>rfl
  | node a b=>
    simp only [leaves] at ht
    rw [TreeReconstruction.mix];split_ifs with eq
    · have same:=code_size eq
      by_cases lk:leaves a<k
      · simp [f a lk]
      · simp [g a (by omega)]
    · have l:F a*G b=0:=by
        by_cases ha:leaves a<k
        · simp [f a ha]
        · simp [g b (by omega)]
      have r:F b*G a=0:=by
        by_cases hb:leaves b<k
        · simp [f b hb]
        · simp [g a (by omega)]
      rw [l,r,add_zero]

/-- Keeping track of the extra degree of cancellation from the empty sample. -/
theorem interchange (x d:Series) :
    combine (combine x x) (combine (x+d) (x+d)) -
    combine (combine x (x+d)) (combine x (x+d)) =
      mix (combine x x) (mix d d) - mix d (mix x d) -
        mix (mix x d) d - mix (mix x d) (mix x d) := by
  simp only [combine,mix_right,mix_comm]
  abel

def splitPair (A B:Tree) : Tree := .node (.node A A) (.node B B)
def mixedPair (A B:Tree) : Tree := .node (.node A B) (.node A B)

theorem profile_interchange (A B:Tree) :
    let x:=profile A
    let d:=profile B-profile A
    profile (splitPair A B)-profile (mixedPair A B) =
      mix (combine x x) (mix d d) - mix d (mix x d) -
        mix (mix x d) d - mix (mix x d) (mix x d) := by
  dsimp only
  have h:=interchange (profile A) (profile B-profile A)
  simp only [splitPair,mixedPair,profile_combine]
  simpa only [add_sub_cancel] using h

theorem lift_vanish {k:ℕ} {A B:Tree} (d:Vanish k (profile B-profile A)) :
    Vanish (2*k+1) (profile (splitPair A B)-profile (mixedPair A B)) := by
  rw [profile_interchange]
  have x:=Vanish.one (profile A)
  have u:=Vanish.one (combine (profile A) (profile A))
  have z:=x.mix d
  apply Vanish.sub
  · apply Vanish.sub
    · apply Vanish.sub
      · exact (u.mix (d.mix d)).down (by omega)
      · exact (d.mix z).down (by omega)
    · exact (z.mix d).down (by omega)
  · exact (z.mix z).down (by omega)

/-- At the first possible degree a specific tree reads the squared difference. -/
theorem next_coefficient {A B p:Tree} (many:2≤leaves p)
    (van:Vanish (leaves p) (profile B-profile A)) :
    let s:Tree:=.node .leaf (.node p p)
    (profile (splitPair A B)-profile (mixedPair A B)) s =
      (combine (profile A) (profile A)) .leaf * ((profile B-profile A) p)^2 := by
  let d:=profile B-profile A
  have tip:d .leaf=0:=van _ (by change 1<leaves p;omega)
  have leafne:code .leaf≠code (.node p p):=(fork_pos ..).ne
  rw [profile_interchange]
  change _=_
  simp [mix,leafne,d,Pi.sub_apply] at tip ⊢
  simp [tip,pow_two]

theorem tip_mult (H:Tree) : multiplicity .leaf H=leaves H := by
  induction H with
  | leaf=>rfl
  | node A B ia ib=>
    change (cards (.node A B)).count 0=_
    simp only [cards,List.count_append,cross_tip,add_zero,leaves]
    exact congrArg₂ Nat.add ia ib

theorem lift_nonzero {A B p:Tree} (many:2≤leaves p)
    (van:Vanish (leaves p) (profile B-profile A))
    (nonzero:(profile B-profile A) p≠0) :
    (profile (splitPair A B)-profile (mixedPair A B)) (.node .leaf (.node p p))≠0 := by
  rw [next_coefficient many van]
  apply mul_ne_zero _ (pow_ne_zero _ nonzero)
  simp only [combine,Pi.add_apply,profile,mix,tip_mult,add_zero]
  have:=leaves_pos A;omega

end TreeReconstruction
