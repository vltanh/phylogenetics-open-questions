module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! Stability for signed edge changes on a binary tree. A node is assigned its signed
depth (sum of signed changes on the path from a reference root). For distinct leaves
x,y the path sum is p(x)+p(y)-2*depth(lca(x,y)). -/
@[expose] public section
namespace TripletStability

variable {X : Type*} [DecidableEq X]

inductive Branch (X : Type*)
  | leaf (x : X)
  | fork (height : ℝ) (l r : Branch X)

def leaves : Branch X → Finset X
  | .leaf x => {x}
  | .fork _ l r => leaves l ∪ leaves r

def count : Branch X → ℕ
  | .leaf _ => 1
  | .fork _ l r => count l + count r

def Proper : Branch X → Prop
  | .leaf _ => True
  | .fork _ l r => Proper l ∧ Proper r ∧ Disjoint (leaves l) (leaves r)

omit [DecidableEq X] in
theorem count_positive (t : Branch X) : 0 < count t := by
  induction t <;> simp_all [count]

theorem count_card (t : Branch X) (h : Proper t) : count t = (leaves t).card := by
  induction t with
  | leaf x => simp [leaves,count]
  | fork w l r il ir =>
    exact (congrArg₂ (·+·) (il h.1) (ir h.2.1)).trans (Finset.card_union_of_disjoint h.2.2).symm

/-- Signed path sum in an oriented component. -/
def dist (p : X → ℝ) : Branch X → X → X → ℝ
  | .leaf _, _, _ => 0
  | .fork h l r, x, y =>
    if x ∈ leaves l ∧ y ∈ leaves l then dist p l x y
    else if x ∈ leaves r ∧ y ∈ leaves r then dist p r x y
    else p x + p y - 2*h

theorem dist_symm (p : X → ℝ) (t : Branch X) (x y : X) : dist p t x y = dist p t y x := by
  induction t with
  | leaf z => rfl
  | fork h l r il ir =>
    by_cases a : x ∈ leaves l ∧ y ∈ leaves l
    · simp only [dist,ite_eq_left a,ite_eq_left a.symm,il]
    · by_cases b : x ∈ leaves r ∧ y ∈ leaves r
      · have a' : ¬(y∈leaves l ∧ x∈leaves l) := fun h=>a h.symm
        simp only [dist,ite_eq_right a,ite_eq_right a',ite_eq_left b,ite_eq_left b.symm,ir]
      · have a' : ¬(y∈leaves l ∧ x∈leaves l) := fun h=>a h.symm
        have b' : ¬(y∈leaves r ∧ x∈leaves r) := fun h=>b h.symm
        simp [dist,a,a',b,b',add_comm]

def Covered (U : Finset X) (E : X → X → Prop) : Branch X → Prop
  | .leaf _ => True
  | .fork _ l r =>
    (∃ a ∈ leaves l, ∃ b ∈ leaves r, ∃ z ∈ U, z ∉ leaves l ∪ leaves r ∧
      E a b ∧ E z a ∧ E z b) ∧ Covered U E l ∧ Covered U E r

/-- An ambient distance array restricts to this branch's path sums.
Paths from an external taxon have the same additive offset for all leaves here. -/
structure Context (U : Finset X) (D : X → X → ℝ) (p : X → ℝ) (t : Branch X) : Prop where
  within : ∀ a ∈ leaves t, ∀ b ∈ leaves t, D a b = dist p t a b
  exterior : ∀ z ∈ U, z ∉ leaves t → ∀ a ∈ leaves t, ∀ b ∈ leaves t,
    D z a - D z b = p a - p b

variable {U : Finset X} {D : X → X → ℝ} {p : X → ℝ} {E : X → X → Prop} {ε : ℝ}

private theorem contexts {h : ℝ} {l r : Branch X} (pr : Proper (.fork h l r))
    (c : Context U D p (.fork h l r)) : Context U D p l ∧ Context U D p r := by
  have dis := Finset.disjoint_left.mp pr.2.2
  have left (x) (hx : x∈leaves l) : x ∈ leaves (.fork h l r) := Finset.mem_union_left _ hx
  have right (x) (hx : x∈leaves r) : x ∈ leaves (.fork h l r) := Finset.mem_union_right _ hx
  constructor
  · constructor
    · intro a ha b hb
      simpa [dist,ha,hb] using c.within a (left a ha) b (left b hb)
    · intro z hz zn a ha b hb
      by_cases zr : z∈leaves r
      · simp [c.within z (right z zr) a (left a ha),c.within z (right z zr) b (left b hb),
          dist,zn,dis ha,dis hb]
      · exact c.exterior z hz (by simp [leaves,zn,zr]) a (left a ha) b (left b hb)
  · constructor
    · intro a ha b hb
      simpa [dist,ha,hb,Finset.disjoint_right.mp pr.2.2 ha] using c.within a (right a ha) b (right b hb)
    · intro z hz zn a ha b hb
      by_cases zl : z∈leaves l
      · simp [c.within z (left z zl) a (right a ha),c.within z (left z zl) b (right b hb),dist,
          zn,Finset.disjoint_right.mp pr.2.2 ha,Finset.disjoint_right.mp pr.2.2 hb]
      · exact c.exterior z hz (by simp [leaves,zn,zl]) a (right a ha) b (right b hb)

private theorem cross {h : ℝ} {l r : Branch X} (pr : Proper (.fork h l r))
    (c : Context U D p (.fork h l r)) {x y : X} (hx : x∈leaves l) (hy : y∈leaves r) :
    D x y = p x + p y - 2*h := by
  have dis := Finset.disjoint_left.mp pr.2.2
  simpa [dist,hx,hy,dis hx,Finset.disjoint_right.mp pr.2.2 hy] using
    c.within x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy)

private theorem near {a b : ℝ} (ha : |a| ≤ ε) (hb : |b| ≤ ε) : |a-b| ≤ 2*ε := by
  calc |a-b| ≤ |a|+|b| := abs_sub _ _
       _ ≤ 2*ε := by linarith

private theorem three_steps (a b c d : ℝ) : |a-d| ≤ |a-b|+|b-c|+|c-d| := by
  calc |a-d| ≤ |a-c|+|c-d| := abs_sub_le _ _ _
       _ ≤ _ := by linarith [abs_sub_le a b c]

/-- A component containing k leaves has signed-depth oscillation at most 2(k-1)ε.
Two leaves inside that component have signed path sum at most (2k-3)ε. -/
theorem branch_stability (hε : 0 ≤ ε) (sym : ∀ a b, D a b = D b a)
    (measured : ∀ a b, E a b → |D a b| ≤ ε) (t : Branch X) (pr : Proper t)
    (cover : Covered U E t) (ambient : Context U D p t) :
    (∀ x ∈ leaves t, ∀ y ∈ leaves t, |p x-p y| ≤ (2*(count t : ℝ)-2)*ε) ∧
    (∀ x ∈ leaves t, ∀ y ∈ leaves t, x ≠ y → |D x y| ≤ (2*(count t : ℝ)-3)*ε) := by
  induction t with
  | leaf a => simp [leaves,count]
  | fork h l r il ir =>
    obtain ⟨cl,cr⟩ := contexts pr ambient
    obtain ⟨ol,wl⟩ := il pr.1 cover.2.1 cl
    obtain ⟨orr,wr⟩ := ir pr.2.1 cover.2.2 cr
    obtain ⟨a,ha,b,hb,z,hz,zn,hab,hza,hzb⟩ := cover.1
    have middle : |p a-p b| ≤ 2*ε := by
      rw [← ambient.exterior z hz zn a (Finset.mem_union_left _ ha) b (Finset.mem_union_right _ hb)]
      exact near (measured _ _ hza) (measured _ _ hzb)
    have posL : (0:ℝ) ≤ count l := by positivity
    have posR : (0:ℝ) ≤ count r := by positivity
    have cmp (k : ℝ) : (2*(count l : ℝ)-k)*ε ≤ (2*((count l : ℝ)+count r)-k)*ε ∧
        (2*(count r : ℝ)-k)*ε ≤ (2*((count l : ℝ)+count r)-k)*ε := by
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) hε,mul_le_mul_of_nonneg_right (by linarith) hε⟩
    have osc {x y} (hx : x∈leaves l) (hy : y∈leaves r) :
        |p x-p y| ≤ (2*((count l : ℝ)+count r)-2)*ε := by
      linarith only [three_steps (p x) (p a) (p b) (p y),ol x hx a ha,middle,orr b hb y hy]
    have path {x y} (hx : x∈leaves l) (hy : y∈leaves r) :
        |D x y| ≤ (2*((count l : ℝ)+count r)-3)*ε := by
      have idd : D x y = D a b + (p x-p a) + (p y-p b) := by
        rw [cross pr ambient hx hy,cross pr ambient ha hb]; ring
      calc |D x y| ≤ |D a b| + |p x-p a| + |p y-p b| := by
             rw [idd]; linarith only [abs_add_le (D a b + (p x-p a)) (p y-p b),
               abs_add_le (D a b) (p x-p a)]
           _ ≤ _ := by linarith only [measured a b hab,ol x hx a ha,orr y hy b hb]
    simp only [leaves,Finset.mem_union,count,Nat.cast_add]
    constructor
    · rintro x (hx|hx) y (hy|hy)
      · exact (ol x hx y hy).trans (cmp 2).1
      · exact osc hx hy
      · simpa only [abs_sub_comm (p y) (p x)] using osc hy hx
      · exact (orr x hx y hy).trans (cmp 2).2
    · rintro x (hx|hx) y (hy|hy) ne
      · exact (wl x hx y hy ne).trans (cmp 3).1
      · exact path hx hy
      · rw [sym]; exact path hy hx
      · exact (wr x hx y hy ne).trans (cmp 3).2


/-- Root the unrooted tree on a pendant edge. The artificial root (height 0) has two
children; only the internal forks of the crown require supporting triples. -/
def rooted (o : X) (crown : Branch X) := Branch.fork 0 (.leaf o) crown

theorem fixed_topology_bound (hε : 0 ≤ ε) (o : X) (h : ℝ) (l r : Branch X)
    (p : X → ℝ) (E : X → X → Prop) (pr : Proper (rooted o (.fork h l r)))
    (cover : Covered (leaves (rooted o (.fork h l r))) E (.fork h l r))
    (measured : ∀ a b, E a b → |dist p (rooted o (.fork h l r)) a b| ≤ ε) :
    ∀ x ∈ leaves (rooted o (.fork h l r)), ∀ y ∈ leaves (rooted o (.fork h l r)),
      x ≠ y → |dist p (rooted o (.fork h l r)) x y| ≤
        (2*((leaves (rooted o (.fork h l r))).card : ℝ)-5)*ε := by
  let c := Branch.fork h l r
  let top := rooted o c
  let U := leaves top
  let D := dist p top
  have sym := dist_symm p top
  have rootC : Context U D p top := ⟨fun _ _ _ _=>rfl,fun _ hz no=>False.elim (no hz)⟩
  have crownC : Context U D p c := (contexts pr rootC).2
  have crownP : Proper c := pr.2.1
  have loc := branch_stability hε sym measured c crownP cover crownC
  obtain ⟨lc,rc⟩ := contexts crownP crownC
  have leftO := (branch_stability hε sym measured l crownP.1 cover.2.1 lc).1
  have rightO := (branch_stability hε sym measured r crownP.2.1 cover.2.2 rc).1
  have ol : o ∉ leaves c := Finset.disjoint_left.mp pr.2.2 (Finset.mem_singleton_self o)
  have ou : o ∈ U := Finset.mem_union_left _ (Finset.mem_singleton_self _)
  obtain ⟨a,ha,b,hb,z,hz,zn,_,hza,hzb⟩ := cover.1
  have zo : z=o := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.mem_singleton.mp hz
    · exact False.elim (zn hz)
  subst z
  let K := (2*((1:ℝ)+count l+count r)-5)*ε
  have tailBound (s other : Branch X) (off : o∉leaves s) (cc : Context U D p s)
      (osc : ∀ x ∈ leaves s, ∀ y ∈ leaves s, |p x-p y| ≤ (2*(count s : ℝ)-2)*ε)
      (anchor : X) (anc : anchor∈leaves s) (obs : E o anchor) (x : X) (hx : x∈leaves s) :
      |D o x| ≤ (2*((1:ℝ)+count s+count other)-5)*ε := by
    have eq := cc.exterior o ou off x hx anchor anc
    have w := measured o anchor obs
    change |D o anchor| ≤ ε at w
    have nb : (1:ℝ) ≤ count other := by exact_mod_cast count_positive other
    have bd : |D o x| ≤ (1+(2*(count s : ℝ)-2))*ε := by
      have tri := abs_sub_le (D o x) (D o anchor) 0
      simp only [sub_zero,eq] at tri
      linarith only [tri,osc x hx anchor anc,w]
    exact bd.trans (mul_le_mul_of_nonneg_right (by linarith) hε)
  have out (x : X) (hx : x∈leaves c) : |D o x| ≤ K := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact tailBound l r (fun t=>ol (Finset.mem_union_left _ t)) lc leftO a ha hza x hx
    · convert tailBound r l (fun t=>ol (Finset.mem_union_right _ t)) rc rightO b hb hzb x hx using 1
      dsimp [K]; ring
  have within (x : X) (hx : x∈leaves c) (y : X) (hy : y∈leaves c) (ne : x≠y) :
      |D x y| ≤ K := by
    convert loc.2 x hx y hy ne using 1
    dsimp [K,c,count]; push_cast; ring
  have card : (leaves top).card = 1+count l+count r := by
    rw [← count_card _ pr]; simp [rooted,count,Nat.add_assoc]
  change ∀ x∈U, ∀ y∈U, x≠y → |D x y| ≤ (2*((leaves top).card : ℝ)-5)*ε
  rw [card]; push_cast
  intro x hx y hy ne
  rcases Finset.mem_union.mp hx with hxo | hxc <;> rcases Finset.mem_union.mp hy with hyo | hyc
  · exact False.elim (ne ((Finset.mem_singleton.mp hxo).trans (Finset.mem_singleton.mp hyo).symm))
  · obtain rfl := Finset.mem_singleton.mp hxo
    exact out _ hyc
  · obtain rfl := Finset.mem_singleton.mp hyo
    rw [show D x y=D y x from sym _ _]; exact out _ hxc
  · exact within _ hxc _ hyc ne

/-- Signed edge changes incur no loss of generality for differences of two positive
weightings of the same topology. -/
theorem positive_difference {I : Type*} (w : I → ℝ) :
    ∃ a b : I → ℝ, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ ∀ i, w i = a i-b i := by
  refine ⟨fun i=>1+max (w i) 0,fun i=>1+max (-w i) 0,?_,?_,?_⟩
  · intro i; positivity
  · intro i; positivity
  · intro i; rcases le_total 0 (w i) with hi|hi <;> simp [hi]

end TripletStability
