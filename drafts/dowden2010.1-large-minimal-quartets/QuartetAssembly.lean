import GridTree

/-! A four-component assembly in the oriented split representation. -/
namespace LargeMinimalQuartets.Grid

variable {X Y : Type}

def mix (s : Side X) (t : Side Y) : Side (X ⊕ Y) := Sum.elim s t
def konst (b : Bool) : Side X := fun _ => b

/-- The two halves of the cut attach to opposite ends of the central edge. A local split
extends constantly across the other block, with that constant attained on a whole cut side. -/
inductive assemble (A : Splits X) (B : Splits Y) (u : Side X) (v : Side Y) :
    Splits (X ⊕ Y)
  | center : assemble A B u v (mix u v)
  | centerFlip : assemble A B u v (flip (mix u v))
  | left (s : Side X) (k b : Bool) (mem : A s) (support : ∀ x, u x = b → s x = k) :
      assemble A B u v (mix s (konst k))
  | right (t : Side Y) (k b : Bool) (mem : B t) (support : ∀ y, v y = b → t y = k) :
      assemble A B u v (mix (konst k) t)

private def Crosses (s t : Side X) := ∀ a b : Bool, ∃ x, s x = a ∧ t x = b

private theorem no_cross {A : Splits X} (tree : Compatible A) {s t : Side X}
    (hs : A s) (ht : A t) : ¬Crosses s t := by
  intro cross
  obtain ⟨a,sa,ta⟩ := cross false false
  obtain ⟨b,sb,tb⟩ := cross false true
  obtain ⟨c,sc,tc⟩ := cross true false
  obtain ⟨d,sd,td⟩ := cross true true
  exact tree s hs t ht a b c d (by simp [Separates,sa,sb,sc,sd])
    (by simp [ta,tb]) (by simp [tc,td])

private theorem compatible_of_no_cross {A : Splits X}
    (nc : ∀ s, A s → ∀ t, A t → ¬Crosses s t) : Compatible A := by
  intro s hs t ht a b c d sep ab cd
  apply nc s hs t ht
  intro i j
  obtain ⟨ss,tt,st⟩ := sep
  by_cases h : s a = i
  · by_cases tj : t a = j
    · exact ⟨a,h,tj⟩
    · exact ⟨b,ss ▸ h,by cases h₁ : t a <;> cases h₂ : t b <;> cases j <;> simp_all⟩
  · have sc : s c = i := by cases h₁ : s a <;> cases h₂ : s c <;> cases i <;> simp_all
    by_cases tj : t c = j
    · exact ⟨c,sc,tj⟩
    · exact ⟨d,tt ▸ sc,by cases h₁ : t c <;> cases h₂ : t d <;> cases j <;> simp_all⟩

private theorem constant_on_side {s t : Side X} (h : ¬Crosses s t) :
    ∃ k b, ∀ x, s x = b → t x = k := by
  classical
  obtain ⟨b,hb⟩ := Classical.not_forall.mp h
  obtain ⟨j,hj⟩ := Classical.not_forall.mp hb
  refine ⟨!j,b,fun x hx => ?_⟩
  have ne : t x ≠ j := fun e => hj ⟨x,hx,e⟩
  cases he : t x <;> cases j <;> simp_all

private theorem cross_sym {s t : Side X} (h : Crosses s t) : Crosses t s := by
  intro a b
  obtain ⟨x,hx,hy⟩ := h b a
  exact ⟨x,hy,hx⟩

private theorem cross_unflip {s t : Side X} (h : Crosses (flip s) t) : Crosses s t := by
  intro a b
  obtain ⟨x,hx,hy⟩ := h (!a) b
  exact ⟨x,by simpa [flip] using hx,hy⟩

private theorem cross_swap {s u : Side X} {t v : Side Y}
    (h : Crosses (mix s t) (mix u v)) : Crosses (mix t s) (mix v u) := by
  intro a b
  obtain ⟨x,hx,hy⟩ := h a b
  cases x with
  | inl x => exact ⟨.inr x,hx,hy⟩
  | inr y => exact ⟨.inl y,hx,hy⟩

private theorem center_left {u s : Side X} {v : Side Y} {k b : Bool}
    (support : ∀ x, u x = b → s x = k) :
    ¬Crosses (mix u v) (mix s (konst k)) := by
  intro h
  obtain ⟨z,hz,sz⟩ := h b (!k)
  cases z with
  | inl x =>
    change s x = !k at sz
    rw [support x hz] at sz
    cases k <;> contradiction
  | inr y =>
    change k = !k at sz
    cases k <;> contradiction

private theorem left_right {s : Side X} {t : Side Y} (k l : Bool) :
    ¬Crosses (mix s (konst k)) (mix (konst l) t) := by
  intro h
  obtain ⟨z,hz,sz⟩ := h (!k) (!l)
  cases z with
  | inl x =>
    change l = !l at sz
    cases l <;> contradiction
  | inr y =>
    change k = !k at hz
    cases k <;> contradiction

private theorem left_left {u s t : Side X} {k l b d : Bool}
    (proper : ∀ i, ∃ x, u x = i) (nc : ¬Crosses s t)
    (su : ∀ x, u x = b → s x = k) (tu : ∀ x, u x = d → t x = l) :
    ¬Crosses (mix s (konst k : Side Y)) (mix t (konst l)) := by
  intro h
  by_cases same : b = d
  · subst d
    obtain ⟨x,hx⟩ := proper b
    apply nc
    intro i j
    obtain ⟨z,hz,sz⟩ := h i j
    cases z with
    | inl y => exact ⟨y,hz,sz⟩
    | inr y => exact ⟨x,(su x hx).trans hz,(tu x hx).trans sz⟩
  · obtain ⟨z,hz,sz⟩ := h (!k) (!l)
    cases z with
    | inr y =>
      change k = !k at hz
      cases k <;> contradiction
    | inl x =>
      change s x = !k at hz
      change t x = !l at sz
      by_cases hx : u x = b
      · rw [su x hx] at hz
        cases k <;> contradiction
      · have hd : u x = d := by cases hu : u x <;> cases b <;> cases d <;> simp_all
        rw [tu x hd] at sz
        cases l <;> contradiction

private theorem center_member {A : Splits X} {B : Splits Y} {u : Side X} {v : Side Y}
    {s : Side (X ⊕ Y)} (mem : assemble A B u v s) : ¬Crosses (mix u v) s := by
  cases mem with
  | center =>
    intro h
    obtain ⟨_,e,f⟩ := h false true
    simp_all
  | centerFlip =>
    intro h
    obtain ⟨x,e,f⟩ := h false false
    simp [flip,e] at f
  | left _ _ _ _ support => exact center_left support
  | right _ _ _ _ support => exact fun h => center_left support (cross_swap h)

theorem assemble_compatible {A : Splits X} {B : Splits Y} {u : Side X} {v : Side Y}
    (ca : Compatible A) (cb : Compatible B)
    (pu : ∀ i, ∃ x, u x = i) (pv : ∀ i, ∃ y, v y = i) : Compatible (assemble A B u v) := by
  apply compatible_of_no_cross
  intro s mem t mt
  cases mem with
  | center => exact center_member mt
  | centerFlip => exact fun h => center_member mt (cross_unflip h)
  | left s k b hs su =>
    cases mt with
    | center => exact fun h => center_left su (cross_sym h)
    | centerFlip => exact fun h => center_left su (cross_unflip (cross_sym h))
    | left t l d ht tu => exact left_left pu (no_cross ca hs ht) su tu
    | right t l d ht tu => exact left_right k l
  | right s k b hs su =>
    cases mt with
    | center => exact fun h => center_left su (cross_swap (cross_sym h))
    | centerFlip => exact fun h => center_left su (cross_swap (cross_unflip (cross_sym h)))
    | left t l d ht tu => exact fun h => left_right l k (cross_sym h)
    | right t l d ht tu => exact fun h => left_left pv (no_cross cb hs ht) su tu (cross_swap h)

private theorem flip_mix (s : Side X) (t : Side Y) :
    flip (mix s t) = mix (flip s) (flip t) := by
  funext z
  cases z <;> rfl

private theorem flip_flip (s : Side X) : flip (flip s) = s := by
  funext x
  simp [flip]

private theorem isTree_konst [DecidableEq X] {A : Splits X} (ha : IsTree A) (k : Bool) :
    A (konst k) := by
  cases k with
  | false => exact ha.empty
  | true => exact ha.flip _ ha.empty

theorem assemble_tree [DecidableEq X] [DecidableEq Y] {A : Splits X} {B : Splits Y}
    {u : Side X} {v : Side Y} (ha : IsTree A) (hb : IsTree B)
    (pu : ∀ i, ∃ x, u x = i) (pv : ∀ i, ∃ y, v y = i) : IsTree (assemble A B u v) where
  compatible := assemble_compatible ha.compatible hb.compatible pu pv
  flip := by
    intro s mem
    cases mem with
    | center => exact .centerFlip
    | centerFlip => rw [flip_flip]; exact .center
    | left s k b hs support =>
      rw [flip_mix]
      exact .left (flip s) (!k) b (ha.flip _ hs) (fun x hx => congrArg (!·) (support x hx))
    | right t k b ht support =>
      rw [flip_mix]
      exact .right (flip t) (!k) b (hb.flip _ ht) (fun y hy => congrArg (!·) (support y hy))
  empty := by
    have h : (fun _ : X ⊕ Y => false) = mix (konst false) (konst false) := by
      funext z
      cases z <;> rfl
    rw [h]
    exact .left (konst false) false false ha.empty (fun _ _ => rfl)
  single := by
    intro z
    cases z with
    | inl x =>
      have h : singleton (.inl x : X ⊕ Y) = mix (singleton x) (konst false) := by
        funext z
        cases z <;> simp [singleton,mix,konst]
      rw [h]
      apply assemble.left (singleton x) false (!(u x)) (ha.single x)
      intro y hy
      have ne : y ≠ x := by
        rintro rfl
        cases hu : u y <;> simp [hu] at hy
      simp [singleton,ne]
    | inr y =>
      have h : singleton (.inr y : X ⊕ Y) = mix (konst false) (singleton y) := by
        funext z
        cases z <;> simp [singleton,mix,konst]
      rw [h]
      apply assemble.right (singleton y) false (!(v y)) (hb.single y)
      intro x hx
      have ne : x ≠ y := by
        rintro rfl
        cases hv : v x <;> simp [hv] at hx
      simp [singleton,ne]

theorem assemble_pull_left [DecidableEq X] {A : Splits X} {B : Splits Y} {u : Side X} {v : Side Y}
    (ha : IsTree A) (hu : A u) : pull Sum.inl (assemble A B u v) = A := by
  funext s
  apply propext
  constructor
  · rintro ⟨t,mt,eq⟩
    cases mt with
    | center => exact funext eq ▸ hu
    | centerFlip => exact funext eq ▸ ha.flip _ hu
    | left _ _ _ hs _ => exact funext eq ▸ hs
    | right _ k _ _ _ => exact funext eq ▸ isTree_konst ha k
  · intro hs
    obtain ⟨k,b,support⟩ := constant_on_side (no_cross ha.compatible hu hs)
    exact ⟨_,.left s k b hs support,fun _ => rfl⟩

theorem assemble_pull_right [DecidableEq Y] {A : Splits X} {B : Splits Y} {u : Side X} {v : Side Y}
    (hb : IsTree B) (hv : B v) : pull Sum.inr (assemble A B u v) = B := by
  funext s
  apply propext
  constructor
  · rintro ⟨t,mt,eq⟩
    cases mt with
    | center => exact funext eq ▸ hv
    | centerFlip => exact funext eq ▸ hb.flip _ hv
    | left _ k _ _ _ => exact funext eq ▸ isTree_konst hb k
    | right _ _ _ ht _ => exact funext eq ▸ ht
  · intro ht
    obtain ⟨k,b,support⟩ := constant_on_side (no_cross hb.compatible hv ht)
    exact ⟨_,.right s k b ht support,fun _ => rfl⟩

theorem assemble_cell {A : Splits X} {B : Splits Y} {u : Side X} {v : Side Y}
    (hu : A u) (hv : B v) {x x' : X} {y y' : Y} (h : u x = u x' ∨ v y = v y') :
    Displays (assemble A B u v) (.inl x) (.inl x') (.inr y) (.inr y') := by
  cases h with
  | inl h =>
    refine ⟨_,.left u (!(u x)) (!(u x)) hu (fun _ h => h),?_⟩
    change u x = u x' ∧ (!(u x)) = (!(u x)) ∧ u x ≠ !(u x)
    exact ⟨h,rfl,by cases u x <;> decide⟩
  | inr h =>
    refine ⟨_,.right v (!(v y)) (!(v y)) hv (fun _ h => h),?_⟩
    change (!(v y)) = (!(v y)) ∧ v y = v y' ∧ (!(v y)) ≠ v y
    exact ⟨rfl,h,by cases v y <;> decide⟩

theorem assemble_endpoint {A : Splits X} {B : Splits Y} {u : Side X} {v : Side Y}
    {x x' : X} {y y' : Y} (hx : u x = v y) (hx' : u x' = v y') (diff : u x ≠ u x') :
    Displays (assemble A B u v) (.inl x) (.inr y) (.inl x') (.inr y') :=
  ⟨_,.center,hx,hx',diff⟩

theorem assemble_excludes_cell {A : Splits X} {B : Splits Y} {u : Side X} {v : Side Y}
    (ca : Compatible A) (cb : Compatible B)
    (pu : ∀ i, ∃ x, u x = i) (pv : ∀ i, ∃ y, v y = i)
    {x x' : X} {y y' : Y} (dx : u x ≠ u x') (dy : v y ≠ v y') :
    ¬Displays (assemble A B u v) (.inl x) (.inl x') (.inr y) (.inr y') := by
  rintro ⟨s,hs,sep⟩
  exact assemble_compatible ca cb pu pv s hs (mix u v) .center _ _ _ _ sep dx dy

private def Pure (s : Side (X ⊕ Y)) : Prop :=
  (∃ k, ∀ x, s (.inl x) = k) ∨ (∃ k, ∀ y, s (.inr y) = k)

/-- The alternative join for deletion of the endpoint observation: keep the component
    splits but replace the central edge by the split separating all of X from all of Y. -/
def joined (A : Splits X) (B : Splits Y) (u : Side X) (v : Side Y) : Splits (X ⊕ Y) :=
  fun s => (assemble A B u v s ∧ Pure s) ∨ ∃ k, s = mix (konst k) (konst (!k))

private theorem block_pure {s : Side (X ⊕ Y)} (k : Bool) (pure : Pure s) :
    ¬ Crosses (mix (konst k) (konst (!k))) s := by
  intro cross
  rcases pure with ⟨v,hv⟩ | ⟨v,hv⟩
  · obtain ⟨z,hz,sz⟩ := cross k (!v)
    cases z with
    | inl x => rw [hv] at sz; cases v <;> contradiction
    | inr y => change (!k) = k at hz; cases k <;> contradiction
  · obtain ⟨z,hz,sz⟩ := cross (!k) (!v)
    cases z with
    | inl x => change k = !k at hz; cases k <;> contradiction
    | inr y => rw [hv] at sz; cases v <;> contradiction

theorem joined_tree [DecidableEq X] [DecidableEq Y] {A : Splits X} {B : Splits Y}
    {u : Side X} {v : Side Y} (ha : IsTree A) (hb : IsTree B)
    (pu : ∀ i, ∃ x, u x = i) (pv : ∀ i, ∃ y, v y = i) : IsTree (joined A B u v) := by
  have tree := assemble_tree ha hb pu pv
  constructor
  · apply compatible_of_no_cross
    intro s hs t ht
    rcases hs with ⟨ms,ps⟩ | ⟨k,rfl⟩ <;> rcases ht with ⟨mt,pt⟩ | ⟨l,rfl⟩
    · exact no_cross tree.compatible ms mt
    · exact fun h => block_pure l ps (cross_sym h)
    · exact block_pure k pt
    · exact block_pure k (.inl ⟨l,fun _ => rfl⟩)
  · intro s hs
    rcases hs with ⟨ms,ps⟩ | ⟨k,rfl⟩
    · refine Or.inl ⟨tree.flip _ ms,?_⟩
      rcases ps with ⟨k,hk⟩ | ⟨k,hk⟩
      · exact .inl ⟨!k,fun x => congrArg (!·) (hk x)⟩
      · exact .inr ⟨!k,fun y => congrArg (!·) (hk y)⟩
    · exact Or.inr ⟨!k,flip_mix ..⟩
  · exact Or.inl ⟨tree.empty,.inl ⟨false,fun _ => rfl⟩⟩
  · intro z
    refine Or.inl ⟨tree.single z,?_⟩
    cases z with
    | inl x => exact .inr ⟨false,fun _ => by simp [singleton]⟩
    | inr y => exact .inl ⟨false,fun _ => by simp [singleton]⟩

theorem joined_pull_left [DecidableEq X] {A : Splits X} {B : Splits Y} {u : Side X} {v : Side Y}
    (ha : IsTree A) (hu : A u) : pull Sum.inl (joined A B u v) = A := by
  funext s
  apply propext
  constructor
  · rintro ⟨t,(⟨mt,_⟩ | ⟨k,rfl⟩),eq⟩
    · exact assemble_pull_left (B := B) (v := v) ha hu ▸ (show pull Sum.inl (assemble A B u v) s from ⟨t,mt,eq⟩)
    · exact funext eq ▸ isTree_konst ha k
  · intro hs
    obtain ⟨k,b,sup⟩ := constant_on_side (no_cross ha.compatible hu hs)
    exact ⟨mix s (konst k),Or.inl ⟨.left s k b hs sup,.inr ⟨k,fun _ => rfl⟩⟩,fun _ => rfl⟩

theorem joined_pull_right [DecidableEq Y] {A : Splits X} {B : Splits Y} {u : Side X} {v : Side Y}
    (hb : IsTree B) (hv : B v) : pull Sum.inr (joined A B u v) = B := by
  funext s
  apply propext
  constructor
  · rintro ⟨t,(⟨mt,_⟩ | ⟨k,rfl⟩),eq⟩
    · exact assemble_pull_right (A := A) (u := u) hb hv ▸ (show pull Sum.inr (assemble A B u v) s from ⟨t,mt,eq⟩)
    · exact funext eq ▸ isTree_konst hb (!k)
  · intro ht
    obtain ⟨k,b,sup⟩ := constant_on_side (no_cross hb.compatible hv ht)
    exact ⟨mix (konst k) s,Or.inl ⟨.right s k b ht sup,.inl ⟨k,fun _ => rfl⟩⟩,fun _ => rfl⟩

theorem joined_cell {A : Splits X} {B : Splits Y} {u : Side X} {v : Side Y}
    {x x' : X} {y y' : Y} :
    Displays (joined A B u v) (.inl x) (.inl x') (.inr y) (.inr y') :=
  ⟨mix (konst false) (konst true), Or.inr ⟨false,rfl⟩,rfl,rfl,Bool.false_ne_true⟩

theorem joined_excludes_endpoint [DecidableEq X] [DecidableEq Y] {A : Splits X} {B : Splits Y}
    {u : Side X} {v : Side Y} (ha : IsTree A) (hb : IsTree B)
    (pu : ∀ i, ∃ x, u x = i) (pv : ∀ i, ∃ y, v y = i) {x x' : X} {y y' : Y} :
    ¬Displays (joined A B u v) (.inl x) (.inr y) (.inl x') (.inr y') := by
  rintro ⟨s,hs,sep⟩
  exact (joined_tree ha hb pu pv).compatible s hs (mix (konst false) (konst true))
    (Or.inr ⟨false,rfl⟩) _ _ _ _ sep Bool.false_ne_true Bool.false_ne_true

/-- Leaf order in the assembly at the last pendant edge of A and the first of B. -/
def mergeAt (a : Order X) (b : Order Y) (i : Nat) : X ⊕ Y :=
  if i < a.last then .inl (a.atPos i)
  else if i = a.last then .inr (b.atPos 0)
  else if i = a.last+1 then .inl (a.atPos a.last)
  else .inr (b.atPos (i-(a.last+1)))

private noncomputable def indexOf (a : Order X) (x : X) := Classical.choose (a.onto x)

private theorem index_at (a : Order X) (i : Nat) (hi : i ≤ a.last) :
    indexOf a (a.atPos i) = i := by
  have h := Classical.choose_spec (a.onto (a.atPos i))
  exact a.injective _ h.1 _ hi h.2

private noncomputable def mergeIndex (a : Order X) (b : Order Y) : X ⊕ Y → Nat
  | .inl x => if indexOf a x < a.last then indexOf a x else a.last+1
  | .inr y => if indexOf b y = 0 then a.last else a.last+1+indexOf b y

private theorem merge_index_at (a : Order X) (b : Order Y) (i : Nat) (hi : i ≤ a.last+1+b.last) :
    mergeIndex a b (mergeAt a b i) = i := by
  by_cases small : i < a.last
  · simp [mergeAt,small,mergeIndex,index_at a i (by omega)]
  by_cases eq : i = a.last
  · subst i
    simp [mergeAt,mergeIndex,index_at]
  by_cases next : i = a.last+1
  · subst i
    simp [mergeAt,mergeIndex,index_at,small]
  · have bound : i-(a.last+1) ≤ b.last := by omega
    have nz : i-(a.last+1) ≠ 0 := by omega
    simp [mergeAt,small,eq,next,mergeIndex,index_at b _ bound,nz]
    omega

def mergeOrder (a : Order X) (b : Order Y) : Order (X ⊕ Y) where
  atPos := mergeAt a b
  last := a.last+1+b.last
  long := by have := a.long; omega
  onto := by
    intro z
    cases z with
    | inl x =>
      obtain ⟨i,hi,ei⟩ := a.onto x
      by_cases small : i < a.last
      · exact ⟨i,by omega,by simp [mergeAt,small,ei]⟩
      · have eq : i = a.last := by omega
        subst i
        exact ⟨a.last+1,by omega,by simp [mergeAt,ei,show ¬a.last+1 < a.last by omega]⟩
    | inr y =>
      obtain ⟨j,hj,ej⟩ := b.onto y
      by_cases zero : j = 0
      · subst j
        exact ⟨a.last,by omega,by simp [mergeAt,ej]⟩
      · refine ⟨a.last+1+j,by omega,?_⟩
        have h₁ : ¬a.last+1+j < a.last := by omega
        have h₂ : a.last+1+j ≠ a.last := by omega
        have h₃ : a.last+1+j ≠ a.last+1 := by omega
        simp [mergeAt,h₁,h₂,h₃,show a.last+1+j-(a.last+1) = j by omega,ej]
  injective := by
    intro i hi j hj eq
    simpa only [merge_index_at a b i hi,merge_index_at a b j hj] using congrArg (mergeIndex a b) eq

theorem prefix_proper {a : Order X} {k : Nat} {s : Side X} (h : Prefix a k s)
    (low : 1 ≤ k) (bound : k ≤ a.last) : ∀ c, ∃ x, s x = c := by
  intro c
  cases c with
  | false => exact ⟨a.atPos a.last,by simpa [show ¬a.last < k by omega] using h _ (Nat.le_refl _)⟩
  | true => exact ⟨a.atPos 0,by simpa [show 0 < k by omega] using h _ (Nat.zero_le _)⟩

private theorem prefix_zero_side {a : Order X} {s u : Side X} {k : Nat}
    (hs : Prefix a k s) (hu : Prefix a a.last u) (bound : k ≤ a.last) :
    ∀ x, u x = false → s x = false := by
  intro x
  obtain ⟨i,hi,rfl⟩ := a.onto x
  rw [hs i hi,hu i hi]
  simp; omega

private theorem prefix_one_side {b : Order Y} {t v : Side Y} {k : Nat}
    (ht : Prefix b k t) (hv : Prefix b 1 v) (low : 1 ≤ k) :
    ∀ y, v y = true → t y = true := by
  intro y
  obtain ⟨i,hi,rfl⟩ := b.onto y
  rw [ht i hi,hv i hi]
  simp; omega

private theorem prefix_merge {a : Order X} {b : Order Y} {k : Nat} {s : Side (X ⊕ Y)}
    (left : ∀ i, i < a.last → s (.inl (a.atPos i)) = decide (i < k))
    (first : s (.inr (b.atPos 0)) = decide (a.last < k))
    (last : s (.inl (a.atPos a.last)) = decide (a.last+1 < k))
    (right : ∀ j, 0 < j → j ≤ b.last → s (.inr (b.atPos j)) = decide (a.last+1+j < k)) :
    Prefix (mergeOrder a b) k s := by
  intro i hi
  change i ≤ a.last+1+b.last at hi
  change s (mergeAt a b i) = _
  by_cases small : i < a.last
  · simpa [mergeAt,small] using left i small
  by_cases eq : i = a.last
  · subst i
    simpa [mergeAt] using first
  by_cases next : i = a.last+1
  · subst i
    simpa [mergeAt,small] using last
  · have gt : 0 < i-(a.last+1) := by omega
    have high : i-(a.last+1) ≤ b.last := by omega
    simpa [mergeAt,small,eq,next,show a.last+1+(i-(a.last+1)) = i by omega] using right _ gt high

theorem assemble_caterpillar [DecidableEq X] [DecidableEq Y]
    {a : Order X} {b : Order Y} {A : Splits X} {B : Splits Y} {u : Side X} {v : Side Y}
    (ca : Caterpillar a A) (cb : Caterpillar b B)
    (hu : Prefix a a.last u) (hv : Prefix b 1 v) :
    Caterpillar (mergeOrder a b) (assemble A B u v) := by
  have pa := a.long
  have pb := b.long
  refine ⟨assemble_tree ca.1 cb.1 (prefix_proper hu (by omega) (Nat.le_refl _))
    (prefix_proper hv (by omega) (by omega)),?_⟩
  intro k positive bound
  change k ≤ a.last+1+b.last at bound
  by_cases left : k ≤ a.last
  · obtain ⟨s,ms,ps⟩ := ca.2 k positive left
    refine ⟨_,.left s false false ms (prefix_zero_side ps hu left),prefix_merge ?_ ?_ ?_ ?_⟩
    · exact fun i hi => ps i (by omega)
    · simp [mix,konst,show ¬a.last < k by omega]
    · change s (a.atPos a.last) = _
      rw [ps _ (Nat.le_refl _)]
      simp [show ¬a.last < k by omega,show ¬a.last+1 < k by omega]
    · intro j _ _
      simp [mix,konst,show ¬a.last+1+j < k by omega]
  by_cases middle : k = a.last+1
  · subst k
    refine ⟨_,.center,prefix_merge ?_ ?_ ?_ ?_⟩
    · intro i hi
      change u (a.atPos i) = _
      simp [hu i (by omega),hi,show i < a.last+1 by omega]
    · change v (b.atPos 0) = _
      simp [hv 0 (Nat.zero_le _)]
    · change u (a.atPos a.last) = _
      simp [hu _ (Nat.le_refl _)]
    · intro j hj hjq
      change v (b.atPos j) = _
      simp [hv j hjq,show ¬j < 1 by omega,show ¬a.last+1+j < a.last+1 by omega]
  · let h := k-(a.last+1)
    have low : 1 ≤ h := by dsimp [h]; omega
    have high : h ≤ b.last := by dsimp [h]; omega
    obtain ⟨t,mt,pt⟩ := cb.2 h low high
    refine ⟨_,.right t true true mt (prefix_one_side pt hv low),prefix_merge ?_ ?_ ?_ ?_⟩
    · intro i hi
      simp [mix,konst,show i < k by omega]
    · change t (b.atPos 0) = _
      simp [pt 0 (Nat.zero_le _),show 0 < h by omega,show a.last < k by omega]
    · simp [mix,konst,show a.last+1 < k by omega]
    · intro j _ hjq
      change t (b.atPos j) = _
      have eq : (j < h) = (a.last+1+j < k) := propext (by dsimp [h]; omega)
      simp only [pt j hjq,eq]

/-- Present in every tree on this ordered ground set, including private rivals. -/
def tailCut [DecidableEq X] (a : Order X) : Side X := flip (singleton (a.atPos a.last))
def headCut [DecidableEq X] (a : Order X) : Side X := singleton (a.atPos 0)

theorem tailCut_mem [DecidableEq X] {A : Splits X} (ha : IsTree A) (a : Order X) :
    A (tailCut a) := ha.flip _ (ha.single _)

theorem headCut_mem [DecidableEq X] {A : Splits X} (ha : IsTree A) (a : Order X) :
    A (headCut a) := ha.single _

theorem tailCut_prefix [DecidableEq X] (a : Order X) : Prefix a a.last (tailCut a) := by
  intro i hi
  by_cases last : i = a.last
  · simp [tailCut,flip,singleton,last]
  · have ne : a.atPos i ≠ a.atPos a.last := fun e => last (a.injective i hi _ (Nat.le_refl _) e)
    simp [tailCut,flip,singleton,ne,show i < a.last by omega]

theorem headCut_prefix [DecidableEq X] (b : Order X) : Prefix b 1 (headCut b) := by
  intro i hi
  by_cases zero : i = 0
  · simp [headCut,singleton,zero]
  · have ne : b.atPos i ≠ b.atPos 0 := fun e => zero (b.injective i hi 0 (Nat.zero_le _) e)
    simp [headCut,singleton,ne,show ¬ i < 1 by omega]

private theorem prefix_flat {a : Order X} {k : Nat} {u : Side X} (hu : Prefix a (k+1) u)
    {i : Nat} (hi : i < a.last) (out : i ≠ k) :
    u (a.atPos i) = u (a.atPos (i+1)) := by
  rw [hu _ (by omega),hu _ (by omega)]
  by_cases lt : i < k
  · simp [show i < k+1 by omega,show i+1 < k+1 by omega]
  · simp [show ¬i < k+1 by omega,show ¬i+1 < k+1 by omega]

private theorem prefix_change {a : Order X} {i : Nat} {u : Side X} (hu : Prefix a (i+1) u)
    (hi : i < a.last) : u (a.atPos i) ≠ u (a.atPos (i+1)) := by
  simp [hu _ (show i ≤ a.last by omega),hu _ (show i+1 ≤ a.last by omega)]

theorem assemble_prefix_cell {a : Order X} {b : Order Y} {A : Splits X} {B : Splits Y}
    {u : Side X} {v : Side Y} {k l i j : Nat} (memU : A u) (memV : B v)
    (hu : Prefix a (k+1) u) (hv : Prefix b (l+1) v)
    (hi : i < a.last) (hj : j < b.last) (other : i ≠ k ∨ j ≠ l) :
    Displays (assemble A B u v) (.inl (a.atPos i)) (.inl (a.atPos (i+1)))
      (.inr (b.atPos j)) (.inr (b.atPos (j+1))) :=
  assemble_cell memU memV (other.elim (fun h => .inl (prefix_flat hu hi h))
    (fun h => .inr (prefix_flat hv hj h)))

theorem assemble_prefix_missing {a : Order X} {b : Order Y} {A : Splits X} {B : Splits Y}
    {u : Side X} {v : Side Y} {i j : Nat} (ca : Compatible A) (cb : Compatible B)
    (hu : Prefix a (i+1) u) (hv : Prefix b (j+1) v) (hi : i < a.last) (hj : j < b.last) :
    ¬Displays (assemble A B u v) (.inl (a.atPos i)) (.inl (a.atPos (i+1)))
      (.inr (b.atPos j)) (.inr (b.atPos (j+1))) :=
  assemble_excludes_cell ca cb (prefix_proper hu (by omega) (by omega))
    (prefix_proper hv (by omega) (by omega)) (prefix_change hu hi) (prefix_change hv hj)

theorem assemble_prefix_endpoint {a : Order X} {b : Order Y} {A : Splits X} {B : Splits Y}
    {u : Side X} {v : Side Y} {k l : Nat}
    (hu : Prefix a (k+1) u) (hv : Prefix b (l+1) v) (hk : k < a.last) (hl : l < b.last) :
    Displays (assemble A B u v) (.inl (a.atPos 0)) (.inr (b.atPos 0))
      (.inl (a.atPos a.last)) (.inr (b.atPos b.last)) := by
  apply assemble_endpoint <;>
    simp [hu 0 (Nat.zero_le _),hv 0 (Nat.zero_le _),hu _ (Nat.le_refl _),hv _ (Nat.le_refl _),
      show ¬a.last < k+1 by omega,show ¬b.last < l+1 by omega]

theorem assemble_terminal_observations {a : Order X} {b : Order Y} {A : Splits X} {B : Splits Y}
    {u : Side X} {v : Side Y} (memU : A u) (memV : B v)
    (hu : Prefix a a.last u) (hv : Prefix b 1 v) :
    Observations (assemble A B u v) (fun i => .inl (a.atPos i)) (fun j => .inr (b.atPos j))
      a.last b.last := by
  have pa := a.long
  have pb := b.long
  have hu' : Prefix a (a.last-1+1) u := by simpa [show a.last-1+1 = a.last by omega] using hu
  constructor
  · intro i hi j hj other
    exact assemble_prefix_cell memU memV hu' (show Prefix b (0+1) v from hv) hi hj (by omega)
  · exact assemble_prefix_endpoint hu' (show Prefix b (0+1) v from hv) (by omega) (by omega)

end LargeMinimalQuartets.Grid
