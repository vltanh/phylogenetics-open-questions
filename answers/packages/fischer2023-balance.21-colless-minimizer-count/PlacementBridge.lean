import CollessBand
import SlotCounts

namespace CollessCounts
open DepthIndices

/-- Rooted isomorphism of binary tree shapes: the two children at each vertex
may be matched in either order. -/
inductive ShapeIso : Tree → Tree → Prop
  | leaf : ShapeIso .leaf .leaf
  | straight {l r u v} : ShapeIso l u → ShapeIso r v → ShapeIso (.fork l r) (.fork u v)
  | crossed {l r u v} : ShapeIso l v → ShapeIso r u → ShapeIso (.fork l r) (.fork u v)

namespace ShapeIso

theorem refl (t : Tree) : ShapeIso t t := by
  induction t with
  | leaf => exact .leaf
  | fork l r hl hr => exact .straight hl hr

theorem symm {s t : Tree} (h : ShapeIso s t) : ShapeIso t s := by
  induction h with
  | leaf => exact .leaf
  | straight _ _ hl hr => exact .straight hl hr
  | crossed _ _ hl hr => exact .crossed hr hl

theorem trans {s t v : Tree} (h : ShapeIso s t) (j : ShapeIso t v) : ShapeIso s v := by
  induction h generalizing v with
  | leaf => exact j
  | straight _ _ hl hr =>
    cases j with
    | straight x y => exact .straight (hl x) (hr y)
    | crossed x y => exact .crossed (hl x) (hr y)
  | crossed _ _ hl hr =>
    cases j with
    | straight x y => exact .crossed (hl y) (hr x)
    | crossed x y => exact .straight (hl y) (hr x)

theorem leaves_eq {s t} (h : ShapeIso s t) : leaves s = leaves t := by
  induction h <;> simp_all [leaves,Nat.add_comm]

theorem colless_eq {s t} (h : ShapeIso s t) : colless s = colless t := by
  induction h with
  | leaf => rfl
  | straight x y l r => simp only [colless,l,r,x.leaves_eq,y.leaves_eq]
  | crossed x y l r =>
    simp only [colless,l,r,x.leaves_eq,y.leaves_eq,imbalance]
    omega

end ShapeIso

def shapeSetoid : Setoid Tree :=
  ⟨ShapeIso,ShapeIso.refl,ShapeIso.symm,ShapeIso.trans⟩

abbrev UnorderedTree := Quotient shapeSetoid
def treeClass (t : Tree) : UnorderedTree := Quotient.mk shapeSetoid t
def unLeaves : UnorderedTree → ℕ := Quotient.lift leaves (fun _ _ h => ShapeIso.leaves_eq h)
def unColless : UnorderedTree → ℕ := Quotient.lift colless (fun _ _ h => ShapeIso.colless_eq h)

def unFork (x y : UnorderedTree) : UnorderedTree :=
  Quotient.liftOn₂ x y (fun l r => treeClass (.fork l r)) (fun _ _ _ _ il ir =>
    Quotient.sound (ShapeIso.straight il ir))

@[simp] theorem unLeaves_fork (x y : UnorderedTree) : unLeaves (unFork x y) = unLeaves x+unLeaves y := by
  induction x using Quotient.inductionOn; induction y using Quotient.inductionOn; rfl

@[simp] theorem unColless_fork (x y : UnorderedTree) :
    unColless (unFork x y) = unColless x + unColless y + imbalance (unLeaves x) (unLeaves y) := by
  induction x using Quotient.inductionOn; induction y using Quotient.inductionOn; rfl

theorem unFork_comm (x y : UnorderedTree) : unFork x y = unFork y x := by
  induction x using Quotient.inductionOn with | _ u =>
    induction y using Quotient.inductionOn with | _ v =>
      exact Quotient.sound (ShapeIso.crossed (ShapeIso.refl u) (ShapeIso.refl v))

theorem unFork_eq {x y a b : UnorderedTree} : unFork x y = unFork a b ↔
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  constructor
  · induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        induction a using Quotient.inductionOn with | _ a =>
          induction b using Quotient.inductionOn with | _ b =>
            intro eq
            have e : ShapeIso (.fork x y) (.fork a b) := Quotient.exact eq
            cases e with
            | straight p q => exact .inl ⟨Quotient.sound p,Quotient.sound q⟩
            | crossed p q => exact .inr ⟨Quotient.sound p,Quotient.sound q⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> first | rfl | exact unFork_comm _ _

/-- A global minimum is an actual unordered rooted binary tree of the prescribed size. -/
abbrev UnorderedMin (n : ℕ) :=
  {t : UnorderedTree // unLeaves t = n ∧ ∀ u, unLeaves u = n → unColless t ≤ unColless u}

theorem class_minimal {t : Tree} {n : ℕ} (size : leaves t = n) :
    (∀ u, unLeaves u = n → unColless (treeClass t) ≤ unColless u) ↔ IsCollessMinimum t := by
  constructor
  · exact fun p u hu => p (treeClass u) (hu.trans size)
  · intro opt u
    induction u using Quotient.inductionOn with
    | _ v => exact fun hv => opt v (hv.trans size.symm)

private def liftChildren {X : Type} (f : X → UnorderedTree) : Sym2 X → UnorderedTree :=
  Sym2.lift ⟨fun x y => unFork (f x) (f y),fun _ _ => unFork_comm _ _⟩

/-- Replace each marked slot by a cherry, forgetting all left-right choices. -/
def plant : (h s : ℕ) → Placement h s → UnorderedTree
  | 0,s,_ => if s=0 then treeClass .leaf else treeClass (.fork .leaf .leaf)
  | h+1,s,.inl ⟨a,l,r⟩ => unFork (plant h a l) (plant h (s-a) r)
  | h+1,s,.inr (_,q) => liftChildren (plant h (s/2)) q

theorem plant_size (h s : ℕ) (p : Placement h s) : unLeaves (plant h s p) = 2^h+s := by
  induction h generalizing s with
  | zero =>
    have := p.down
    interval_cases s <;> rfl
  | succ h ih =>
    rcases p with ⟨a,l,r⟩|⟨ev,q⟩
    · have := a.isLt
      simp only [plant,unLeaves_fork,ih,pow_succ]
      omega
    · have := ev.down
      induction q using Sym2.ind with | _ l r =>
        change unLeaves (unFork _ _) = _
        simp only [unLeaves_fork,ih,pow_succ]
        omega

/-- A fixed number of marks gives Colless cost plus twice the gain equal to h*s. -/
theorem plant_colless (h s : ℕ) (p : Placement h s) :
    unColless (plant h s p)+2*gain h s p = h*s := by
  induction h generalizing s with
  | zero =>
    have := p.down
    interval_cases s <;> rfl
  | succ h ih =>
    rcases p with ⟨a,l,r⟩|⟨ev,q⟩
    · have := a.isLt
      have total : (a:ℕ)+(s-a)=s := by omega
      have lt : (a:ℕ)≤s-a := by omega
      have hl := ih _ l; have hr := ih _ r
      have combine := congrArg (h*·) total
      simp only [plant,unColless_fork,plant_size,gain,imbalance,
        min_eq_left (Nat.add_le_add_left lt _),max_eq_right (Nat.add_le_add_left lt _)]
      dsimp only at combine
      rw [Nat.mul_add] at combine
      have hs : (h+1)*s = h*s+s := Nat.succ_mul h s
      omega
    · have := ev.down
      induction q using Sym2.ind with | _ l r =>
        change unColless (unFork _ _) + 2 * (gain h _ l + gain h _ r + s/2) = _
        rw [unColless_fork,plant_size,plant_size]
        simp only [imbalance,max_self,min_self,Nat.sub_self,Nat.add_zero]
        have total : s/2+s/2=s := by omega
        have combine := congrArg (h*·) total
        dsimp only at combine
        rw [Nat.mul_add] at combine
        have hs : (h+1)*s = h*s+s := Nat.succ_mul h s
        have hl := ih _ l; have hr := ih _ r
        omega

private theorem mark_eq {h a b : ℕ} {p : Placement h a} {q : Placement h b}
    (eq : plant h a p = plant h b q) : a=b := by
  have e := congrArg unLeaves eq
  simpa [plant_size] using e

theorem plant_injective (h s : ℕ) : Function.Injective (plant h s) := by
  induction h generalizing s with
  | zero => intro p q _; exact @Subsingleton.elim (PLift (s≤1)) _ p q
  | succ h ih =>
    rintro (⟨a,l,r⟩|⟨ev,q⟩) (⟨b,x,y⟩|⟨ev',q'⟩) eq
    · have ha := a.isLt; have hb := b.isLt
      rcases unFork_eq.mp eq with ⟨ll,rr⟩|⟨lr,rl⟩
      · have ab : a=b := Fin.ext (mark_eq ll)
        subst b
        rw [ih _ ll,ih _ rr]
      · have := mark_eq lr
        have := mark_eq rl
        omega
    · have ha := a.isLt; have hs := ev'.down
      induction q' using Sym2.ind with | _ x y =>
        rcases unFork_eq.mp eq with ⟨ll,_⟩|⟨ll,_⟩ <;> have := mark_eq ll <;> omega
    · have hb := b.isLt; have hs := ev.down
      induction q using Sym2.ind with | _ l r =>
        rcases unFork_eq.mp eq.symm with ⟨ll,_⟩|⟨ll,_⟩ <;> have := mark_eq ll <;> omega
    · have ee : ev=ev' := Subsingleton.elim _ _
      subst ev'
      induction q using Sym2.ind with | _ l r =>
        induction q' using Sym2.ind with | _ x y =>
          have z : s(l,r) = s(x,y) := by
            rcases unFork_eq.mp eq with ⟨p,q⟩|⟨p,q⟩
            · exact Sym2.eq_iff.mpr (.inl ⟨ih _ p,ih _ q⟩)
            · exact Sym2.eq_iff.mpr (.inr ⟨ih _ p,ih _ q⟩)
          rw [z]

private theorem every_shift (P : ℕ → Prop) (t : Tree) (d : ℕ) :
    every P t (d+1) ↔ every (fun j => P (j+1)) t d := by
  induction t generalizing d with
  | leaf => rfl
  | fork l r hl hr => simp only [every,hl (d+1),hr (d+1)]

private theorem band_children (h : ℕ) (l r : Tree) :
    band (.fork l r) (h+1) ↔ band l h ∧ band r h := by
  simp only [band,every]
  rw [every_shift _ l 0,every_shift _ r 0]
  simp

private theorem no_deep (t : Tree) (d : ℕ) (hd : 2≤d) :
    ¬every (fun j => j=0 ∨ j=1) t d := by
  induction t generalizing d with
  | leaf => simp [every]; omega
  | fork l r hl _ => exact fun h => hl (d+1) (by omega) h.1

private theorem level_zero (t : Tree) (ok : band t 0) : t=.leaf ∨ t=.fork .leaf .leaf := by
  cases t with
  | leaf => exact .inl rfl
  | fork l r =>
    have child (v : Tree) (e : every (fun j => j=0 ∨ j=1) v 1) : v=.leaf := by
      cases v with
      | leaf => rfl
      | fork a b => exact (no_deep a 2 (by decide) e.1).elim
    exact .inr (by rw [child l ok.1,child r ok.2])

private theorem plant_cast {h a b : ℕ} (e : a=b) (p : Placement h a) :
    plant h b (e ▸ p) = plant h a p := by subst b; rfl

private theorem plant_join_lt (h a b : ℕ) (lt : a<b) (l : Placement h a) (r : Placement h b) :
    ∃ p : Placement (h+1) (a+b), plant _ _ p = unFork (plant h a l) (plant h b r) := by
  let i : Fin ((a+b+1)/2) := ⟨a,by omega⟩
  have e : b=a+b-a := by omega
  refine ⟨.inl ⟨i,l,e ▸ r⟩,?_⟩
  exact congrArg (unFork _) (plant_cast e r)

private theorem plant_join (h a b : ℕ) (l : Placement h a) (r : Placement h b) :
    ∃ p : Placement (h+1) (a+b), plant _ _ p = unFork (plant h a l) (plant h b r) := by
  rcases lt_trichotomy a b with lt|rfl|gt
  · exact plant_join_lt _ _ _ lt l r
  · have e : a=(a+a)/2 := by omega
    refine ⟨.inr (⟨by omega⟩,s(e ▸ l,e ▸ r)),?_⟩
    change unFork _ _ = _
    rw [plant_cast e l,plant_cast e r]
  · obtain ⟨p,hp⟩ := plant_join_lt _ _ _ gt r l
    refine ⟨Nat.add_comm b a ▸ p,?_⟩
    rw [plant_cast (Nat.add_comm b a) p,hp,unFork_comm]

/-- All plane trees with an admissible two-depth profile arise from an unordered placement. -/
theorem plant_surjects_band (h : ℕ) (t : Tree) (ok : band t h) :
    ∃ s, ∃ p : Placement h s, plant h s p = treeClass t := by
  induction h generalizing t with
  | zero =>
    rcases level_zero t ok with rfl|rfl
    · exact ⟨0,⟨by decide⟩,rfl⟩
    · exact ⟨1,⟨by decide⟩,rfl⟩
  | succ h ih =>
    cases t with
    | leaf => simp [band,every] at ok
    | fork l r =>
      obtain ⟨lb,rb⟩ := (band_children h l r).1 ok
      obtain ⟨a,x,hx⟩ := ih l lb
      obtain ⟨b,y,hy⟩ := ih r rb
      obtain ⟨p,eq⟩ := plant_join h a b x y
      exact ⟨_,p,eq.trans (by rw [hx,hy]; rfl)⟩

theorem halfTree_colless (h s : ℕ) (hs : s≤2^h) :
    colless (halfTree h s) + 2*digitTotal s = h*s := by
  induction h generalizing s with
  | zero =>
    have : s≤1 := by simpa using hs
    interval_cases s <;> norm_num [halfTree,colless,leaves,imbalance,digitTotal_succ]
  | succ h ih =>
    rw [pow_succ] at hs
    have ls : s/2≤2^h := by omega
    have rs : (s+1)/2≤2^h := by omega
    have hl := ih _ ls; have hr := ih _ rs
    have eq := half_exact s
    have total : s/2+(s+1)/2=s := by omega
    have combine : h*(s/2)+h*((s+1)/2)=h*s := by rw [←Nat.mul_add,total]
    have k : (h+1)*s = h*s+s := Nat.succ_mul h s
    have ord : 2^h+s/2 ≤ 2^h+(s+1)/2 := by omega
    simp only [halfTree,colless,(halfTree_count h _ ls).1,(halfTree_count h _ rs).1,
      imbalance,min_eq_left ord,max_eq_right ord]
    omega

private theorem reference_minimal (h s : ℕ) (hs : s≤2^h) : IsCollessMinimum (halfTree h s) := by
  have ⟨sz,sat⟩ := halfTree_count h s hs
  apply (minimum_iff_band h _ (by rw [sz]; omega) (by rw [sz,pow_succ]; omega)).2
  exact ⟨by simpa only [band,zero_add] using halfTree_profile h s 0,sz ▸ sat⟩

/-- Optimal gain is equivalent to minimizing the actual Colless index among all
unordered trees on 2^h+s leaves. -/
theorem placement_minimum_iff (h s : ℕ) (p : Placement h s) :
    (∀ u, unLeaves u = 2^h+s → unColless (plant h s p) ≤ unColless u) ↔
      gain h s p = digitTotal s := by
  have hs := placement_capacity h s p
  have ref := halfTree_colless h s hs
  have sz := (halfTree_count h s hs).1
  have opt := (class_minimal sz).2 (reference_minimal h s hs)
  have c := plant_colless h s p
  have bound := gain_bound h s p
  constructor
  · intro best
    have v : unColless (plant h s p) ≤ colless (halfTree h s) := best (treeClass _) sz
    omega
  · intro eq u hu
    have alike : unColless (plant h s p) = colless (halfTree h s) := by omega
    exact alike ▸ opt u hu

noncomputable def placement_equiv_min (h s : ℕ) (hs : s≤2^h) :
    BestPlacement h s ≃ UnorderedMin (2^h+s) := by
  let toTree (p : BestPlacement h s) : UnorderedMin (2^h+s) :=
    ⟨plant h s p.val,plant_size h s p.val,(placement_minimum_iff h s p.val).2 p.property⟩
  apply Equiv.ofBijective toTree
  constructor
  · intro x y eq
    exact Subtype.ext (plant_injective h s (congrArg Subtype.val eq))
  · rintro ⟨q,sz,opt⟩
    induction q using Quotient.inductionOn with
    | _ t =>
      change leaves t = 2^h+s at sz
      have tm := (class_minimal sz).1 opt
      have b := ((minimum_iff_band h t (by rw [sz]; omega) (by rw [sz,pow_succ]; omega)).1 tm).1
      obtain ⟨k,p,eq⟩ := plant_surjects_band h t b
      have size : 2^h+k=leaves t := (plant_size h k p).symm.trans (congrArg unLeaves eq)
      have ks : k=s := by omega
      subst k
      have good : gain h s p = digitTotal s := (placement_minimum_iff h s p).1 (eq ▸ opt)
      exact ⟨⟨p,good⟩,Subtype.ext eq⟩

theorem colless_minimizer_count (h s : ℕ) (hs : s≤2^h) :
    Nat.card (UnorderedMin (2^h+s)) = slotCount h s :=
  Nat.card_congr (placement_equiv_min h s hs).symm

theorem slotCount_pos (h s : ℕ) (hs : s≤2^h) : 0 < slotCount h s := by
  have size := (halfTree_count h s hs).1
  let ref : UnorderedMin (2^h+s) := ⟨treeClass (halfTree h s),size,
    (class_minimal size).2 (reference_minimal h s hs)⟩
  letI : Nonempty (BestPlacement h s) := ⟨(placement_equiv_min h s hs).symm ref⟩
  exact Nat.card_pos

/-- Complement the marks on the complete h-level skeleton, interchanging leaves
and cherries at that level. -/
def flipSlots : ℕ → Tree → Tree
  | 0,.leaf => .fork .leaf .leaf
  | 0,.fork _ _ => .leaf
  | _+1,.leaf => .leaf
  | h+1,.fork l r => .fork (flipSlots h l) (flipSlots h r)

private theorem flip_iso (h : ℕ) {t u : Tree} (iso : ShapeIso t u) :
    ShapeIso (flipSlots h t) (flipSlots h u) := by
  induction h generalizing t u with
  | zero => cases iso <;> exact ShapeIso.refl _
  | succ h ih =>
    cases iso with
    | leaf => exact .leaf
    | straight p q => exact .straight (ih p) (ih q)
    | crossed p q => exact .crossed (ih p) (ih q)

def unFlip (h : ℕ) : UnorderedTree → UnorderedTree :=
  Quotient.lift (fun t => treeClass (flipSlots h t)) (fun _ _ q => Quotient.sound (flip_iso h q))

/-- Complementation preserves the Colless index on the two-depth family. Sizes reflect
across 3*2^h/2 and the operation is an involution. -/
theorem flip_properties (h : ℕ) (t : Tree) (ok : band t h) :
    band (flipSlots h t) h ∧ leaves (flipSlots h t) + leaves t = 3*2^h ∧
    colless (flipSlots h t) = colless t ∧ flipSlots h (flipSlots h t) = t := by
  induction h generalizing t with
  | zero =>
    rcases level_zero t ok with rfl|rfl <;> simp [flipSlots,band,every,leaves,colless,imbalance]
  | succ h ih =>
    cases t with
    | leaf => simp [band,every] at ok
    | fork l r =>
      obtain ⟨bl,br⟩ := (band_children h l r).1 ok
      obtain ⟨bfl,sl,cl,il⟩ := ih l bl
      obtain ⟨bfr,sr,cr,ir⟩ := ih r br
      refine ⟨(band_children h _ _).2 ⟨bfl,bfr⟩,?_,?_,?_⟩
      · simp only [flipSlots,leaves,pow_succ]; omega
      · simp only [flipSlots,colless,cl,cr,imbalance]; omega
      · simp only [flipSlots,il,ir]

private theorem flip_minimum (h s : ℕ) (hs : s≤2^h) (t : Tree) (sz : leaves t = 2^h+s)
    (opt : IsCollessMinimum t) :
    leaves (flipSlots h t) = 2^h+(2^h-s) ∧ IsCollessMinimum (flipSlots h t) ∧
    flipSlots h (flipSlots h t)=t := by
  have b := ((minimum_iff_band h t (by rw [sz]; omega) (by rw [sz,pow_succ]; omega)).1 opt).1
  obtain ⟨_,size,cost,inv⟩ := flip_properties h t b
  let u := halfTree h (2^h-s)
  have cap : 2^h-s ≤ 2^h := Nat.sub_le _ _
  have us : leaves u=2^h+(2^h-s) := (halfTree_count h (2^h-s) cap).1
  have um : IsCollessMinimum u := reference_minimal h (2^h-s) cap
  have ub : band u h := by simpa only [u,band,zero_add] using halfTree_profile h (2^h-s) 0
  obtain ⟨_,rev,cc,_⟩ := flip_properties h u ub
  have cmp := opt (flipSlots h u) (by omega)
  refine ⟨by omega,?_,inv⟩
  intro v hv
  have uv := um v (by omega)
  omega

private theorem unFlip_minimum (h s : ℕ) (hs : s≤2^h) (q : UnorderedMin (2^h+s)) :
    unLeaves (unFlip h q.val) = 2^h+(2^h-s) ∧
    (∀ v, unLeaves v=2^h+(2^h-s) → unColless (unFlip h q.val) ≤ unColless v) ∧
    unFlip h (unFlip h q.val) = q.val := by
  obtain ⟨q,sz,opt⟩ := q
  induction q using Quotient.inductionOn with
  | _ t =>
    change leaves t = 2^h+s at sz
    obtain ⟨newsize,newmin,inv⟩ := flip_minimum h s hs t sz ((class_minimal sz).mp opt)
    exact ⟨newsize,(class_minimal newsize).mpr newmin,congrArg treeClass inv⟩

/-- Exchanging marked and unmarked slots gives a bijection of actual Colless-minimal
unlabelled tree shapes at complementary leaf counts. -/
def complement_min_equiv (h s : ℕ) (hs : s≤2^h) :
    UnorderedMin (2^h+s) ≃ UnorderedMin (2^h+(2^h-s)) := by
  have cap : 2^h-s ≤ 2^h := Nat.sub_le _ _
  have back : 2^h-(2^h-s)=s := by omega
  let f (q : UnorderedMin (2^h+s)) : UnorderedMin (2^h+(2^h-s)) :=
    ⟨unFlip h q.val,(unFlip_minimum h s hs q).1,(unFlip_minimum h s hs q).2.1⟩
  let b (q : UnorderedMin (2^h+(2^h-s))) : UnorderedMin (2^h+s) :=
    ⟨unFlip h q.val,by simpa only [back] using (unFlip_minimum h (2^h-s) cap q).1,
       by simpa only [back] using (unFlip_minimum h (2^h-s) cap q).2.1⟩
  exact ⟨f,b,(fun q => Subtype.ext (unFlip_minimum h s hs q).2.2),
    (fun q => Subtype.ext (unFlip_minimum h (2^h-s) cap q).2.2)⟩

theorem slotCount_complement (h s : ℕ) (hs : s≤2^h) : slotCount h s = slotCount h (2^h-s) := by
  rw [←colless_minimizer_count h s hs,←colless_minimizer_count h (2^h-s) (Nat.sub_le ..)]
  exact Nat.card_congr (complement_min_equiv h s hs)

end CollessCounts
