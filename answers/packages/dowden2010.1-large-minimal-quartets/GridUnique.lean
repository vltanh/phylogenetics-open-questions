import GridTree

namespace LargeMinimalQuartets.Grid

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

theorem const_other {Z : Type} {T : Splits Z} (ht : Compatible T) {c s : Side Z}
    (hc : T c) (hs : T s) {a b d e : Z} (hab : c a = c b) (hde : c d = c e)
    (had : c a ≠ c d) (hsab : s a ≠ s b) : s d = s e :=
  Classical.byContradiction (fun h => ht c hc s hs _ _ _ _ ⟨hab,hde,had⟩ hsab h)

private theorem nested {Z : Type} {T : Splits Z} (ht : Compatible T) {s t : Side Z}
    (hs : T s) (ht' : T t) {r x : Z} (sr : s r = false) (tr : t r = false)
    (sx : s x = true) (tx : t x = true) :
    (∀ z, s z = true → t z = true) ∨ ∀ z, t z = true → s z = true := by
  classical
  by_cases h : ∀ z, s z = true → t z = true
  · exact .inl h
  · simp only [Classical.not_forall, Classical.not_imp] at h
    obtain ⟨u, su, tu⟩ := h
    right
    intro v tv
    cases sv : s v with
    | true => rfl
    | false =>
      have bad := ht s hs t ht' x u v r ⟨by simp [sx,su], by simp [sv,sr],by simp [sx,sv]⟩
      exact False.elim (bad (by rw [tx]; exact Ne.symm tu) (by simp [tv,tr]))

/-- Compatible rooted clusters covering the links of a path contain a single cluster
covering all its vertices. The winning cluster retains the entire predicate P. -/
theorem path_cover {Z : Type} {T : Splits Z} (ht : Compatible T) (f : Nat → Z)
    (r : Z) (P : Side Z → Prop) (k : Nat) (hk : 1 ≤ k)
    (links : ∀ i < k, ∃ s, T s ∧ P s ∧ s r = false ∧ s (f i) = true ∧ s (f (i+1)) = true) :
    ∃ s, T s ∧ P s ∧ ∀ i, i ≤ k → s (f i) = true := by
  have rec (k : Nat) (h : ∀ i ≤ k, ∃ s, T s ∧ P s ∧ s r = false ∧
      s (f i) = true ∧ s (f (i+1)) = true) :
      ∃ s, T s ∧ P s ∧ s r = false ∧ ∀ i, i ≤ k+1 → s (f i) = true := by
    induction k with
    | zero =>
      obtain ⟨s,hs,hp,sr,s0,s1⟩ := h 0 (Nat.le_refl 0)
      refine ⟨s,hs,hp,sr,fun i hi => ?_⟩
      rcases (show i=0 ∨ i=1 by omega) with rfl | rfl <;> assumption
    | succ k ih =>
      obtain ⟨s,hs,hp,sr,sc⟩ := ih (fun i hi => h i (by omega))
      obtain ⟨t,ht',tp,tr,t1,t2⟩ := h (k+1) (by omega)
      rcases nested ht hs ht' sr tr (sc (k+1) (by omega)) t1 with sub | sub
      · refine ⟨t,ht',tp,tr,fun i hi => ?_⟩
        by_cases e : i=k+2
        · simpa [e] using t2
        · exact sub _ (sc i (by omega))
      · refine ⟨s,hs,hp,sr,fun i hi => ?_⟩
        by_cases e : i=k+2
        · exact e ▸ sub _ t2
        · exact sc i (by omega)
  obtain ⟨s,hs,hp,_,sc⟩ := rec (k-1) (fun i hi => links i (by omega))
  exact ⟨s,hs,hp,fun i hi => sc i (by omega)⟩

private theorem oriented {Z : Type} [DecidableEq Z] {T : Splits Z} (ht : IsTree T)
    {a b c d : Z} (h : Displays T a b c d) :
    ∃ s, T s ∧ s a = true ∧ s b = true ∧ s c = false ∧ s d = false := by
  obtain ⟨s,hs,hsab,hscd,hsac⟩ := h
  cases ha : s a <;> cases hc : s c <;> simp_all
  · exact ⟨flip s,ht.flip _ hs, by simp [flip,ha,hsab,hc,hscd]⟩
  · exact ⟨s,hs, by simp_all⟩

def leftPart (o : Order X) : Side (X ⊕ Y)
  | .inl x => decide (x ≠ o.atPos o.last)
  | .inr _ => false

def rightPart (o : Order Y) : Side (X ⊕ Y)
  | .inl _ => false
  | .inr y => decide (y ≠ o.atPos 0)

abbrev GridObs (U : Splits (X ⊕ Y)) (oa : Order X) (ob : Order Y) :=
  Observations U (fun i => .inl (oa.atPos i)) (fun j => .inr (ob.atPos j)) oa.last ob.last

/-- The attachment sides are forced even for unresolved competitors. -/
theorem forced_parts {T : Splits (X ⊕ Y)} (ht : IsTree T) (a : Order X) (b : Order Y)
    (ho : GridObs T a b) : T (leftPart a) ∧ T (rightPart b) := by
  let A (i : Nat) : X ⊕ Y := .inl (a.atPos i)
  let B (j : Nat) : X ⊕ Y := .inr (b.atPos j)
  obtain ⟨c,hc,l,r,cc⟩ := exists_central ht.compatible ho
  change (∀ i < a.last, c (A i) = c (A 0)) at l
  change (∀ j, 0 < j → j ≤ b.last → c (B j) = c (B b.last)) at r
  change Separates c (A 0) (B 0) (A a.last) (B b.last) at cc
  have ha := a.long
  have hb := b.long
  constructor
  · let P (s : Side (X ⊕ Y)) := s (A a.last) = false ∧ ∀ y, s (.inr y) = false
    have rows (i : Nat) (hi : i < a.last-1) :
        ∃ s, T s ∧ P s ∧ s (A a.last) = false ∧ s (A i) = true ∧ s (A (i+1)) = true := by
      obtain ⟨s,hs,si,si1,sb,sb1⟩ := oriented ht (ho.1 i (by omega) 0 (by omega) (.inl (by omega)))
      change s (A i) = true at si
      change s (B 0) = false at sb
      change s (B 1) = false at sb1
      have rightFalse (z : X ⊕ Y) (hz : c z = c (B b.last)) : s z = false := by
        rw [← sb1]
        apply const_other ht.compatible hc hs (a := A i) (b := B 0)
        · exact (l i (by omega)).trans cc.1
        · exact hz.trans (r 1 (by omega) (by omega)).symm
        · simpa [l i (by omega),hz,← cc.2.1] using cc.2.2
        · simp [si,sb]
      have sap := rightFalse _ cc.2.1
      refine ⟨s,hs,⟨sap,?_⟩,sap,si,si1⟩
      intro y
      obtain ⟨j,hj,rfl⟩ := b.onto y
      by_cases z : j=0
      · subst j; exact sb
      · exact rightFalse _ (r j (by omega) hj)
    obtain ⟨s,hs,sp,all⟩ := path_cover ht.compatible A (A a.last) P (a.last-1) (by omega) rows
    have eq : s = leftPart a := by
      funext z
      cases z with
      | inr y => exact sp.2 y
      | inl x =>
        obtain ⟨i,hi,rfl⟩ := a.onto x
        by_cases e : i=a.last
        · subst i; simpa [leftPart,A] using sp.1
        · have ne : a.atPos i ≠ a.atPos a.last := fun eq => e (a.injective _ hi _ (by omega) eq)
          simpa [leftPart,A,ne] using all i (by omega)
    exact eq ▸ hs
  · let P (s : Side (X ⊕ Y)) := s (B 0) = false ∧ ∀ x, s (.inl x) = false
    have rows (i : Nat) (hi : i < b.last-1) :
        ∃ s, T s ∧ P s ∧ s (B 0) = false ∧ s (B (i+1)) = true ∧ s (B (i+1+1)) = true := by
      have hap : a.last-1+1=a.last := by omega
      have disp := ho.1 (a.last-1) (by omega) (i+1) (by omega) (.inr (by omega))
      obtain ⟨u,hu,useq⟩ := disp
      obtain ⟨s,hs,si,si1,sa,sap⟩ := oriented ht
        (show Displays T (B (i+1)) (B (i+1+1)) (A (a.last-1)) (A a.last) from
          ⟨u,hu,useq.2.1, by simpa [A,hap] using useq.1, Ne.symm useq.2.2⟩)
      have leftFalse (z : X ⊕ Y) (hz : c z = c (A 0)) : s z = false := by
        rw [← sa]
        apply const_other ht.compatible hc hs (a := B (i+1)) (b := A a.last)
        · exact (r _ (by omega) (by omega)).trans cc.2.1.symm
        · exact hz.trans (l (a.last-1) (by omega)).symm
        · simpa [r (i+1) (by omega) (by omega),hz,← cc.2.1] using cc.2.2.symm
        · simp [si,sap]
      have sb := leftFalse _ cc.1.symm
      refine ⟨s,hs,⟨sb,?_⟩,sb,si,si1⟩
      intro x
      obtain ⟨j,hj,rfl⟩ := a.onto x
      by_cases e : j=a.last
      · subst j; exact sap
      · exact leftFalse _ (l _ (by omega))
    obtain ⟨s,hs,sp,all⟩ := path_cover ht.compatible (fun k=>B (k+1)) (B 0) P (b.last-1) (by omega) rows
    have eq : s = rightPart b := by
      funext z
      cases z with
      | inl x => exact sp.2 x
      | inr y =>
        obtain ⟨i,hi,rfl⟩ := b.onto y
        cases i with
        | zero => simpa [rightPart,B] using sp.1
        | succ i =>
          have ne : b.atPos (i+1) ≠ b.atPos 0 := fun eq =>
            (by have := b.injective _ hi _ (by omega) eq; omega)
          simpa [rightPart,B,ne] using all i (by omega)
    exact eq ▸ hs

def blockSide (a : Order X) (b : Order Y) (l b₀ aₚ r : Bool) : Side (X ⊕ Y)
  | .inl x => if x=a.atPos a.last then aₚ else l
  | .inr y => if y=b.atPos 0 then b₀ else r

private theorem center_mem {T : Splits (X ⊕ Y)} (ht : IsTree T) (a : Order X) (b : Order Y)
    (ho : GridObs T a b) : T (blockSide a b true true false false) := by
  obtain ⟨c,hc,l,r,sep⟩ := exists_central ht.compatible ho
  let anchor := c (.inl (a.atPos 0))
  let u : Side (X ⊕ Y) := fun z => c z == anchor
  have hu : T u := by
    cases e : anchor
    · have eq : u = flip c := by funext z; simp [u,e,flip]
      exact eq ▸ ht.flip c hc
    · have eq : u = c := by funext z; simp [u,e]
      exact eq ▸ hc
  have uz : u = blockSide a b true true false false := by
    funext z
    cases z with
    | inl x =>
      obtain ⟨i,hi,rfl⟩ := a.onto x
      by_cases e : i=a.last
      · subst i
        simp [u,anchor,blockSide,Ne.symm sep.2.2]
      · have ne : a.atPos i ≠ a.atPos a.last := fun he => e (a.injective _ hi _ (by omega) he)
        simp [u,anchor,blockSide,ne,l i (by omega)]
    | inr y =>
      obtain ⟨j,hj,rfl⟩ := b.onto y
      by_cases e : j=0
      · subst j
        simp [u,anchor,blockSide,sep.1]
      · have ne : b.atPos j ≠ b.atPos 0 := fun he => e (b.injective _ hj _ (by omega) he)
        simp [u,anchor,blockSide,ne,r j (by omega) hj,← sep.2.1,Ne.symm sep.2.2]
  exact uz ▸ hu

private theorem accepted {T : Splits (X ⊕ Y)} (ht : IsTree T) (a : Order X) (b : Order Y)
    (ho : GridObs T a b) (l b₀ aₚ r : Bool) (h : ¬ (l ≠ b₀ ∧ aₚ ≠ r)) :
    T (blockSide a b l b₀ aₚ r) := by
  have flipB (i j k m : Bool) (hm : T (blockSide a b i j k m)) :
      T (blockSide a b (!i) (!j) (!k) (!m)) := by
    have eq : flip (blockSide a b i j k m) = blockSide a b (!i) (!j) (!k) (!m) := by
      funext z; cases z <;> simp only [flip,blockSide] <;> split <;> rfl
    exact eq ▸ ht.flip _ hm
  have h0 : T (blockSide a b false false false false) := by
    have e : blockSide a b false false false false = fun _=>false := by funext z; cases z <;> simp [blockSide]
    rw [e]; exact ht.empty
  have h1 : T (blockSide a b true false false false) := by
    have e : blockSide a b true false false false = leftPart a := by
      funext z; cases z <;> simp [blockSide,leftPart]
    rw [e]; exact (forced_parts ht a b ho).1
  have h2 : T (blockSide a b false true false false) := by
    have e : blockSide a b false true false false = singleton (.inr (b.atPos 0)) := by
      funext z; cases z <;> simp [blockSide,singleton]
    rw [e]; exact ht.single _
  have h3 : T (blockSide a b false false true false) := by
    have e : blockSide a b false false true false = singleton (.inl (a.atPos a.last)) := by
      funext z; cases z <;> simp [blockSide,singleton]
    rw [e]; exact ht.single _
  have h4 : T (blockSide a b false false false true) := by
    have e : blockSide a b false false false true = rightPart b := by
      funext z; cases z <;> simp [blockSide,rightPart]
    rw [e]; exact (forced_parts ht a b ho).2
  have h5 := center_mem ht a b ho
  have t0 := flipB _ _ _ _ h0; have t1 := flipB _ _ _ _ h1
  have t2 := flipB _ _ _ _ h2; have t3 := flipB _ _ _ _ h3
  have t4 := flipB _ _ _ _ h4; have t5 := flipB _ _ _ _ h5
  cases l <;> cases b₀ <;> cases aₚ <;> cases r <;> first | assumption | simp at h

/-- All the split choices are fixed, including attachment of degree-two subdivision
points under restriction and all unresolved possible competitors. -/
theorem unique_of_restrictions {U V : Splits (X ⊕ Y)} (hu : IsTree U) (hv : IsTree V)
    (a : Order X) (b : Order Y) (uobs : GridObs U a b) (vobs : GridObs V a b)
    (pa : pull Sum.inl U = pull Sum.inl V) (pb : pull Sum.inr U = pull Sum.inr V) : U = V := by
  have sub {U V : Splits (X ⊕ Y)} (hu : IsTree U) (hv : IsTree V)
      (uobs : GridObs U a b) (vobs : GridObs V a b) (pa : pull Sum.inl U = pull Sum.inl V)
      (pb : pull Sum.inr U = pull Sum.inr V) (s : Side (X ⊕ Y)) (hs : U s) : V s := by
    let ap := a.atPos a.last
    let b0 := b.atPos 0
    let al := a.atPos 0
    let br := b.atPos b.last
    have ha := a.long
    have hb := b.long
    have alne : al ≠ ap := by
      intro h; have := a.injective 0 (by omega) _ (by omega) h; omega
    have brne : br ≠ b0 := by
      intro h; have := b.injective b.last (by omega) _ (by omega) h; omega
    have partsU := forced_parts hu a b uobs
    have partsV := forced_parts hv a b vobs
    by_cases va : ∃ x, x ≠ ap ∧ s (.inl x) ≠ s (.inl al)
    · obtain ⟨x,hx,hchange⟩ := va
      have src : pull Sum.inl U (fun x => s (.inl x)) := ⟨s,hs,fun _=>rfl⟩
      rw [pa] at src
      obtain ⟨t,ht,te⟩ := src
      have eq : t = s := by
        funext z; cases z with
        | inl x => exact te x
        | inr y =>
          have same {W : Splits (X ⊕ Y)} (hw : IsTree W) (mem : W (leftPart a))
              {v : Side (X ⊕ Y)} (hm : W v) (ch : v (.inl x) ≠ v (.inl al)) :
              v (.inr y) = v (.inl ap) := by
            apply const_other hw.compatible mem hm (a:=.inl x) (b:=.inl al)
            · simp [leftPart,show a.atPos a.last=ap from rfl,hx,alne]
            · simp [leftPart,ap]
            · simp [leftPart,show a.atPos a.last=ap from rfl,hx]
            · exact ch
          rw [same hv partsV.1 ht (by simpa [te] using hchange),same hu partsU.1 hs hchange,te]
      exact eq ▸ ht
    by_cases vb : ∃ y, y ≠ b0 ∧ s (.inr y) ≠ s (.inr br)
    · obtain ⟨y,hy,hchange⟩ := vb
      have src : pull Sum.inr U (fun y => s (.inr y)) := ⟨s,hs,fun _=>rfl⟩
      rw [pb] at src
      obtain ⟨t,ht,te⟩ := src
      have eq : t = s := by
        funext z; cases z with
        | inr y => exact te y
        | inl x =>
          have same {W : Splits (X ⊕ Y)} (hw : IsTree W) (mem : W (rightPart b))
              {v : Side (X ⊕ Y)} (hm : W v) (ch : v (.inr y) ≠ v (.inr br)) :
              v (.inl x) = v (.inr b0) := by
            apply const_other hw.compatible mem hm (a:=.inr y) (b:=.inr br)
            · simp [rightPart,show b.atPos 0=b0 from rfl,hy,brne]
            · simp [rightPart,b0]
            · simp [rightPart,show b.atPos 0=b0 from rfl,hy]
            · exact ch
          rw [same hv partsV.2 ht (by simpa [te] using hchange),same hu partsU.2 hs hchange,te]
      exact eq ▸ ht
    have eq : s = blockSide a b (s (.inl al)) (s (.inr b0)) (s (.inl ap)) (s (.inr br)) := by
      funext z; cases z with
      | inl x =>
        by_cases h : x = ap
        · subst x; simp [blockSide,ap]
        · have same : s (.inl x) = s (.inl al) := Classical.byContradiction (fun d => va ⟨x,h,d⟩)
          simpa [blockSide,show a.atPos a.last=ap from rfl,h] using same
      | inr y =>
        by_cases h : y = b0
        · subst y; simp [blockSide,b0]
        · have same : s (.inr y) = s (.inr br) := Classical.byContradiction (fun d=>vb ⟨y,h,d⟩)
          simpa [blockSide,show b.atPos 0=b0 from rfl,h] using same
    have ok : ¬ (s (.inl al) ≠ s (.inr b0) ∧ s (.inl ap) ≠ s (.inr br)) := by
      obtain ⟨t,ht,hsep⟩ := uobs.2
      exact fun h => hu.compatible t ht s hs _ _ _ _ hsep h.1 h.2
    rw [eq]
    exact accepted hv a b vobs _ _ _ _ ok
  funext s; apply propext
  exact ⟨sub hu hv uobs vobs pa pb s,sub hv hu vobs uobs pa.symm pb.symm s⟩

end LargeMinimalQuartets.Grid
