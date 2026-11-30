import GridUnique
import QuartetAssembly

namespace LargeMinimalQuartets.Grid
variable {X Y : Type}

inductive Key (X Y : Type)
  | left (q : Quartet X)
  | right (q : Quartet Y)
  | cell (i j : Nat)
  deriving DecidableEq

def keys (l : List (Quartet X)) (r : List (Quartet Y)) (p q : Nat) : List (Key X Y) :=
  (l.map .left ++ r.map .right) ++ (List.range p).flatMap fun i => (List.range q).map (.cell i)

def valid (l : List (Quartet X)) (r : List (Quartet Y)) (p q : Nat) : Key X Y → Prop
  | .left x => x ∈ l
  | .right y => y ∈ r
  | .cell i j => i < p ∧ j < q

theorem mem_keys {l : List (Quartet X)} {r : List (Quartet Y)} {p q : Nat} {k : Key X Y} :
    k ∈ keys l r p q ↔ valid l r p q k := by
  cases k <;> simp [keys,valid]

private theorem key_nodup {l : List (Quartet X)} {r : List (Quartet Y)} {p q : Nat}
    (hl : l.Nodup) (hr : r.Nodup) : (keys l r p q).Nodup := by
  simp only [keys,List.Nodup,List.pairwise_append,List.pairwise_map,List.pairwise_flatMap]
  constructor
  · constructor
    · exact hl.imp (by intro _ _ h eq; cases eq; exact h rfl)
    · exact ⟨hr.imp (by intro _ _ h eq; cases eq; exact h rfl), by simp⟩
  · constructor
    · constructor
      · intro i _
        exact List.nodup_range.imp (by intro _ _ h eq; cases eq; exact h rfl)
      · apply List.nodup_range.imp
        intro a b h x hx y hy
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
        intro eq; cases eq; exact h rfl
    · simp only [List.mem_append,List.mem_map,List.mem_flatMap]
      rintro _ (⟨x,_,rfl⟩ | ⟨y,_,rfl⟩) _ ⟨i,_,j,_,rfl⟩ <;> simp

theorem keys_length (l : List (Quartet X)) (r : List (Quartet Y)) (p q : Nat) :
    (keys l r p q).length = l.length+r.length+p*q := by
  have row (xs : List Nat) : (xs.flatMap (fun i => (List.range q).map (Key.cell (X:=X) (Y:=Y) i))).length
      = xs.length*q := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simp [keys,row,Nat.add_assoc]

def cell (a : Order X) (b : Order Y) (i j : Nat) : Quartet (X ⊕ Y) :=
  ⟨.inl (a.atPos i),.inl (a.atPos (i+1)),.inr (b.atPos j),.inr (b.atPos (j+1))⟩

def endpoint (a : Order X) (b : Order Y) : Quartet (X ⊕ Y) :=
  ⟨.inl (a.atPos 0),.inr (b.atPos 0),.inl (a.atPos a.last),.inr (b.atPos b.last)⟩

def observation (a : Order X) (b : Order Y) : Key X Y → Quartet (X ⊕ Y)
  | .left x => x.map Sum.inl
  | .right y => y.map Sum.inr
  | .cell i j => if i+1 = a.last ∧ j=0 then endpoint a b else cell a b i j

def system (a : Order X) (b : Order Y) (l : List (Quartet X)) (r : List (Quartet Y)) :=
  (keys l r a.last b.last).map (observation a b)

theorem system_length (a : Order X) (b : Order Y) (l : List (Quartet X)) (r : List (Quartet Y)) :
    (system a b l r).length = l.length+r.length+a.last*b.last := by
  simp [system,keys_length]

private theorem mapped {Z W : Type} (T : Splits W) (f : Z → W) (x : Quartet Z) :
    Shows T (x.map f) ↔ Shows (pull f T) x := (pull_displays (a:=x.a) (b:=x.b) (c:=x.c) (d:=x.d) (T:=T) (f:=f)).symm

private theorem shows_cross {T : Splits (X ⊕ Y)} {a : Order X} {b : Order Y} (h : GridObs T a b)
    {i j : Nat} (hi : i < a.last) (hj : j < b.last) :
    Shows T (observation a b (.cell i j)) := by
  by_cases corner : i+1=a.last ∧ j=0
  · simpa [observation,corner,Shows,endpoint] using h.2
  · apply (show Shows T (cell a b i j) → _ from by simp [observation,corner])
    apply h.1 i hi j hj
    omega

private theorem obs_of_system {T : Splits (X ⊕ Y)} {a : Order X} {b : Order Y}
    {l : List (Quartet X)} {r : List (Quartet Y)} (h : ∀ x ∈ system a b l r, Shows T x) :
    (∀ x ∈ l, Shows (pull Sum.inl T) x) ∧ (∀ y ∈ r, Shows (pull Sum.inr T) y) ∧ GridObs T a b := by
  have hk (k : Key X Y) (hv : valid l r a.last b.last k) : Shows T (observation a b k) :=
    h _ (List.mem_map.mpr ⟨k,mem_keys.mpr hv,rfl⟩)
  refine ⟨fun x hx => (mapped _ _ _).mp (hk (.left x) hx),
    fun y hy => (mapped _ _ _).mp (hk (.right y) hy),?_,?_⟩
  · intro i hi j hj other
    have e : ¬(i+1=a.last ∧ j=0) := by omega
    simpa [observation,e,cell,Shows] using hk (.cell i j) ⟨hi,hj⟩
  · have ha := a.long; have hb := b.long
    have e : a.last-1+1=a.last := by omega
    simpa [observation,e,endpoint,Shows] using hk (.cell (a.last-1) 0) ⟨by omega,by omega⟩

private theorem key_of_data {T : Splits (X ⊕ Y)} {a : Order X} {b : Order Y}
    {l : List (Quartet X)} {r : List (Quartet Y)}
    (hl : ∀ x ∈ l, Shows (pull Sum.inl T) x) (hr : ∀ y ∈ r, Shows (pull Sum.inr T) y)
    (hc : ∀ i < a.last, ∀ j < b.last, Shows T (observation a b (.cell i j))) :
    ∀ k, valid l r a.last b.last k → Shows T (observation a b k)
  | .left x, hx => (mapped _ _ _).mpr (hl x hx)
  | .right y, hy => (mapped _ _ _).mpr (hr y hy)
  | .cell i j, hi => hc i hi.1 j hi.2

variable [DecidableEq X] [DecidableEq Y]

private theorem def_of_data {T : Splits (X ⊕ Y)} {a : Order X} {b : Order Y}
    {TA : Splits X} {TB : Splits Y} {l : List (Quartet X)} {r : List (Quartet Y)}
    (hl : Definitive l TA) (hr : Definitive r TB) (ht : IsTree T)
    (pa : pull Sum.inl T = TA) (pb : pull Sum.inr T = TB) (hc : GridObs T a b) :
    Definitive (system a b l r) T := by
  refine ⟨ht,?_,?_⟩
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    exact key_of_data (pa ▸ hl.2.1) (pb ▸ hr.2.1) (fun _ i _ j => shows_cross hc i j) k (mem_keys.mp hk)
  · intro U hu hdisp
    obtain ⟨ua,ub,uo⟩ := obs_of_system hdisp
    exact unique_of_restrictions hu ht a b uo hc
      ((hl.2.2 _ (pull_tree (fun _ _ h => Sum.inl.inj h) hu) ua).trans pa.symm)
      ((hr.2.2 _ (pull_tree (fun _ _ h => Sum.inr.inj h) hu) ub).trans pb.symm)

private theorem corner_data (a : Order X) (b : Order Y) {A : Splits X} {B : Splits Y}
    (ha : IsTree A) (hb : IsTree B) :
    let T := assemble A B (tailCut a) (headCut b)
    IsTree T ∧ pull Sum.inl T = A ∧ pull Sum.inr T = B ∧ GridObs T a b := by
  have pa := a.long; have pb := b.long
  exact ⟨assemble_tree ha hb (prefix_proper (tailCut_prefix a) (by omega) (by omega))
    (prefix_proper (headCut_prefix b) (by omega) (by omega)),
    assemble_pull_left ha (tailCut_mem ha a),assemble_pull_right hb (headCut_mem hb b),
    assemble_terminal_observations (tailCut_mem ha a) (headCut_mem hb b) (tailCut_prefix a) (headCut_prefix b)⟩

private theorem except_cross {T : Splits (X ⊕ Y)} {a : Order X} {b : Order Y}
    {A : Splits X} {B : Splits Y} {l : List (Quartet X)} {r : List (Quartet Y)}
    {i j : Nat} (pa : pull Sum.inl T = A) (pb : pull Sum.inr T = B)
    (ha : Definitive l A) (hb : Definitive r B)
    (cells : ∀ k < a.last, ∀ t < b.last, (k ≠ i ∨ t ≠ j) → Shows T (observation a b (.cell k t))) :
    ∀ z, valid l r a.last b.last z → z ≠ .cell i j → Shows T (observation a b z) := by
  intro z hz ne
  cases z with
  | left x => exact (mapped _ _ _).mpr (pa ▸ ha.2.1 x hz)
  | right y => exact (mapped _ _ _).mpr (pb ▸ hb.2.1 y hz)
  | cell k t =>
    exact cells k hz.1 t hz.2 (by by_cases h : k=i; subst k; exact .inr (fun e=>ne (e ▸ rfl)); exact .inl h)

private theorem private_key (a : Order X) (b : Order Y) {A : Splits X} {B : Splits Y}
    {l : List (Quartet X)} {r : List (Quartet Y)}
    (hl : Minimal l A) (hr : Minimal r B) (ca : Caterpillar a A) (cb : Caterpillar b B)
    (z : Key X Y) (hz : valid l r a.last b.last z) :
    ∃ T, IsTree T ∧ ¬Shows T (observation a b z) ∧
      ∀ z', valid l r a.last b.last z' → z' ≠ z → Shows T (observation a b z') := by
  have ha := a.long; have hb := b.long
  cases z with
  | left x =>
    obtain ⟨U,ht,hbad,hok⟩ := hl.2.2 x hz
    obtain ⟨tree,pa,pb,obs⟩ := corner_data a b ht cb.1
    refine ⟨_,tree,(fun e => hbad (pa ▸ (mapped _ _ _).mp e)),?_⟩
    intro z hz ne
    cases z with
    | left y => exact (mapped _ _ _).mpr (by rw [pa]; exact hok y hz (fun eq => ne (eq ▸ rfl)))
    | right y => exact (mapped _ _ _).mpr (by rw [pb]; exact hr.2.1.2.1 y hz)
    | cell i j => exact shows_cross obs hz.1 hz.2
  | right y =>
    obtain ⟨U,ht,hbad,hok⟩ := hr.2.2 y hz
    obtain ⟨tree,pa,pb,obs⟩ := corner_data a b ca.1 ht
    refine ⟨_,tree,(fun e => hbad (pb ▸ (mapped _ _ _).mp e)),?_⟩
    intro z hz ne
    cases z with
    | left x => exact (mapped _ _ _).mpr (by rw [pa]; exact hl.2.1.2.1 x hz)
    | right x => exact (mapped _ _ _).mpr (by rw [pb]; exact hok x hz (fun eq => ne (eq ▸ rfl)))
    | cell i j => exact shows_cross obs hz.1 hz.2
  | cell i j =>
    obtain ⟨hi,hj⟩ := hz
    by_cases corner : i+1=a.last ∧ j=0
    · let u := tailCut a; let v := headCut b
      have pu := prefix_proper (tailCut_prefix a) (by omega) (by omega)
      have pv := prefix_proper (headCut_prefix b) (by omega) (by omega)
      refine ⟨joined A B u v,joined_tree ca.1 cb.1 pu pv,?_,
        except_cross (joined_pull_left ca.1 (tailCut_mem ca.1 a))
          (joined_pull_right cb.1 (headCut_mem cb.1 b)) hl.2.1 hr.2.1 ?_⟩
      · simpa [observation,corner,endpoint,Shows] using
          (joined_excludes_endpoint ca.1 cb.1 pu pv (x:=a.atPos 0) (x':=a.atPos a.last)
            (y:=b.atPos 0) (y':=b.atPos b.last))
      · intro k hk m hm ne
        have out : ¬(k+1=a.last ∧ m=0) := by omega
        simpa [observation,out,cell,Shows] using
          (joined_cell (A:=A) (B:=B) (u:=u) (v:=v) (x:=a.atPos k) (x':=a.atPos (k+1))
            (y:=b.atPos m) (y':=b.atPos (m+1)))
    · obtain ⟨u,memU,su⟩ := ca.2 (i+1) (by omega) (by omega)
      obtain ⟨v,memV,sv⟩ := cb.2 (j+1) (by omega) (by omega)
      refine ⟨assemble A B u v,assemble_tree ca.1 cb.1 (prefix_proper su (by omega) (by omega))
          (prefix_proper sv (by omega) (by omega)),?_,
        except_cross (assemble_pull_left ca.1 memU) (assemble_pull_right cb.1 memV) hl.2.1 hr.2.1 ?_⟩
      · simpa [observation,corner,cell,Shows] using assemble_prefix_missing ca.1.compatible cb.1.compatible su sv hi hj
      · intro k hk m hm ne
        by_cases c : k+1=a.last ∧ m=0
        · simpa [observation,c,endpoint,Shows] using assemble_prefix_endpoint (A:=A) (B:=B) su sv hi hj
        · simpa [observation,c,cell,Shows] using assemble_prefix_cell memU memV su sv hk hm ne

/-- The corner join is again a minimal definitive system on a caterpillar. -/
theorem compose_minimal (a : Order X) (b : Order Y) {A : Splits X} {B : Splits Y}
    {l : List (Quartet X)} {r : List (Quartet Y)} (hl : Minimal l A) (hr : Minimal r B)
    (ca : Caterpillar a A) (cb : Caterpillar b B) :
    let T := assemble A B (tailCut a) (headCut b)
    Minimal (system a b l r) T ∧ Caterpillar (mergeOrder a b) T := by
  obtain ⟨ht,pa,pb,ho⟩ := corner_data a b ca.1 cb.1
  have priv := private_key a b hl hr ca cb
  refine ⟨⟨?_,def_of_data hl.2.1 hr.2.1 ht pa pb ho,?_⟩,
    assemble_caterpillar ca cb (tailCut_prefix a) (headCut_prefix b)⟩
  · apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    let ks := keys l r a.last b.last
    have mki : ks[i] ∈ ks := List.getElem_mem _
    have mkj : ks[j] ∈ ks := List.getElem_mem _
    have diff := List.pairwise_iff_getElem.mp (key_nodup (p:=a.last) (q:=b.last) hl.1 hr.1) i j hi hj lt
    obtain ⟨_,_,bad,good⟩ := priv ks[i] (mem_keys.mp mki)
    exact fun eq => bad (eq ▸ good ks[j] (mem_keys.mp mkj) (Ne.symm diff))
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    obtain ⟨U,hU,bad,good⟩ := priv k (mem_keys.mp hk)
    refine ⟨U,hU,bad,?_⟩
    intro r hr ne
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact good z (mem_keys.mp hz) (fun eq => ne (eq ▸ rfl))

omit [DecidableEq X] [DecidableEq Y] in
theorem system_distinct (a : Order X) (b : Order Y) {l : List (Quartet X)} {r : List (Quartet Y)}
    (hl : ∀ x ∈ l, x.Distinct) (hr : ∀ y ∈ r, y.Distinct) :
    ∀ z ∈ system a b l r, z.Distinct := by
  intro z hz
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
  have hk := mem_keys.mp hk
  have ha := a.long; have hb := b.long
  cases k with
  | left x => simpa [observation,Quartet.map,Quartet.Distinct] using hl x hk
  | right x => simpa [observation,Quartet.map,Quartet.Distinct] using hr x hk
  | cell i j =>
    obtain ⟨hi,hj⟩ := hk
    have ai : a.atPos i ≠ a.atPos (i+1) := fun e => by have := a.injective _ (by omega) _ (by omega) e; omega
    have bj : b.atPos j ≠ b.atPos (j+1) := fun e => by have := b.injective _ (by omega) _ (by omega) e; omega
    have a0 : a.atPos 0 ≠ a.atPos a.last := fun e => by have := a.injective _ (by omega) _ (by omega) e; omega
    have b0 : b.atPos 0 ≠ b.atPos b.last := fun e => by have := b.injective _ (by omega) _ (by omega) e; omega
    simp [observation]
    split <;> simp [Quartet.Distinct,cell,endpoint,ai,bj,a0,b0]

theorem realized_join (m n x y : Nat) (_ : 3 ≤ m) (_ : 3 ≤ n) (u : Realized m x) (v : Realized n y) :
    Realized (m+n) (x+y+(m-1)*(n-1)) := by
  obtain ⟨X,dx,a,l,A,rfl,rfl,hl,ca,dl⟩ := u
  obtain ⟨Y,dy,b,r,B,rfl,rfl,hr,cb,dr⟩ := v
  letI := dx
  letI := dy
  obtain ⟨hQ,hT⟩ := compose_minimal a b hl hr ca cb
  refine ⟨X ⊕ Y,inferInstance,mergeOrder a b,system a b l r,_,?_,?_,hQ,hT,system_distinct a b dl dr⟩
  · change a.last+1+b.last+1 = _
    omega
  · simp [system_length]

end LargeMinimalQuartets.Grid
