module

public import ReflectiveLevel.Frame

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}

def Bypass (E : V → V → Prop) (x a b : V) :=
  a ≠ x ∧ b ≠ x ∧ (E a b ∨ E a x ∧ E x b)

structure Drop (E : V → V → Prop) (x : V) : Prop where
  one : One (E x)
  pin : ∀ ⦃v⦄, E x v → One (Inp E x)

lemma Drop.sub (d : Drop E x) (f : Part F E) : Drop F x :=
  ⟨d.one.sub fun _ e => f e,fun _ e => (d.pin (f e)).sub fun _ t => f t⟩

lemma bypass_pos (e : Bypass E x u v) : TransGen E u v := by
  rcases e.2.2 with h|⟨p,q⟩
  · exact .single h
  exact .tail (.single p) q

lemma bypass_back (p : Path (Bypass E x) u v) : Path E u v :=
  path_map (f:=id) (fun _ _ e => (bypass_pos e).to_reflTransGen) p

lemma bypass_free (d : Free E) : Free (Bypass E x) := by
  intro v p
  have gen {a b : V} (q : TransGen (Bypass E x) a b) : TransGen E a b := by
    induction q with
    | single e => exact bypass_pos e
    | tail _ e ih => exact ih.trans (bypass_pos e)
  exact d v (gen p)

lemma bypass_path (p : Path E u v) (ux : u ≠ x) (vx : v ≠ x) :
    Path (Bypass E x) u v := by
  suffices Path (Bypass E x) u v ∨ v = x ∧ ∃ y, Path (Bypass E x) u y ∧ y ≠ x ∧ E y x from
    this.resolve_right (fun t => vx t.1)
  clear vx
  induction p with
  | refl => exact .inl .refl
  | @tail b c p e ih =>
    by_cases bx : b = x
    · subst b
      rcases ih with h|⟨_,y,r,ne,yx⟩
      · rcases h.cases_tail with eq|⟨_,_,z⟩
        · exact (ux eq.symm).elim
        exact (z.2.1 rfl).elim
      by_cases cx : c = x
      · exact .inr ⟨cx,y,r,ne,yx⟩
      exact .inl (.tail r ⟨ne,cx,.inr ⟨yx,e⟩⟩)
    have h := ih.resolve_right (fun t => bx t.1)
    by_cases cx : c = x
    · exact .inr ⟨cx,b,h,bx,cx ▸ e⟩
    exact .inl (.tail h ⟨bx,cx,.inl e⟩)

lemma bypass_part (f : Part E F) : Part (Bypass E x) (Bypass F x) := by
  rintro u v ⟨p,q,h|⟨a,b⟩⟩
  · exact ⟨p,q,.inl (f h)⟩
  exact ⟨p,q,.inr ⟨f a,f b⟩⟩

lemma unique_from_root (g : Frame E ρ) (one : One (E ρ)) (e : E ρ v) (d : E u v) :
    u = ρ := by
  rcases (g.start d).cases_head with eq|⟨z,t,p⟩
  · exact eq.symm
  have eq := one t e
  subst z
  exact (dag_edge g.dag d p).elim

lemma sel_bypass (g : Frame E ρ) (d : Drop E x) (s : Sel E S) :
    Sel (Bypass E x) (Bypass S x) := by
  refine ⟨bypass_part s.sub,?_,?_⟩
  · rintro u v ⟨ux,vx,h⟩
    have e : ∃ p, S p v := h.elim (fun z => s.enter z) (fun t => s.enter t.2)
    obtain ⟨p,pv⟩ := e
    by_cases px : p = x
    · subst p
      have inc : ∃ q, E q x := by
        rcases h with uv|⟨ux,_⟩
        · rcases (g.start (s.sub pv)).cases_tail with eq|⟨q,_,a⟩
          · subst x
            exact (ux (unique_from_root g d.one (s.sub pv) uv)).elim
          exact ⟨q,a⟩
        exact ⟨u,ux⟩
      obtain ⟨q,qx⟩ := inc
      obtain ⟨w,wq⟩ := s.enter qx
      exact ⟨w,dag_ne g.dag (s.sub wq),vx,.inr ⟨wq,pv⟩⟩
    exact ⟨p,px,vx,.inl pv⟩
  rintro u v w ⟨ux,_,e|⟨a,b⟩⟩ ⟨wx,_,f|⟨c,t⟩⟩
  · exact s.one e f
  · exact (ux (s.one e t)).elim
  · exact (wx (s.one f b)).elim
  exact s.one a c

lemma shown_bypass {i j k : X} (g : Frame E ρ) (d : Drop E x) (h : Shown E L i j k)
    (l : L i ≠ x) (r : L j ≠ x) : Shown (Bypass E x) L i j k := by
  obtain ⟨dt,S,s,u,a,b,c⟩ := h
  refine ⟨dt,_,sel_bypass g d s,?_⟩
  by_cases eq : u = x
  · subst u
    rcases a.cases_head with q|⟨y,xy,ya⟩
    · exact (l q.symm).elim
    rcases b.cases_head with q|⟨z,xz,zb⟩
    · exact (r q.symm).elim
    have yz := d.one (s.sub xy) (s.sub xz)
    subst z
    have ne := (dag_ne g.dag (s.sub xy)).symm
    exact ⟨y,bypass_path ya ne l,bypass_path zb ne r,fun p => c (.head xy (bypass_back p))⟩
  exact ⟨u,bypass_path a eq l,bypass_path b eq r,fun p => c (bypass_back p)⟩

lemma move_counts {P Q A : V → Prop}
    (h : ∀ ⦃u⦄, Q u → u ≠ x ∧ (P u ∨ P x ∧ A u)) (one : P x → One A) :
    (One P → One Q) ∧ (Two P → Two Q) := by
  classical
  let f (u : V) := if P u then u else x
  have hf {u} (p : Q u) : P (f u) := by
    dsimp [f]
    split
    · assumption
    next n => exact ((h p).2.resolve_left n).1
  have inj {u v} (p : Q u) (q : Q v) (e : f u = f v) : u = v := by
    simp only [f] at e
    split at e <;> split at e
    · exact e
    · exact ((h p).1 e).elim
    · exact ((h q).1 e.symm).elim
    next a b =>
      obtain ⟨t,r⟩ := (h p).2.resolve_left a
      exact one t r ((h q).2.resolve_left b).2
  exact ⟨fun hp _ _ p q => inj p q (hp (hf p) (hf q)),fun hp _ _ _ p q r ne =>
    (hp (hf p) (hf q) (hf r) (fun e => ne (inj p q e))).imp (inj r p) (inj r q)⟩

lemma bypass_in (d : Drop E x) (v : V) :
    (One (Inp E v) → One (Inp (Bypass E x) v)) ∧
    (Two (Inp E v) → Two (Inp (Bypass E x) v)) :=
  move_counts (x:=x) (A:=Inp E x) (fun _ p => ⟨p.1,p.2.2.imp_right And.symm⟩)
    (fun e => d.pin e)

lemma bypass_out (d : Drop E x) (v : V) :
    (One (E v) → One (Bypass E x v)) ∧ (Two (E v) → Two (Bypass E x v)) :=
  move_counts (x:=x) (A:=E x) (fun _ p => ⟨p.2.1,p.2.2⟩) (fun _ => d.one)

lemma bypass_join (d : Drop E x) (j : Join (Bypass E x) v) : Join E v :=
  fun e => j ((bypass_in d v).1 e)

lemma mass_bypass [Fintype V] (d : Drop E x) : mass (Bypass E x) ≤ mass E :=
  card_le_card (fun _ h => mem_joins.mpr (bypass_join d (mem_joins.mp h)))

lemma real_bypass (g : Real E ρ L) (d : Drop E x) [Nonempty X]
    (hidden : ∀ i, L i ≠ x) :
    ∃ σ, σ ≠ x ∧ Path E ρ σ ∧ Real (Bypass E x) σ L := by
  have hex : ∃ σ, σ ≠ x ∧ Path E ρ σ ∧
      ∀ v, v ≠ x → Path E ρ v → Path (Bypass E x) σ v := by
    by_cases eq : ρ = x
    · subst ρ
      obtain ⟨a⟩ := ‹Nonempty X›
      rcases (g.route a).cases_head with e|⟨y,h,_⟩
      · exact (hidden a e.symm).elim
      have ne := (dag_ne g.dag h).symm
      refine ⟨y,ne,.single h,?_⟩
      intro v vx path
      rcases path.cases_head with e|⟨w,t,p⟩
      · exact (vx e.symm).elim
      have yw := d.one h t
      subst w
      exact bypass_path p ne vx
    exact ⟨ρ,eq,.refl,fun _ ne p => bypass_path p eq ne⟩
  obtain ⟨σ,sx,start,go⟩ := hex
  refine ⟨σ,sx,start,⟨⟨bypass_free g.dag,?_,fun v => (bypass_in d v).2 (g.pin v),
    fun v => (bypass_out d v).2 (g.pout v),
    fun v h => (bypass_out d v).1 (g.thin (bypass_join d h))⟩,
    fun a => go _ (hidden a) (g.route a),?_,
    fun h => (bypass_in d _).1 (g.tip h),g.inj⟩⟩
  · rintro u v ⟨p,_,e|⟨e,_⟩⟩ <;> exact go _ p (g.start e)
  rintro i v ⟨_,_,e|⟨e,_⟩⟩ <;> exact g.leaf i _ e

lemma Sel.eq (s : Sel E S) (r : Sel E R) (h : Part S R) : S = R := by
  funext u v
  apply propext
  refine ⟨fun e => h e,fun e => ?_⟩
  obtain ⟨a,f⟩ := s.enter (r.sub e)
  rw [r.one e (h f)]
  exact f

lemma lift_sel (f : Part F E) (h : ∀ ⦃u v⦄, E u v → ∃ w, F w v) :
    ∃ S, Sel E S ∧ Part S F := by
  obtain ⟨S,s⟩ := exists_sel F
  exact ⟨S,⟨fun _ _ e => f (s.sub e),fun _ _ e => (h e).elim (fun _ t => s.enter t),s.one⟩,s.sub⟩

lemma bypass_sel_lift (g : Frame E ρ) (d : Drop E x) (s : Sel (Bypass E x) S) :
    ∃ R, Sel E R ∧ S = Bypass R x := by
  classical
  let F (u v : V) := E u v ∧ ∀ a, S a v → u = if E a v then a else x
  have h : ∀ ⦃u v⦄, E u v → ∃ w, F w v := by
    intro u v e
    by_cases hv : ∃ a, S a v
    · obtain ⟨a,q⟩ := hv
      refine ⟨if E a v then a else x,?_,fun b p => ?_⟩
      · exact (show E (if E a v then a else x) v from by
          split
          · assumption
          next n => exact ((s.sub q).2.2.resolve_left n).2)
      rw [s.one p q]
    exact ⟨u,e,fun a p => (hv ⟨a,p⟩).elim⟩
  obtain ⟨R,r,p⟩ := lift_sel (show Part F E from fun _ _ a => a.1) h
  refine ⟨R,r,s.eq (sel_bypass g d r) ?_⟩
  intro u v e
  obtain ⟨ux,vx,b⟩ := s.sub e
  refine ⟨ux,vx,?_⟩
  obtain ⟨a,t⟩ := (show ∃ a, R a v from b.elim (fun e => r.enter e) (fun e => r.enter e.2))
  have eq := (p t).2 u e
  by_cases y : E u v
  · rw [ite_eq_left y] at eq
    exact .inl (eq ▸ t)
  rw [ite_eq_right y] at eq
  obtain ⟨i,j⟩ := b.resolve_left y
  obtain ⟨w,rw⟩ := r.enter i
  exact .inr ⟨d.pin j (r.sub rw) i ▸ rw,eq ▸ t⟩

lemma bypass_exact (g : Frame E ρ) (d : Drop E x) (h : ∀ i, L i ≠ x) :
    Shown (Bypass E x) L = Shown E L := by
  funext i j k
  apply propext
  refine ⟨?_,fun p => shown_bypass g d p (h i) (h j)⟩
  rintro ⟨dt,S,s,u,a,b,c⟩
  obtain ⟨R,r,eq⟩ := bypass_sel_lift g d s
  subst S
  have ne : u ≠ x := by
    rcases a.cases_head with eq|⟨v,e,_⟩
    · exact fun q => h _ (eq.symm.trans q)
    exact e.1
  exact ⟨dt,R,r,u,bypass_back a,bypass_back b,fun q => c (bypass_path q ne (h _))⟩

end ReflectiveLevel
