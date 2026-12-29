module

public import RFOrder.ReconDefs
public import RFOrder.Time

@[expose] public section

namespace RFOrder

open Finset Relation

theorem cover_paths {V L : Type} [Fintype V] (G : Net V L) (x y : V) :
    ReflTransGen (cover G) x y ↔ reach G x y := by
  constructor
  · intro p
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans e.1
  · suffices ∀ k a b, size G a - size G b < k → reach G a b →
        ReflTransGen (cover G) a b by exact this _ _ _ (Nat.lt_succ_self _)
    intro k
    induction k with
    | zero => intro a b h;omega
    | succ k ih =>
      intro a b small ab
      by_cases eq : a = b
      · subst b;exact .refl
      by_cases edge : cover G a b
      · exact .single edge
      have mid : ¬ ∀ z, reach G a z → reach G z b → a = z ∨ z = b :=
        fun h => edge ⟨ab,eq,h⟩
      push Not at mid
      obtain ⟨z,az,zb,ne,nz⟩ := mid
      have h := smaller G a z az ne
      have l := smaller G z b zb nz
      exact (ih _ _ (by omega) az).trans (ih _ _ (by omega) zb)

private lemma weak_cover {V L : Type} [Fintype V] {G : Net V L} {h : V → Prop}
    {t : V → ℕ} (law : ClockCover G h t) {x y : V} (p : reach G x y) : t x ≤ t y := by
  have path := (cover_paths G _ _).mpr p
  clear p
  induction path with
  | refl => exact le_rfl
  | @tail u v _ c ih =>
    by_cases hv : h v
    · exact ih.trans ((law _ _ c).1 hv).le
    · exact ih.trans ((law _ _ c).2 hv).le

theorem equal_times {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop)
    (t : V → ℕ) (law : ClockCover G h t) (x y : V) (p : reach G x y) :
    t x = t y ↔ ∀ z, Strict G x z → reach G z y → h z := by
  constructor
  · intro eq z xz zy
    obtain ⟨v,pv,e⟩ := ((cover_paths G _ _).mpr xz.1).cases_tail.resolve_left (Ne.symm xz.2)
    have a := weak_cover law ((cover_paths G _ _).mp pv)
    have b := weak_cover law zy
    by_contra hz
    have lt := (law _ _ e).2 hz
    omega
  · intro all
    have path := (cover_paths G _ _).mpr p
    clear p
    induction path with
    | refl => rfl
    | @tail u v prev c ih =>
      have xu := (cover_paths G _ _).mp prev
      have ne : x ≠ v := by
        intro e
        exact c.2.1 (G.anti u v c.1 (e ▸ xu))
      exact (ih (fun z hz pz => all z hz (pz.trans c.1))).trans
        ((law u v c).1 (all v ⟨xu.trans c.1,ne⟩ .refl))

theorem shortcut_head {V L : Type} (G : Net V L) (x y : V) (e : extra G x y) :
    hybrid G y := by
  by_contra nothybrid
  apply e.2
  refine ⟨.single e.1,G.proper _ _ e.1,?_⟩
  intro z xz zy
  by_cases h : z = y
  · exact .inr h
  obtain ⟨u,zu,uy⟩ := lastStep G z y zy h
  by_cases eq : x = u
  · subst u
    exact .inl (G.anti _ _ xz zu)
  exact (nothybrid ⟨x,u,e.1,uy,eq⟩).elim

theorem cover_exits {V L : Type} [Fintype V] (G : Net V L) (tc : treeChild G)
    (r : reduced G) (t : V → ℕ) (law : timeLaw G t) : SplitEvents G (hybrid G) := by
  have child (x) : (∃ i, G.tip i = x) ∨ ∃ y, cover G x y ∧ ¬ hybrid G y := by
    rcases tc x with tip|⟨y,xy,ny⟩
    · exact .inl tip
    · exact .inr ⟨y,by_contra fun miss => ny (shortcut_head G _ _ ⟨xy,miss⟩),ny⟩
  refine ⟨child,?_⟩
  rintro x ⟨z,edge,only⟩
  have arc := coverArc _ _ _ edge
  rcases child x with ⟨i,rfl⟩|⟨y,c,hy⟩
  · exact (G.proper _ _ arc (G.terminal i z edge.1)).elim
  have eq := only y c
  subst y
  by_contra hx
  apply r x _ (fun u v a b => by_contra fun ne => hx ⟨u,v,a,b,ne⟩)
  refine ⟨z,arc,?_⟩
  intro w aw
  by_cases hw : cover G x w
  · exact only _ hw
  have tight := (law _ _ aw).1 (shortcut_head G _ _ ⟨aw,hw⟩)
  have lt := (law x z arc).2 hy
  rcases ((cover_paths G _ _).mpr (.single aw)).cases_head with e|⟨u,h,p⟩
  · exact (G.proper x w aw e).elim
  have p' := (cover_paths G _ _).mp p
  have le := clockPath G t law z w (only u h ▸ p')
  omega

end RFOrder
