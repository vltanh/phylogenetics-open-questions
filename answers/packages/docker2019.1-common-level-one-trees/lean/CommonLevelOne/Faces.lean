module

public import CommonLevelOne.FaceDefs
public import CommonLevelOne.Clusters

@[expose] public section

namespace CommonLevelOne

variable {α V I : Type} [DecidableEq α]

theorem Tree.laminar {C D : Finset α} {t : Tree α} (ht : t.leaves.Nodup)
    (hc : Tree.Clade C t) (hd : Tree.Clade D t) : ¬ Crossing C D := by
  intro cross
  apply cross
  induction t with
  | leaf a =>
    change C = {a} at hc
    change D = {a} at hd
    simp [hc,hd]
  | fork l r il ir =>
    obtain ⟨hl,hr,dis⟩ := (Tree.wf_fork l r).mp ht
    have hD := (Tree.clade_bounds hd).2
    have hC := (Tree.clade_bounds hc).2
    rw [Tree.taxa_fork] at hD hC
    rcases hc with h | h | h
    · exact Or.inr (Or.inl (h ▸ hD))
    · rcases hd with k | k | k
      · exact Or.inl (k ▸ hC)
      · exact il hl h k
      · exact Or.inr (Or.inr (dis.mono (Tree.clade_bounds h).2 (Tree.clade_bounds k).2))
    · rcases hd with k | k | k
      · exact Or.inl (k ▸ hC)
      · exact Or.inr (Or.inr (dis.symm.mono (Tree.clade_bounds h).2 (Tree.clade_bounds k).2))
      · exact ir hr h k

private theorem agree {N : Network α V} {L : Finset α → Atom V} (h : N.Encodes L)
    (C : Finset α) (σ τ : V → Bool) :
    (N.appears C σ ↔ N.appears C τ) ↔
      Atom.vertexValue σ (L C).vertex = Atom.vertexValue τ (L C).vertex := by
  rw [h,h,Atom.eval,Atom.eval]
  have bit : ∀ a b c : Bool,
      (Bool.xor a c = true ↔ Bool.xor b c = true) ↔ a = b := by decide
  exact bit _ _ _

theorem crossing_variable (N : Network α V) (valid : N.Valid)
    (L : Finset α → Atom V) (h : N.Encodes L)
    (C D : Finset α) (cross : Crossing C D)
    (mayC : ∃ σ, N.appears C σ) (mayD : ∃ σ, N.appears D σ) :
    (L C).vertex = (L D).vertex := by
  classical
  obtain ⟨σ,hc⟩ := mayC
  obtain ⟨τ,hd⟩ := mayD
  by_contra ne
  let ρ := fun v => if some v = (L C).vertex then σ v else τ v
  have c : N.appears C ρ := by
    apply ((agree h C ρ σ).mpr ?_).mpr hc
    cases he : (L C).vertex <;> simp [Atom.vertexValue,ρ,he]
  have d : N.appears D ρ := by
    apply ((agree h D ρ τ).mpr ?_).mpr hd
    cases he : (L D).vertex with
    | none => rfl
    | some v =>
      have neq : some v ≠ (L C).vertex := he ▸ Ne.symm ne
      simp [Atom.vertexValue,ρ,neq]
  exact Tree.laminar (Network.realized_valid _ valid ρ).2 c d cross

private theorem variable_occurs {N : Network α V} {L : Finset α → Atom V}
    (h : N.Encodes L) (C : Finset α) (σ τ : V → Bool)
    (diff : Atom.vertexValue σ (L C).vertex ≠ Atom.vertexValue τ (L C).vertex) :
    ∃ x, N.appears C x := by
  have k := mt (agree h C σ τ).mp diff
  by_contra! no
  exact k (iff_of_false (no σ) (no τ))

theorem share_projection (N₀ N : Network α V) (v₀ : N₀.Valid) (vn : N.Valid)
    (L₀ L : Finset α → Atom V) (h₀ : N₀.Encodes L₀) (h : N.Encodes L)
    (conn : ConnectedChanges L) (P : (V → Bool) → Prop)
    (supported : ∀ σ, P σ → ∃ τ, Tree.Iso (N₀.realize σ) (N.realize τ))
    (σ : V → Bool) (hs : P σ) (ρ : V → Bool) (mix : Projection P ρ) :
    ∃ τ, Tree.Iso (N₀.realize ρ) (N.realize τ) := by
  classical
  choose! τ hτ using supported
  let atC := fun x C => Atom.vertexValue x (L₀ C).vertex
  have eq (x) (hx : P x) (C) : N₀.appears C x ↔ N.appears C (τ x) :=
    (Tree.iso_clades (Network.realized_valid _ v₀ x).2
      (Network.realized_valid _ vn (τ x)).2).mp (hτ x hx) C
  have test (x) (hx : P x) (C) : atC x C = atC σ C ↔
      Atom.vertexValue (τ x) (L C).vertex = Atom.vertexValue (τ σ) (L C).vertex := by
    unfold atC
    rw [← agree h₀,← agree h,eq x hx,eq σ hs]
  have witness (C) : ∃ x, P x ∧ atC ρ C = atC x C := by
    unfold atC
    cases (L₀ C).vertex with
    | none => exact ⟨σ,hs,rfl⟩
    | some v => exact mix v
  let fixed := fun C => atC ρ C = atC σ C
  have constant (v : V) (C D) (hc : (L C).vertex = some v) (hd : (L D).vertex = some v)
      (cross : Crossing C D) : fixed C ↔ fixed D := by
    have equiv (x) (hx : P x) : atC x C = atC σ C ↔ atC x D = atC σ D := by
      rw [test x hx C,test x hx D,hc,hd]
    by_cases varies : ∃ x, P x ∧ atC x C ≠ atC σ C
    · obtain ⟨x,hx,hdiff⟩ := varies
      have same := crossing_variable N₀ v₀ L₀ h₀ C D cross
        (variable_occurs h₀ C x σ hdiff)
        (variable_occurs h₀ D x σ (mt (equiv x hx).mpr hdiff))
      simp only [fixed,atC,same]
    · push Not at varies
      obtain ⟨x,hx,ex⟩ := witness C
      obtain ⟨y,hy,ey⟩ := witness D
      exact iff_of_true (ex.trans (varies x hx)) (ey.trans ((equiv y hy).mp (varies y hy)))
  let same := fun v => ∀ C, (L C).vertex = some v → fixed C
  let out := fun v => if same v then τ σ v else !(τ σ v)
  refine ⟨out,(Tree.iso_clades (Network.realized_valid _ v₀ ρ).2
    (Network.realized_valid _ vn out).2).mpr ?_⟩
  intro C
  obtain ⟨x,hx,ex⟩ := witness C
  refine ((agree h₀ C ρ x).mpr ex).trans ((eq x hx C).trans ((agree h C _ _).mpr ?_))
  cases he : (L C).vertex with
  | none => rfl
  | some v =>
    have hc : same v ↔ fixed C :=
      ⟨fun f => f C he, fun f D hd => (conn v fixed (constant v) C D he hd).mp f⟩
    have bit : same v ↔ τ x v = τ σ v := by
      rw [hc]
      unfold fixed
      rw [ex,test x hx C,he]
      rfl
    change τ x v = out v
    by_cases hs : same v
    · simpa [out,hs] using bit.mp hs
    · have ne := mt bit.mpr hs
      have rule : ∀ p q : Bool, p ≠ q → p = !q := by decide
      simpa [out,hs] using rule _ _ ne

theorem shared_face (N₀ : Network α V) (N : I → Network α V) (v₀ : N₀.Valid)
    (vn : ∀ i, (N i).Valid) (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (h₀ : N₀.Encodes L₀) (h : ∀ i, (N i).Encodes (L i))
    (conn : ∀ i, ConnectedChanges (L i))
    (σ : V → Bool) (hs : Shared N₀ N σ) (ρ : V → Bool) :
    Shared N₀ N ρ ↔ Projection (Shared N₀ N) ρ := by
  constructor
  · exact fun x _ => ⟨ρ,x,rfl⟩
  · exact fun mix i => share_projection N₀ (N i) v₀ (vn i) L₀ (L i) h₀ (h i)
      (conn i) _ (fun _ hx => hx i) σ hs ρ mix

private theorem crosses_bare {P A Z C : Finset α} (pn : P.Nonempty)
    (zn : Z.Nonempty) (az : Disjoint A Z) (bare : Bare P A C) :
    Crossing C (P ∪ Z) := by
  obtain ⟨p,hp⟩ := pn
  obtain ⟨z,hz⟩ := zn
  obtain ⟨pc,ca,np⟩ := bare
  rintro (sub | sub | dis)
  · apply np
    intro x hx
    exact (Finset.mem_union.mp (sub hx)).resolve_right
      (Finset.disjoint_left.mp az (ca hx))
  · exact Finset.disjoint_left.mp az (ca (sub (Finset.mem_union_right P hz))) hz
  · exact Finset.disjoint_left.mp dis (pc hp) (Finset.mem_union_left Z hp)

private theorem crosses_joined {P A Z Q B C : Finset α} (pn : P.Nonempty) (pa : P ⊆ A)
    (qn : Q.Nonempty) (qb : Q ⊆ B) (zn : Z.Nonempty) (az : Disjoint A Z)
    (bz : Disjoint B Z) (ab : Disjoint A B) (join : Joined P A Z C) :
    Crossing C (Q ∪ Z) := by
  obtain ⟨p,hp⟩ := pn
  obtain ⟨q,hq⟩ := qn
  obtain ⟨z,hz⟩ := zn
  obtain ⟨pc,ca⟩ := join
  rintro (sub | sub | dis)
  · rcases Finset.mem_union.mp (sub (pc (Finset.mem_union_left Z hp))) with h | h
    · exact Finset.disjoint_left.mp ab (pa hp) (qb h)
    · exact Finset.disjoint_left.mp az (pa hp) h
  · rcases Finset.mem_union.mp (ca (sub (Finset.mem_union_left Z hq))) with h | h
    · exact Finset.disjoint_left.mp ab h (qb hq)
    · exact Finset.disjoint_left.mp bz (qb hq) h
  · exact Finset.disjoint_left.mp dis (pc (Finset.mem_union_right P hz))
      (Finset.mem_union_right Q hz)

private theorem crosses_total {P A Z C : Finset α} (pn : P.Nonempty) (pa : P ⊆ A)
    (zn : Z.Nonempty) (az : Disjoint A Z) (join : Joined P A Z C) (miss : ¬ A ⊆ C) :
    Crossing C A := by
  obtain ⟨p,hp⟩ := pn
  obtain ⟨z,hz⟩ := zn
  rintro (sub | sub | dis)
  · exact Finset.disjoint_left.mp az (sub (join.1 (Finset.mem_union_right P hz))) hz
  · exact miss sub
  · exact Finset.disjoint_left.mp dis (join.1 (Finset.mem_union_left Z hp)) (pa hp)

theorem gall_connected (L : Finset α → Atom V) (shape : GallClades L) :
    ConnectedChanges L := by
  intro v p cross C D hc hd
  obtain empty | ⟨P,A,Z,pn,pa,zn,az,primary,form⟩ := shape v
  · exact (empty C hc).elim
  suffices all : ∀ E, (L E).vertex = some v → (p E ↔ p (P ∪ Z)) from
    (all C hc).trans (all D hd).symm
  intro E he
  rcases form with ⟨whole,single⟩ | ⟨Q,B,qn,qb,ab,bz,second,both⟩
  · have bareA : Bare P A A :=
      (single A whole).resolve_right (fun h => h.2 (Finset.Subset.refl _))
    have center := cross _ _ whole primary (crosses_bare pn zn az bareA)
    rcases single E he with bare | ⟨join,miss⟩
    · exact cross _ _ he primary (crosses_bare pn zn az bare)
    · exact (cross _ _ he whole (crosses_total pn pa zn az join miss)).trans center
  · have adjacent := crosses_joined (C := Q ∪ Z) qn qb pn pa zn bz az ab.symm
    have center := cross _ _ second primary
      (adjacent ⟨Finset.Subset.refl _,Finset.union_subset_union qb (Finset.Subset.refl _)⟩)
    rcases both E he with a | b | c | d
    · exact cross _ _ he primary (crosses_bare pn zn az a)
    · exact (cross _ _ he second (crosses_joined pn pa qn qb zn az bz ab b)).trans center
    · exact (cross _ _ he second (crosses_bare qn zn bz c)).trans center
    · exact cross _ _ he primary (crosses_joined qn qb pn pa zn bz az ab.symm d)

theorem gall_face (N₀ : Network α V) (N : I → Network α V) (v₀ : N₀.Valid)
    (vn : ∀ i, (N i).Valid) (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (h₀ : N₀.Encodes L₀) (h : ∀ i, (N i).Encodes (L i))
    (shape : ∀ i, GallClades (L i))
    (σ : V → Bool) (hs : Shared N₀ N σ) (ρ : V → Bool) :
    Shared N₀ N ρ ↔ Projection (Shared N₀ N) ρ := by
  exact shared_face N₀ N v₀ vn L₀ L h₀ h (fun i => gall_connected _ (shape i)) σ hs ρ

end CommonLevelOne
