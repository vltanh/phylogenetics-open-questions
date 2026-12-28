module

public import HybridBudget.Equivalence

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {P Q R W U : Profile} {A B : Finset ℕ} {i j l : ℕ} {f g : Equiv.Perm ℕ}

lemma laminar (d : Dense T X) (a : A ⊆ X) (b : B ⊆ X)
    (p : SNSet T A) (q : SNSet T B) : Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  by_contra! bad
  obtain ⟨x,xa,xb⟩ := not_disjoint_iff.mp bad.1
  obtain ⟨y,ya,yb⟩ := not_subset.mp bad.2.1
  obtain ⟨z,zb,za⟩ := not_subset.mp bad.2.2
  have v : (Triplet.mk x y z).valid X :=
    ⟨a xa,a ya,b zb,fun (e : x=y) => yb (e ▸ xb),fun (e : x=z) => za (e ▸ xa),fun (e : y=z) => za (e ▸ ya)⟩
  rcases d.2 _ v with h|h|h
  · exact yb ((q _ h).1 ⟨xb,zb⟩)
  · exact za ((p _ h).1 ⟨xa,ya⟩)
  exact za ((p _ h).1 ⟨ya,xa⟩)

lemma Eligible.chain (a : Eligible P A i) (b : Eligible P B j) (ab : A ⊆ B) :
    Eligible P B (retract A i j) := by
  let z := retract A i j
  have inside : z ∈ B := by
    by_cases m : j ∈ A
    · simpa [z,retract,m] using ab a.dom.1
    simpa [z,retract,m] using b.dom.1
  refine ⟨b.sub,b.size,b.sn,⟨inside,?_⟩,b.tree⟩
  intro t p cases
  have v := b.dom.2 t p cases
  have diff : ¬ ((t.rename (retract B j)).left ∈ A ∧ (t.rename (retract B j)).right ∈ A) := by
    rintro ⟨l,r⟩
    have retained {x} (d : retract B j x ∈ A) : x ∈ B := by
      by_contra n
      exact n (ab (by simpa [retract,n] using d))
    rcases cases with s|s|s
    · exact s.2.1 (retained r)
    · exact s.1 (retained l)
    exact s.1 (retained l)
  have seq (x) : retract A i (if x ∈ B then j else x) = retract B z x := by
    by_cases m : x ∈ B
    · simp [z,retract,m]
    have n : x ∉ A := fun q => m (ab q)
    simp [retract,m,n]
  change Demands _ (t.rename (retract B z))
  simpa only [Triplet.rename,seq] using (a.dom.rename a.sn v diff)

lemma exchange (a : i ∈ A) (b : j ∈ A) (p : l ∈ reduced X A i) :
    Equiv.swap i j l = retract A j l := by
  rcases mem_reduced.mp p with rfl|q
  · simp [retract,a]
  have e : l ≠ i := fun s => q.2 (s.symm ▸ a)
  have g : l ≠ j := fun s => q.2 (s.symm ▸ b)
  exact (Equiv.swap_apply_of_ne_of_ne e g).trans (by simp [retract,q.2])

lemma swap_mem (a : i ∈ A) (b : j ∈ A) (p : l ∈ reduced X A i) :
    Equiv.swap i j l ∈ reduced X A j := by
  rw [exchange a b p]
  rcases mem_reduced.mp p with rfl|q
  · simp [retract,a]
  exact retract_mem q.1

lemma move_demand (a : i ∈ A) (b : Eligible P A j)
    (v : t.valid (reduced P.1 A i))
    (e : Demands P.2 t) : Demands P.2 (t.rename (Equiv.swap i j)) := by
  have diff : ¬ (t.left ∈ A ∧ t.right ∈ A) := by
    rintro ⟨l,r⟩
    have u := (mem_reduced.mp v.1).resolve_right (fun p => p.2 l)
    have w := (mem_reduced.mp v.2.1).resolve_right (fun p => p.2 r)
    exact v.2.2.2.1 (u.trans w.symm)
  simp only [Triplet.rename,exchange a b.dom.1 v.1,exchange a b.dom.1 v.2.1,
    exchange a b.dom.1 v.2.2.1]
  exact b.dom.rename b.sn e diff

lemma siblings (a : Eligible P A i) (b : Eligible P A j) :
    Similar (shrink P A i) (shrink P A j) := by
  have labels (x) : x ∈ reduced P.1 A i ↔ Equiv.swap i j x ∈ reduced P.1 A j := by
    refine ⟨swap_mem a.dom.1 b.dom.1,fun z => ?_⟩
    simpa [Equiv.swap_comm j i] using swap_mem b.dom.1 a.dom.1 z
  refine ⟨Equiv.swap i j,labels,?_⟩
  intro t v
  have z := (valid_rename labels t).mpr v
  refine (demand_restrict v).trans (Iff.trans ?_ (demand_restrict z).symm)
  refine ⟨move_demand a.dom.1 b v,fun p => ?_⟩
  simpa [Equiv.swap_comm j i,Triplet.rename] using move_demand b.dom.1 a z p

lemma Eligible.limit (b : Eligible P B j) (_sub : Y ⊆ P.1) (e : j ∈ Y)
    (size : 2 ≤ (B ∩ Y).card) : Eligible (Y,restrictTable P.2 Y) (B ∩ Y) j := by
  have sn : SNSet (restrictTable P.2 Y) (B ∩ Y) := by
    intro t d
    obtain ⟨l,r,o,_⟩ := d.valid (restricted P.2 Y)
    simp only [mem_inter,l,r,o,and_true]
    exact b.sn t d.from_restrict
  have member := mem_inter.mpr ⟨b.dom.1,e⟩
  refine ⟨inter_subset_right,size,sn,⟨member,?_⟩,?_⟩
  · intro t p cases
    have v := p.valid (restricted P.2 Y)
    have no : ¬ (t.left ∈ B ∩ Y ∧ t.right ∈ B ∩ Y) := by
      rintro ⟨l,r⟩
      rcases cases with q|q|q
      · exact q.2.1 r
      · exact q.1 l
      exact q.1 l
    have valid := (sn.distinct member p v no).subset (reduced_sub inter_subset_right member)
    apply (demand_restrict valid).mpr
    simp only [mem_inter,v.1,v.2.1,v.2.2.1,and_true] at cases
    simpa [Triplet.rename,retract,v.1,v.2.1,v.2.2.1] using b.dom.2 _ p.from_restrict cases
  have q := restrictWitness (restricted P.2 B) inter_subset_left ⟨j,member⟩ b.tree
  rw [restr_restr inter_subset_left] at q
  change Feasible _ (restrictTable (restrictTable P.2 Y) _) 0 0
  rwa [restr_restr inter_subset_right]

lemma Eligible.follow (d : Dense P.2 P.1) (b : Eligible P B j) (sub : Y ⊆ P.1) (e : j ∈ Y) :
    Path Reduces (Y,restrictTable P.2 Y) (reduced Y B j,restrictTable P.2 (reduced Y B j)) := by
  have member := mem_inter.mpr ⟨b.dom.1,e⟩
  by_cases large : 2 ≤ (B ∩ Y).card
  · have eq : reduced Y (B ∩ Y) j = reduced Y B j := by
      ext x
      by_cases p : x ∈ Y <;> simp [p]
    have q := (b.limit sub e large).step (d.restrict sub)
    unfold shrink at q
    dsimp only at q
    rw [restr_restr (reduced_sub inter_subset_right member),eq] at q
    exact .single q
  have eq : reduced Y B j = Y := by
    ext x
    rw [mem_reduced]
    refine ⟨fun q => q.elim (fun t => t.symm ▸ e) And.left,fun p => ?_⟩
    by_cases r : x ∈ B
    · exact .inl (card_le_one_iff.mp (show (B ∩ Y).card ≤ 1 by omega)
        (mem_inter.mpr ⟨r,p⟩) member)
    exact .inr ⟨p,r⟩
  rw [eq]

def Coalesce (P Q : Profile) : Prop :=
  ∃ U W, Path Reduces P U ∧ Path Reduces Q W ∧ Similar U W

lemma Coalesce.symm (h : Coalesce P Q) : Coalesce Q P := by
  obtain ⟨U,W,g,k,s⟩ := h
  exact ⟨W,U,k,g,s.symm⟩

lemma nested (d : Dense P.2 P.1) (a : Eligible P A i) (b : Eligible P B j) (ab : A ⊆ B) :
    Coalesce (shrink P A i) (shrink P B j) := by
  let z := retract A i j
  have e : z ∈ reduced P.1 A i := retract_mem (b.sub b.dom.1)
  have eq : reduced (reduced P.1 A i) B z = reduced P.1 B z := by
    ext l
    simp only [mem_reduced]
    constructor
    · rintro (u|⟨v,w⟩)
      · exact .inl u
      exact .inr ⟨reduced_sub a.sub a.dom.1 (mem_reduced.mpr v),w⟩
    rintro (u|⟨v,w⟩)
    · exact .inl u
    exact .inr ⟨.inr ⟨v,fun p => w (ab p)⟩,w⟩
  have m := a.chain b ab
  have s := m.follow d (reduced_sub a.sub a.dom.1) e
  rw [eq] at s
  exact ⟨_,_,s,.refl,siblings m b⟩

lemma disjoint_steps (d : Dense P.2 P.1) (a : Eligible P A i) (b : Eligible P B j)
    (dis : Disjoint A B) : Coalesce (shrink P A i) (shrink P B j) := by
  have n : i ∉ B := disjoint_left.mp dis a.dom.1
  have m : j ∉ A := disjoint_left.mp dis.symm b.dom.1
  have first := b.follow d (reduced_sub a.sub a.dom.1) (reduced_outer (b.sub b.dom.1) m)
  have last := a.follow d (reduced_sub b.sub b.dom.1) (reduced_outer (a.sub a.dom.1) n)
  have eq : reduced (reduced P.1 A i) B j = reduced (reduced P.1 B j) A i := by
    ext l
    by_cases x : l = i
    · subst l;simp [n]
    by_cases y : l = j
    · subst l;simp [m]
    simp [x,y,and_left_comm,and_comm]
  rw [eq] at first
  exact ⟨_,_,first,last,Similar.refl _⟩

lemma diamond (d0 : Dense P.2 P.1) (p : Reduces P Q) (q : Reduces P R) : Coalesce Q R := by
  obtain ⟨A,i,a,rfl⟩ := p.cut
  obtain ⟨B,j,b,rfl⟩ := q.cut
  rcases laminar d0 a.sub b.sub a.sn b.sn with d|d|d
  · exact disjoint_steps d0 a b d
  · exact nested d0 a b d
  exact (nested d0 b a d).symm

lemma common_terminal (h : Coalesce P Q) (d : Dense P.2 P.1) (e : Dense Q.2 Q.1) :
    ∃ U W, Path Reduces P U ∧ Path Reduces Q W ∧ Irreducible U ∧ Irreducible W ∧ Similar U W := by
  obtain ⟨A,B,p,q,f,v⟩ := h
  obtain ⟨U,a,i⟩ := terminal A
  obtain ⟨W,b,t⟩ := v.path (chain_dense e q) a
  exact ⟨U,W,p.trans a,q.trans b,i,t.terminal (chain_dense d (p.trans a)) i,f,t⟩

lemma confluent (d : Dense P.2 P.1) (a : Path Reduces P Q) (b : Path Reduces P R)
    (u : Irreducible Q) (v : Irreducible R) : Similar Q R := by
  induction eq : P.1.card using Nat.strong_induction_on generalizing P Q R with
  | ind n ih =>
    rcases a.cases_head with rfl|⟨A,p,t⟩
    · rcases b.cases_head with rfl|⟨B,s,_⟩
      · exact Similar.refl _
      exact (u _ s).elim
    rcases b.cases_head with rfl|⟨B,s,w⟩
    · exact (v _ p).elim
    obtain ⟨U,W,m,k,x,y,z⟩ := common_terminal (diamond d p s) p.dense s.dense
    exact (ih _ (p.decrease.trans_eq eq) p.dense t m u x rfl).trans
      (z.trans (ih _ (s.decrease.trans_eq eq) s.dense k w y v rfl))

theorem uniqueCore {P Q R : Profile}
    (hd : Dense P.2 P.1)
    (hQ : Relation.ReflTransGen Reduces P Q) (hR : Relation.ReflTransGen Reduces P R)
    (hiQ : Irreducible Q) (hiR : Irreducible R) :
    ProfileIso Q R := by
  exact (confluent hd hQ hR hiQ hiR).iso

end HybridBudget
