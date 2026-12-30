module

public import CommonLevelOne.Topology
public import CommonLevelOne.Main

@[expose] public section

namespace CommonLevelOne

namespace Tree

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem in_frame (x : α) (f : β → Finset α) (t : Tree β) :
    x ∈ frameSet f t ↔ ∃ i ∈ t.leaves, x ∈ f i := by
  simp [frameSet]

theorem bind_taxa (t : Tree β) (f : β → Tree α) :
    (t.bind f).taxa = frameSet (fun i => (f i).taxa) t := by
  induction t with
  | leaf i => simp [bind,frameSet,leaves]
  | fork l r il ir =>
    rw [bind,taxa_fork,il,ir]
    ext x
    simp only [Finset.mem_union,in_frame,leaves,List.mem_append]
    aesop

theorem bind_valid (t : Tree β) (f : β → Tree α)
    (ht : t.leaves.Nodup) (hf : ∀ i, (f i).leaves.Nodup)
    (hd : ∀ i j, i ≠ j → Disjoint (f i).taxa (f j).taxa) :
    (t.bind f).leaves.Nodup := by
  induction t with
  | leaf i => exact hf i
  | fork l r il ir =>
    obtain ⟨hl,hr,hlr⟩ := (wf_fork l r).mp ht
    refine (wf_fork _ _).mpr ⟨il hl,ir hr,?_⟩
    rw [bind_taxa,bind_taxa]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,hxi⟩ := (in_frame _ _ _).mp hx
    obtain ⟨j,hj,hxj⟩ := (in_frame _ _ _).mp hy
    have hne : i ≠ j := by
      rintro rfl
      exact Finset.disjoint_left.mp hlr (by simpa using hi) (by simpa using hj)
    exact Finset.disjoint_left.mp (hd i j hne) hxi hxj

theorem bind_clades (C : Finset α) (t : Tree β) (f : β → Tree α) :
    Clade C (t.bind f) ↔
      (∃ i ∈ t.leaves, Clade C (f i)) ∨ frameFork (fun i => (f i).taxa) C t := by
  induction t with
  | leaf i => simp [bind,leaves,frameFork]
  | fork l r il ir =>
    have hh := bind_taxa (.fork l r) f
    rw [bind,taxa_fork] at hh
    simp only [bind,Clade,hh,frameFork,il,ir,leaves,List.mem_append]
    aesop

theorem fork_spans (C : Finset α) (t : Tree β) (f : β → Finset α)
    (ht : t.leaves.Nodup) (hit : frameFork f C t) :
    ∃ i j, i ≠ j ∧ f i ⊆ C ∧ f j ⊆ C := by
  induction t with
  | leaf => contradiction
  | fork l r il ir =>
    obtain ⟨hl,hr,hlr⟩ := (wf_fork l r).mp ht
    rcases hit with he | h | h
    · obtain ⟨i,hi⟩ := taxa_nonempty l
      obtain ⟨j,hj⟩ := taxa_nonempty r
      have hne : i ≠ j := by rintro rfl; exact Finset.disjoint_left.mp hlr hi hj
      rw [he]
      refine ⟨i,j,hne,?_,?_⟩
      · intro a ha
        exact (in_frame _ _ _).mpr ⟨i,by simp [leaves,(mem_taxa _ _).mp hi],ha⟩
      · intro a ha
        exact (in_frame _ _ _).mpr ⟨j,by simp [leaves,(mem_taxa _ _).mp hj],ha⟩
    · exact il hl h
    · exact ir hr h

end Tree

namespace Network

variable {α V : Type} [DecidableEq α]

theorem realized_valid (N : Network α V) (valid : N.Valid) (σ : V → Bool) :
    (N.realize σ).taxa = N.labels ∧ (N.realize σ).leaves.Nodup := by
  induction N with
  | leaf x => simp [realize, labels, Tree.leaves]
  | node k v f0 f1 child ih =>
    obtain ⟨h0,h1,d0,d1,hc,hd⟩ := valid
    let t := if σ v then f1 else f0
    have ports : ∀ i, i ∈ t.leaves := by unfold t; split <;> assumption
    have unique : t.leaves.Nodup := by unfold t; split <;> assumption
    let f := fun i => (child i).realize σ
    have labels_eq : (fun i => (f i).taxa) = fun i => (child i).labels :=
      funext (fun i => (ih i (hc i)).1)
    change (t.bind f).taxa = Finset.univ.biUnion (fun i => (child i).labels) ∧
      (t.bind f).leaves.Nodup
    constructor
    · rw [Tree.bind_taxa, labels_eq]
      ext x
      simp [Tree.in_frame,ports]
    · apply Tree.bind_valid _ _ unique (fun i => (ih i (hc i)).2)
      intro i j hij
      rw [(ih i (hc i)).1,(ih j (hc j)).1]
      exact hd i j hij

private theorem appearance {k : ℕ} (v : V) (s t : Tree (Fin k))
    (f : Fin k → Network α V) (C : Finset α) (σ : V → Bool)
    (hs : ∀ i, i ∈ s.leaves) (ht : ∀ i, i ∈ t.leaves) (hf : ∀ i, (f i).Valid) :
    (node k v s t f).appears C σ ↔
      (∃ i, (f i).appears C σ) ∨
      Tree.frameFork (fun i => (f i).labels) C (if σ v then t else s) := by
  have eq : (fun i => ((f i).realize σ).taxa) = fun i => (f i).labels :=
    funext (fun i => (realized_valid _ (hf i) σ).1)
  have all : ∀ i, i ∈ (if σ v then t else s).leaves := by split <;> assumption
  change Tree.Clade C ((if σ v then t else s).bind (fun i => (f i).realize σ)) ↔ _
  rw [Tree.bind_clades,eq]
  simp only [all,true_and,appears]

theorem marked (N : Network α V) (valid : N.Valid) (C : Finset α) (σ : V → Bool) :
    N.appears C σ ↔ ∃ u, Mark C σ u N := by
  induction N with
  | leaf x =>
    change C = {x} ↔ ∃ u : Option V, u = none ∧ C = {x}
    simp
  | node k v s t f ih =>
    obtain ⟨hs,ht,_,_,hf,_⟩ := valid
    rw [appearance v s t f C σ hs ht hf]
    change _ ↔ ∃ u, (u = some v ∧ Tree.frameFork (fun i => (f i).labels) C
        (if σ v then t else s)) ∨ ∃ i, Mark C σ u (f i)
    constructor
    · rintro (⟨i,hi⟩|h)
      · obtain ⟨u,hu⟩ := (ih i (hf i)).mp hi
        exact ⟨u,Or.inr ⟨i,hu⟩⟩
      · exact ⟨some v,Or.inl ⟨rfl,h⟩⟩
    · rintro ⟨u,⟨_,h⟩|⟨i,hi⟩⟩
      · exact Or.inr h
      · exact Or.inl ⟨i,(ih i (hf i)).mpr ⟨u,hi⟩⟩

private theorem within_child {N : Network α V} (h : N.Valid) {C : Finset α} {σ : V → Bool}
    (hc : N.appears C σ) : C.Nonempty ∧ C ⊆ N.labels := by
  rw [← (realized_valid _ h σ).1]
  exact Tree.clade_bounds hc

private theorem single {k : ℕ} {f : Fin k → Network α V}
    (hd : ∀ i j, i ≠ j → Disjoint (f i).labels (f j).labels)
    {i j : Fin k} {C : Finset α} (hn : C.Nonempty) (hi : C ⊆ (f i).labels)
    (hj : C ⊆ (f j).labels) : i = j := by
  by_contra hne
  obtain ⟨x,hx⟩ := hn
  exact Finset.disjoint_left.mp (hd i j hne) (hi hx) (hj hx)

private theorem spanning {k : ℕ} {f : Fin k → Network α V}
    (hf : ∀ i, (f i).Valid)
    (hd : ∀ i j, i ≠ j → Disjoint (f i).labels (f j).labels)
    {C : Finset α} {t : Tree (Fin k)} (ht : t.leaves.Nodup)
    (hit : Tree.frameFork (fun i => (f i).labels) C t)
    (i : Fin k) : ¬ C ⊆ (f i).labels := by
  intro sub
  obtain ⟨j,l,hjl,hj,hl⟩ := Tree.fork_spans _ _ _ ht hit
  have hn (r) : (f r).labels.Nonempty := by
    rw [← (realized_valid _ (hf r) (fun _ => false)).1]
    exact Tree.taxa_nonempty _
  have hji := single hd (hn j) (Finset.Subset.refl _) (hj.trans sub)
  have hli := single hd (hn l) (Finset.Subset.refl _) (hl.trans sub)
  exact hjl (hji.trans hli.symm)

theorem mark_local (N : Network α V) (valid : N.Valid) (C : Finset α) (σ : V → Bool)
    (u : Option V) (hu : Mark C σ u N) (τ ρ : V → Bool)
    (same : Atom.vertexValue τ u = Atom.vertexValue ρ u) :
    N.appears C τ ↔ N.appears C ρ := by
  induction N with
  | leaf x => exact Iff.rfl
  | node k v s t f ih =>
    obtain ⟨hs,ht,ds,dt,hf,hd⟩ := valid
    have dn (ζ : V → Bool) : (if ζ v then t else s).leaves.Nodup := by split <;> assumption
    rcases hu with ⟨rfl,hframe⟩ | ⟨i,hi⟩
    · change τ v = ρ v at same
      rw [appearance v s t f C τ hs ht hf,appearance v s t f C ρ hs ht hf,same]
      have nh (ζ : V → Bool) : ¬ ∃ i, (f i).appears C ζ := by
        rintro ⟨i,h⟩
        exact spanning hf hd (dn σ) hframe i (within_child (hf i) h).2
      simp only [nh]
    · have sub := (within_child (hf i) ((marked _ (hf i) C σ).mpr ⟨u,hi⟩)).2
      have eq (ζ : V → Bool) : (node k v s t f).appears C ζ ↔ (f i).appears C ζ := by
        rw [appearance v s t f C ζ hs ht hf]
        refine ⟨?_,fun h => Or.inl ⟨i,h⟩⟩
        rintro (⟨j,hj⟩ | h)
        · obtain ⟨hn,hsub⟩ := within_child (hf j) hj
          exact single hd hn hsub sub ▸ hj
        · exact (spanning hf hd (dn ζ) h i sub).elim
      rw [eq τ,eq ρ]
      exact ih i (hf i) hi

theorem endpoints (N : Network α V) (valid : N.Valid) (C : Finset α)
    (σ : V → Bool) (u : Option V) (hu : Mark C σ u N) (τ : V → Bool) :
    N.appears C τ ↔ N.appears C (fun _ => Atom.vertexValue τ u) := by
  apply mark_local N valid C σ u hu
  cases u <;> rfl

theorem covered (N : Network α V) (valid : N.Valid) (C : Finset α) :
    N.candidate C ↔ ∃ σ, N.appears C σ := by
  constructor
  · rintro (h | h)
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  · rintro ⟨σ,h⟩
    obtain ⟨u,hu⟩ := (marked N valid C σ).mp h
    have he := (endpoints N valid C σ u hu σ).mp h
    cases hv : Atom.vertexValue σ u
    · exact Or.inl (by rwa [hv] at he)
    · exact Or.inr (by rwa [hv] at he)

theorem table (N : Network α V) (valid : N.Valid) (C : Finset α)
    (σ : V → Bool) (u : Option V) (hu : Mark C σ u N)
    (z o : Bool) (hz : N.appears C (fun _ => false) ↔ z = true)
    (ho : N.appears C (fun _ => true) ↔ o = true) (τ : V → Bool) :
    N.appears C τ ↔ (Atom.mk (if z = o then none else u) z).eval τ = true := by
  rw [endpoints N valid C σ u hu]
  cases h : Atom.vertexValue τ u <;> cases z <;> cases o <;>
    simp [hz,ho,Atom.eval,h,show Atom.vertexValue τ none = false from rfl]

theorem encode (N : Network α V) (valid : N.Valid) : ∃ L, N.Encodes L := by
  classical
  have literal (C : Finset α) : ∃ a : Atom V, ∀ τ, N.appears C τ ↔ a.eval τ = true := by
    by_cases hc : N.candidate C
    · obtain ⟨σ,hs⟩ := (covered _ valid _).mp hc
      obtain ⟨u,hu⟩ := (marked _ valid C σ).mp hs
      let z := N.appears C (fun _ => false)
      let o := N.appears C (fun _ => true)
      exact ⟨_,table _ valid C σ u hu (decide z) (decide o)
        decide_eq_true_iff.symm decide_eq_true_iff.symm⟩
    · refine ⟨⟨none,false⟩,fun τ => iff_of_false ?_ (by simp [Atom.eval,Atom.vertexValue])⟩
      exact fun h => hc ((covered _ valid _).mpr ⟨τ,h⟩)
  choose L hL using literal
  exact ⟨L,hL⟩

theorem same_clades (N : Network α V) (valid : N.Valid)
    (L : Finset α → Atom V) (hL : N.Encodes L) (σ τ : V → Bool) :
    Tree.Iso (N.realize σ) (N.realize τ) ↔ ∀ v, Observed L v → σ v = τ v := by
  rw [Tree.iso_clades (realized_valid _ valid σ).2 (realized_valid _ valid τ).2]
  change (∀ C, N.appears C σ ↔ N.appears C τ) ↔ _
  constructor
  · intro eq v h
    obtain ⟨C,hc⟩ := h
    have obs := eq C
    rw [hL C σ,hL C τ,Atom.eval,Atom.eval,hc] at obs
    change (Bool.xor (σ v) _ = true ↔ Bool.xor (τ v) _ = true) at obs
    have cancel : ∀ a b c : Bool, (Bool.xor a c = true ↔ Bool.xor b c = true) → a = b := by decide
    exact cancel _ _ _ obs
  · intro eq C
    rw [hL C σ,hL C τ,Atom.eval,Atom.eval]
    cases hc : (L C).vertex with
    | none => exact Iff.rfl
    | some v => simp only [Atom.vertexValue,eq v ⟨C,hc⟩]

end Network

variable {α V I : Type} [DecidableEq α]

theorem common_clusters (N₀ : Network α V) (N : I → Network α V)
    (v₀ : N₀.Valid) (v : ∀ i, (N i).Valid)
    (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (h₀ : N₀.Encodes L₀) (h : ∀ i, (N i).Encodes (L i)) (σ : V → Bool) :
    CommonTree N₀ N σ ↔ ∀ e, (clusterEdges N₀ N L₀ L e).Holds σ := by
  have iso (i) : Tree.Iso (N₀.realize σ) ((N i).realize σ) ↔
      ∀ C, N₀.appears C σ ↔ (N i).appears C σ :=
    Tree.iso_clades (Network.realized_valid _ v₀ σ).2 (Network.realized_valid _ (v i) σ).2
  have edge (i C) : (Equation.compare (L₀ C) (L i C)).Holds σ ↔
      (N₀.appears C σ ↔ (N i).appears C σ) := by
    rw [Equation.compare_correct,h₀ C σ,h i C σ]
    cases (L₀ C).eval σ <;> cases (L i C).eval σ <;> simp
  constructor
  · rintro ht ⟨⟨i,C⟩,_⟩
    exact (edge i C).mpr ((iso i).mp (ht i) C)
  · intro he i
    apply (iso i).mpr
    intro C
    constructor
    · intro hc
      have cand := (Network.covered _ v₀ C).mpr ⟨σ,hc⟩
      exact ((edge i C).mp (he ⟨(i,C),Or.inl cand⟩)).mp hc
    · intro hc
      have cand := (Network.covered _ (v i) C).mpr ⟨σ,hc⟩
      exact ((edge i C).mp (he ⟨(i,C),Or.inr cand⟩)).mpr hc

end CommonLevelOne
