module

public import SampledNetwork.Collapse

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}

variable {i j k l d : X} {τ : V → ℕ}
open Network

namespace Frontier
variable {F : Frontier N S} {h r : V}

variable {G : Frontier M S} {D : Finset V} {E : Finset W}
  {m n z' p' q' h' : W} {R : V → W → Prop}


structure Link (N : Network V X) (M : Network W X)
    (D : Finset V) (E : Finset W) (R : V → W → Prop) : Prop where
  mem : ∀ {u m}, R u m → u ∈ D ∧ m ∈ E
  source : ∀ u ∈ D, ∃ m, R u m
  dest : ∀ m ∈ E, ∃ u, R u m
  unique : ∀ {u v m n}, R u m → R v n → (u = v ↔ m = n)
  arc : ∀ {u v m n}, R u m → R v n → (N.arc u v ↔ M.arc m n)

def Iso (F : Frontier N S) (G : Frontier M S) :=
  ∃ R, Link N M F.U G.U R ∧ ∀ i ∈ S, R (F.tip i) (G.tip i)

def plus (R : V → W → Prop) (x : V) (y : W) (u : V) (v : W) :=
  R u v ∨ u = x ∧ v = y

lemma Link.full (a : Link N M univ univ R) (hn : N.binaryTreeChild)
    (hm : M.binaryTreeChild) (e : ∀ i, R (N.leaf i) (M.leaf i)) : N.isomorphic M := by
  choose f hf using fun u => a.source u (mem_univ _)
  have inj : Function.Injective f := fun _ _ eq => (a.unique (hf _) (hf _)).mpr eq
  have surj : Function.Surjective f := by
    intro m
    obtain ⟨u,hu⟩ := a.dest m (mem_univ _)
    exact ⟨u,(a.unique (hf _) hu).mp rfl⟩
  refine ⟨Equiv.ofBijective f ⟨inj,surj⟩,?_,fun i =>
    (a.unique (hf _) (e i)).mp rfl,fun _ _ => a.arc (hf _) (hf _)⟩
  change f N.root = M.root
  rcases (hm.core.rooted (f N.root)).cases_tail with eq|⟨m,_,g⟩
  · exact eq
  obtain ⟨u,rfl⟩ := surj m
  exact (hn.core.no_parent _ ((a.arc (hf _) (hf _)).mpr g)).elim

lemma Iso.trivial (F : Frontier N S) (G : Frontier M S) (hi : i ∈ S)
    (only : ∀ j ∈ S, j = i) : F.Iso G := by
  have single {T : Type} [Fintype T] {P : Network T X} (K : Frontier P S) (u : T)
      (hu : u ∈ K.U) : u = K.tip i := by
    by_cases a : ∃ v, K.internal v
    · rcases K.latest a with ⟨j,k,_,c⟩|⟨j,k,_,_,_,_,c⟩
      · exact (c.ij ((only _ c.iS).trans (only _ c.jS).symm)).elim
      exact (c.ij ((only _ c.iS).trans (only _ c.jS).symm)).elim
    obtain ⟨l,hl,rfl⟩ := K.point hu (fun e => a ⟨_,e⟩)
    rw [only _ hl]
  refine ⟨fun u m => u = F.tip i ∧ m = G.tip i,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨F.here hi,G.here hi⟩
  · exact fun u hu => ⟨_,single F u hu,rfl⟩
  · exact fun m hm => ⟨_,rfl,single G m hm⟩
  · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact iff_of_true rfl rfl
  · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact iff_of_false (F.terminal hi (F.here hi)) (G.terminal hi (G.here hi))
  intro j hj
  rw [only _ hj]
  exact ⟨rfl,rfl⟩

variable [DecidableEq V] [DecidableEq W]

lemma Link.add (a : Link N M D E R) (x : V) (y : W)
    (dx : x ∉ D) (ey : y ∉ E) (no : ∀ u ∈ D, ¬N.arc x u)
    (none : ∀ m ∈ E, ¬M.arc y m) (xx : ¬N.arc x x) (yy : ¬M.arc y y)
    (pred : ∀ u m, R u m → (N.arc u x ↔ M.arc m y)) :
    Link N M (insert x D) (insert y E) (plus R x y) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro u m (b|⟨rfl,rfl⟩)
    · exact ⟨mem_insert_of_mem (a.mem b).1,mem_insert_of_mem (a.mem b).2⟩
    exact ⟨mem_insert_self ..,mem_insert_self ..⟩
  · intro u h
    rcases mem_insert.mp h with rfl|b
    · exact ⟨y,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨m,e⟩ := a.source _ b
    exact ⟨m,.inl e⟩
  · intro m h
    rcases mem_insert.mp h with rfl|b
    · exact ⟨x,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨u,e⟩ := a.dest _ b
    exact ⟨u,.inl e⟩
  · rintro u v m n (b|⟨rfl,rfl⟩) (c|⟨rfl,rfl⟩)
    · exact a.unique b c
    · exact iff_of_false (fun e => dx (e ▸ (a.mem b).1)) (fun e => ey (e ▸ (a.mem b).2))
    · exact iff_of_false (fun e => dx (e.symm ▸ (a.mem c).1)) (fun e => ey (e.symm ▸ (a.mem c).2))
    exact iff_of_true rfl rfl
  rintro u v m n (b|⟨rfl,rfl⟩) (c|⟨rfl,rfl⟩)
  · exact a.arc b c
  · exact pred _ _ b
  · exact iff_of_false (no _ (a.mem c).1) (none _ (a.mem c).2)
  exact iff_of_false xx yy

lemma Link.add_tip (a : Link N M D E R) (F : Frontier N S) (G : Frontier M S)
    (hi : i ∈ S) (u : N.arc p (F.tip i)) (m : M.arc p' (G.tip i)) (rp : R p p')
    (dc : D ⊆ F.U) (ec : E ⊆ G.U) (dx : F.tip i ∉ D) (ey : G.tip i ∉ E) :
    Link N M (insert (F.tip i) D) (insert (G.tip i) E) (plus R (F.tip i) (G.tip i)) := by
  apply a.add _ _ dx ey (fun _ h => F.terminal hi (dc h)) (fun _ h => G.terminal hi (ec h))
    (F.terminal hi (F.here hi)) (G.terminal hi (G.here hi))
  intro v n b
  exact ⟨fun e => ((a.unique b rp).mp (F.pinned hi e u)).symm ▸ m,
    fun e => ((a.unique b rp).mpr (G.pinned hi e m)).symm ▸ u⟩

lemma Link.add_h (a : Link N M D E R) (C : F.Fan i j k p q h)
    (B : G.Fan i j k p' q' h') (rp : R p p') (rq : R q q')
    (dx : h ∉ D) (ey : h' ∉ E) (di : F.tip i ∉ D) (ei : G.tip i ∉ E) :
    Link N M (insert h D) (insert h' E) (plus R h h') := by
  apply a.add _ _ dx ey (fun _ hv e => di (C.child e ▸ hv)) (fun _ hv e => ei (B.child e ▸ hv))
    (fun e => F.net.core.arc_ne e rfl) (fun e => G.net.core.arc_ne e rfl)
  intro u m b
  constructor
  · intro e
    rcases C.parents e with up|uq
    · exact ((a.unique b rp).mp up).symm ▸ B.ph
    exact ((a.unique b rq).mp uq).symm ▸ B.qh
  intro e
  rcases B.parents e with mp|mq
  · exact ((a.unique b rp).mpr mp).symm ▸ C.ph
  exact ((a.unique b rq).mpr mq).symm ▸ C.qh

end Frontier

end

end SampledNetwork
