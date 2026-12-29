module

public import BlockCover.Plug

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y z : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {N M : Network} {s : Bool} {A J : Type} {n : ℕ}

def Plan (N : Network) (s : Bool) (A : Type) : Prop :=
  ∃ f : A → List Pair, (∀ i, MinimalReduction N (f i)) ∧
    ∀ T, N.TreeDisplay T → ∃ i, Reduced N T (f i) s

def Pack (N : Network) (s : Bool) (A : Type) : Prop :=
  ∃ f : A → Network, (∀ i, N.TreeDisplay (f i)) ∧
    ∀ S, MinimalReduction N S → ∀ i j, Reduced N (f i) S s → Reduced N (f j) S s → i = j

structure Portfolio (N : Network) (n : ℕ) : Prop where
  binary : N.Binary
  pos : 0 < n
  plan : Plan N true (Fin n)
  pack : Pack N true (Fin n)

lemma Plan.reindex (p : Plan N s A) (e : A ≃ J) : Plan N s J := by
  obtain ⟨f,m,t⟩ := p
  refine ⟨fun i => f (e.symm i),fun _ => m _,?_⟩
  intro T d
  obtain ⟨i,q⟩ := t _ d
  exact ⟨e i,by simpa using q⟩

lemma Pack.reindex (p : Pack N s A) (e : A ≃ J) : Pack N s J := by
  obtain ⟨f,m,t⟩ := p
  exact ⟨fun i => f (e.symm i),fun _ => m _,fun S h _ _ a b =>
    e.symm.injective (t S h _ _ a b)⟩

lemma Plan.upper [Fintype A] (p : Plan N s A) (h : N.Binary) :
    ∃ F, Cover N F s false ∧ F.card ≤ Fintype.card A := by
  obtain ⟨f,m,t⟩ := p
  refine ⟨univ.image f,⟨?_,?_⟩,card_image_le.trans (by rw [card_univ])⟩
  · intro S hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact ⟨m i,by simp⟩
  intro M e
  obtain ⟨P,d,a,k⟩ := e.representative h
  obtain ⟨i,r⟩ := t P d
  obtain ⟨u,v⟩ := a.finish k r.1
  exact ⟨_,mem_image_of_mem f (mem_univ i),u,fun q => (r.2 q).trans v⟩

lemma Pack.lower [Fintype A] (w : Pack N s A) (h : N.Binary)
    {F} (c : Cover N F s false) : Fintype.card A ≤ F.card := by
  obtain ⟨f,m,t⟩ := w
  choose g hg r using fun i => c.2 _ ((m i).displays h)
  let k (i : A) : F := ⟨g i,hg i⟩
  have inj : Function.Injective k := by
    intro i j e
    have eq : g i = g j := congrArg Subtype.val e
    exact t _ (c.1 _ (hg j)).1 _ _ (eq ▸ r i) (r j)
  simpa using Fintype.card_le_of_injective _ inj

lemma tight [Fintype A] [Fintype J] (h : N.Binary) (p : Plan N s A)
    (w : Pack N s J) (u : Fintype.card A ≤ n) (l : n ≤ Fintype.card J) :
    Optimal N s false n := by
  obtain ⟨F,c,k⟩ := p.upper h
  have low (G) (d : Cover N G s false) : n ≤ G.card := l.trans (w.lower h d)
  exact ⟨⟨_,c,(k.trans u).antisymm (low _ c)⟩,low⟩

lemma portfolio_of [Fintype A] [Fintype J] (h : N.Binary) (pos : 0 < n)
    (p : Plan N true A) (w : Pack N true J) (u : Fintype.card A = n)
    (l : Fintype.card J = n) : Portfolio N n :=
  ⟨h,pos,p.reindex (Fintype.equivFinOfCardEq u),w.reindex (Fintype.equivFinOfCardEq l)⟩

lemma Portfolio.optimal (p : Portfolio N n) : Optimal N true false n :=
  tight p.binary p.plan p.pack (by simp) (by simp)

lemma tip_port (x : ℕ) : Portfolio (tip x) 1 := by
  refine ⟨tip_binary x,by decide,⟨fun _ => [],fun _ => minimal_empty (tip_binary x) rfl,?_⟩,
    ⟨fun _ => tip x,fun _ => (tip_binary x).tip_display (by simp),fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩⟩
  intro T d
  have h := d.leaves
  have z := (d.tree (tip_binary x)).small ((card_le_card h).trans (by simp))
  have e : T.root = x := by simpa [empty_leaves z] using h
  exact ⟨0,z,fun _ => e.symm⟩

lemma tip_opt (x : ℕ) : Optimal (tip x) false false 1 := by
  have u := tip_port x
  obtain ⟨f,m,k⟩ := u.plan
  have a : Plan (tip x) false (Fin 1) := by
    refine ⟨f,m,?_⟩
    intro T d
    obtain ⟨i,r⟩ := k _ d
    exact ⟨i,r.weaker⟩
  have b : Pack (tip x) false (Fin 1) :=
    ⟨fun _ => tip x,fun _ => u.binary.tip_display (by simp),fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  exact tight u.binary a b (by simp) (by simp)

end
end BlockCover
