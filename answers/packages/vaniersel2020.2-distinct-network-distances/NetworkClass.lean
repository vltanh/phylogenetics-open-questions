module
public import CaterpillarNetworks

@[expose] public section
namespace NetworkDistances
open Finset
variable {V W : Type}

/-- A bridgeless connected graph has at least two distinct edges across each proper vertex cut. -/
def NoSingleCut {m : ℕ} (K : SimpleGraph (Fin m)) : Prop := ∀ f : Fin m → Bool,
  (∃ x, f x=false) → (∃ y, f y=true) →
  ∃ a b c d, f a=false ∧ f b=true ∧ f c=false ∧ f d=true ∧
      K.Adj a b ∧ K.Adj c d ∧ (a≠c ∨ b≠d)

def darts {X : Type} [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj] (S : Finset X) :=
  (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)

/-- Every finite connected subgraph with no cut edge has cycle rank at most two.
Vertex-biconnected blobs are included. The inequality counts each undirected edge twice. -/
def LevelTwo (G : SimpleGraph V) : Prop :=
  ∀ m (K : SimpleGraph (Fin m)) [DecidableRel K.Adj] (f : Fin m → V), Function.Injective f →
    (∀ a b, K.Adj a b → G.Adj (f a) (f b)) → NoSingleCut K →
    (darts K univ).card ≤ 2*(m+1)

theorem level_bridge {G : SimpleGraph V} {H : SimpleGraph W} (lg : LevelTwo G) (lh : LevelTwo H)
    (u : V) (v : W) : LevelTwo (bridge G H u v) := by
  classical
  intro m K dec f inj adj rigid
  let color := fun x => (f x).isRight
  have mono : (∀ x, color x=false) ∨ (∀ x, color x=true) := by
    by_contra! bad
    obtain ⟨x,hx⟩ := bad.1
    obtain ⟨y,hy⟩ := bad.2
    obtain ⟨a,b,c,d,ha,hb,hc,hd,e,g,ne⟩ := rigid color ⟨y,by cases e:color y <;> simp_all⟩
      ⟨x,by cases e:color x <;> simp_all⟩
    have crosses (a b : Fin m) (ha:color a=false) (hb:color b=true) (e:K.Adj a b) :
        f a=Sum.inl u ∧ f b=Sum.inr v := by
      have localEdge := adj a b e
      cases da:f a <;> cases db:f b <;> simp [color,da,db] at ha hb localEdge ⊢
      exact localEdge
    obtain ⟨a1,b1⟩ := crosses a b ha hb e
    obtain ⟨c1,d1⟩ := crosses c d hc hd g
    exact ne.elim (fun h => h (inj (a1.trans c1.symm))) (fun h => h (inj (b1.trans d1.symm)))
  rcases mono with onlyL|onlyR
  · have lift (x) : ∃ z:V, f x=Sum.inl z := by have := onlyL x; cases h:f x <;> simp_all [color]
    choose g hg using lift
    apply lg m K g (fun a b eq => inj (by rw [hg a,hg b,eq])) _ rigid
    intro a b e; have h := adj a b e; rw [hg a,hg b] at h;exact h
  · have lift (x) : ∃ z:W, f x=Sum.inr z := by
      have ok := onlyR x
      cases h:f x with
      | inr z => exact ⟨z,rfl⟩
      | inl z => simp [color,h] at ok
    choose g hg using lift
    apply lh m K g (fun a b eq => inj (by rw [hg a,hg b,eq])) _ rigid
    intro a b e; have h := adj a b e; rw [hg a,hg b] at h;exact h

private theorem local_bound {X : Type} [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (bound : ∀ S:Finset X,(darts G S).card≤2*(S.card+1)) : LevelTwo G := by
  intro m K dec f inj adj _
  let send := fun p:Fin m×Fin m => (f p.1,f p.2)
  have fi : Function.Injective send := fun a b h =>
    Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))
  have part : (darts K univ).image send ⊆ darts G (univ.image f) := by
    intro p h;obtain ⟨⟨a,b⟩,edge,rfl⟩:=mem_image.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩,
      adj a b (mem_filter.mp edge).2⟩
  have h := (card_le_card part).trans (bound (univ.image f))
  simpa only [card_image_of_injective _ fi,card_image_of_injective _ inj,card_univ,Fintype.card_fin] using h

theorem local_level (c : Shape) : LevelTwo (localGraph c) := by
  apply local_bound
  have cert : ∀ (c:Shape) (S:Finset (Fin 5)),(darts (localGraph c) S).card≤2*(S.card+1) := by decide +kernel
  exact cert c

/-- Each primitive has six undirected edges and stays connected after deletion
of any one vertex. The path enumerator only visits the surviving vertices. -/
theorem primitive_inventory (c : Shape) :
    (darts (localGraph c) univ).card = 12 ∧
    ∀ x a b : Fin 5, a ≠ x → b ≠ x →
      (lengths (localGraph c) 4 (univ.erase x) a b).Nonempty := by
  have cert : ∀ e : Shape, (darts (localGraph e) univ).card = 12 ∧
      ∀ x a b : Fin 5, a ≠ x → b ≠ x →
        (lengths (localGraph e) 4 (univ.erase x) a b).Nonempty := by decide +kernel
  exact cert c

theorem terminal_level : LevelTwo (⊥:SimpleGraph Unit) := by
  apply local_bound;decide +kernel

theorem chain_level (n) (w:Word n) : LevelTwo (chain n w) := by
  induction n with
  | zero => exact terminal_level
  | succ n ih => exact level_bridge (level_bridge (local_level _) terminal_level _ _) (ih w.2) _ _

theorem graph_level (n) (w:Word n) : LevelTwo (graph n w) :=
  level_bridge terminal_level (chain_level n w) _ _

def Linked (G : SimpleGraph V) := ∀ x y, (spectrum G x y).Nonempty

theorem linked_bridge {G : SimpleGraph V} {H : SimpleGraph W} (g:Linked G) (h:Linked H) (u:V) (v:W) :
    Linked (bridge G H u v) := by
  have cross (a:V) (b:W) : (spectrum (bridge G H u v) (.inl a) (.inr b)).Nonempty := by
    rw [spectrum_bridge];obtain ⟨l,hl⟩:=g a u;obtain ⟨r,hr⟩:=h v b
    exact ⟨_,l,hl,r,hr,rfl⟩
  rintro (a|a) (b|b)
  · rw [spectrum_inside_left];exact g ..
  · exact cross ..
  · rw [spectrum_comm];exact cross ..
  · rw [spectrum_inside_right];exact h ..

theorem local_linked (c:Shape) : Linked (localGraph c) := by
  have cert : ∀ (c:Shape) (i j:Fin 5), (lengths (localGraph c) 4 univ i j).Nonempty := by decide +kernel
  intro i j; rw [enumerate_spectrum];exact cert c i j

theorem terminal_linked : Linked (⊥:SimpleGraph Unit) := by
  rintro ⟨⟩ ⟨⟩;exact ⟨0,[],.nil (),rfl⟩

theorem chain_linked (n) (w:Word n) : Linked (chain n w) := by
  induction n with
  | zero => exact terminal_linked
  | succ n ih => exact linked_bridge (linked_bridge (local_linked _) terminal_linked _ _) (ih w.2) _ _

theorem graph_linked (n) (w:Word n) : Linked (graph n w) :=
  linked_bridge terminal_linked (chain_linked n w) _ _

end NetworkDistances
