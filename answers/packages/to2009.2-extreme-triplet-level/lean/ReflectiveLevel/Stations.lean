module

public import ReflectiveLevel.Signals
public import ReflectiveLevel.Terminal

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {V D X Y Z W : Type} {n b k : ℕ} {G : D → Bool → V}
    {U : Profile (Block V)} {d : V} {T : Profile (Label V D n)}

variable {E : W → W → Prop} {ρ : W} {L p : X → W} {i j x : X}

lemma through (g : Stems E ρ L p) (c : Chain E p i j)
    (a : Path E (p i) (L x)) (ne : ¬ Chain E p i x) :
    Path E (p j) (L x) := by
  induction c using ReflTransGen.head_induction_on with
  | refl => exact a
  | @head i j t q ih =>
    rcases a.cases_head with eq|⟨w,h,r⟩
    · exact (g.apart i x eq).elim
    rcases g.pout _ (g.at_label i) t.1 h (g.apart j i).symm with eq|eq
    · have e : i = x := by
        by_contra n
        exact g.toReal.incomparable n (eq ▸ r)
      exact (ne (e ▸ .refl)).elim
    exact ih (eq ▸ r) (fun y => ne (.head t y))

lemma below (g : Stems E ρ L p) (c : Chain E p i j)
    (a : Shown E L j x i) (e : Shown E L i j x) : Path E (p j) (L x) := by
  obtain ⟨_,S,s,u,d,h,f⟩ := a
  have b := (Stems.selects s c).tail (s.keeps (g.at_label _) (g.tip _))
  have t := (same_branch s b d).resolve_right
    (fun r => f (r.tail (s.keeps (g.at_label _) (g.tip _))))
  exact through g c (path_sub s.sub (t.trans h)) (fun l => g.ordered l _ e)

lemma apart (g : Stems E ρ L p) (c : Chain E p i j) (ne : i ≠ j) :
    ¬ Path E (p j) (L i) := by
  intro r
  rcases r.cases_tail with eq|⟨v,t,e⟩
  · exact g.apart _ _ eq.symm
  have q : Path E (p j) (p i) := g.tip i e (g.at_label i) ▸ t
  exact ne (g.different (dag_anti g.dag (chain_path c) q))

variable {L p : Label V D n → W}
    (g : Stems E ρ L p) (inc : Contains (Input G d U n) (Shown E L))
    {a b : Zone V → Fin n}

include g inc

lemma pair_at [Fintype W] [Fintype V] [Fintype D] (z : Zone V)
    (size : (region (First E p)).card < n) :
    ∃ i j : Fin n, i < j ∧ Chain E p (inl (z,i)) (inl (z,j)) := by
  classical
  obtain ⟨A,_,t,same⟩ := many_to_one (f:=fun i : Fin n => g.base (inl (z,i)))
    (B:=region (First E p)) (A:=univ) (fun _ _ => mem_region.mpr (g.base_first _))
    1 (by simpa using size)
  obtain ⟨i,a,j,b,ne⟩ := one_lt_card.mp t
  obtain ⟨x,h⟩ := occupant G z d
  have key {l r} (le : l < r) (eq : g.base (inl (z,l)) = g.base (inl (z,r))) :
      Chain E p (inl (z,l)) (inl (z,r)) :=
    (g.line eq).resolve_right (fun q => g.ordered q _ (inc _ _ _ (signal h le)))
  rcases lt_or_gt_of_ne ne with q|q
  · exact ⟨i,j,q,key q (same _ a _ b)⟩
  exact ⟨j,i,q,key q (same _ b _ a)⟩

lemma tokens_at (less : ∀ z, a z < b z)
    (links : ∀ z, Chain E p (inl (z,a z)) (inl (z,b z))) :
    Landmarks E (fun z => p (inl (z,b z))) (fun z => L (inl (z,a z)))
      (fun z => L (inl (z,b z))) (fun x => L (inr x)) := by
  constructor
  · intro z
    rcases (links z).cases_tail with eq|⟨_,_,e⟩
    · exact ((less z).ne (congrArg Prod.snd (Sum.inl.inj eq.symm))).elim
    exact e.2
  · exact fun _ _ s => .single (s.keeps (g.at_label _) (g.tip _))
  · intro z w h t
    rcases t.cases_tail with eq|⟨u,r,e⟩
    · exact (h (eq ▸ g.tip _)).elim
    exact g.tip _ e (g.at_label _) ▸ r
  · exact fun z => apart g (links z)
      (fun eq => (less z).ne (congrArg Prod.snd (Sum.inl.inj eq)))
  · intro x
    exact below g (links none) (inc _ _ _ (signal (.inl rfl) (less none)))
      (inc _ _ _ (exit (less none).ne x))
  · exact fun z x => (inc _ _ _ (exit (less z).ne' x)).2
  · intro i j ne
    exact (inc _ _ _ (divide (less (some i)).ne' (show some i ≠ some j by simp [ne])
      (b (some j)))).2
  · intro x y ne
    exact (inc (inr x) (inl (none,b none)) (inr y)
      ⟨by simp [DistinctTriple,ne],.inl trivial⟩).2
  · intro x i
    exact (inc (inr x) (inl (none,b none)) (inl (some i,b (some i)))
      (summon (.inl rfl) (by simp))).2
  rintro (i|i) (j|j) x ne ix jx
  · exact (inc _ _ (inr x) (zero_side (l:=b (some j)) (h:=b (some i))
      (fun h => ne (congrArg inl h)))).2
  · exact (inc (inl (some i,b (some i))) (inr j) (inr x)
      ⟨by simp [DistinctTriple,show j ≠ x from fun e => jx (congrArg inr e)],.inl trivial⟩).2
  · exact (inc (inr i) (inl (some j,b (some j))) (inr x)
      ⟨by simp [DistinctTriple,show i ≠ x from fun e => ix (congrArg inr e)],.inl trivial⟩).2
  exact (inc (inr i) (inr j) (inr x) ⟨by simpa only [DistinctTriple,ne_eq,inr.injEq] using And.intro ne (And.intro ix jx),.inl trivial⟩).2

end ReflectiveLevel.Hard
