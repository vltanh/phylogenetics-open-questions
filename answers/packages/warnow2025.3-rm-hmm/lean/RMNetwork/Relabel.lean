module
public import RMNetwork.Model
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

private lemma reticIndex {n r : ℕ} {M : Network n r} (hM : M.Valid)
    (v : Vertex n r) (hv : M.indegree v = 2) :
    ∃ j, M.retic j = v := by
  obtain ⟨root,_,_,leaves,_,other,_⟩ := hM
  by_contra hn
  have a : v ≠ M.root := by
    rintro rfl
    omega
  have b : ∀ i, M.leaf i ≠ v := by
    rintro i rfl
    have := (leaves i).1
    omega
  have := (other v a b (not_exists.mp hn)).1
  omega

private lemma reticTransport {n r : ℕ} (N M : Network n r) (hN : N.Valid) (hM : M.Valid)
    (e : Vertex n r ≃ Vertex n r) (arc : ∀ u v, N.arc u v ↔ M.arc (e u) (e v)) :
    ∃ f : Fin r ≃ Fin r, ∀ i, e (N.retic i) = M.retic (f i) := by
  have degree (v : Vertex n r) : N.indegree v = M.indegree (e v) := by
    unfold Network.indegree
    apply card_equiv (e.prodCongr e)
    rintro ⟨a,b⟩
    rw [mem_filter, mem_filter]
    exact and_congr (arc a b) e.apply_eq_iff_eq.symm
  have retic := hN.2.2.2.2.1
  have toIndex (i : Fin r) : ∃ j, e (N.retic i) = M.retic j := by
    obtain ⟨j,hj⟩ := reticIndex hM _ ((degree (N.retic i)).symm.trans (retic i).1)
    exact ⟨j,hj.symm⟩
  choose f hf using toIndex
  have inj : Function.Injective f := by
    intro i j hij
    apply N.retic.injective
    apply e.injective
    rw [hf i, hf j, hij]
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,hf⟩

private lemma parentCovers {n r : ℕ} (M : Network n r) (hM : M.Valid)
    (j : Fin r) (v : Vertex n r) (hv : M.arc v (M.retic j)) :
    ∃ b, v = M.parent j b := by
  obtain ⟨degree,_,ne,parents⟩ := hM.2.2.2.2.1 j
  let edge (b : Bool) := (M.parent j b, M.retic j)
  let incoming := M.arcs.filter (fun uv => uv.2 = M.retic j)
  have contain (b : Bool) : edge b ∈ incoming := mem_filter.mpr ⟨parents b,rfl⟩
  have diff : edge false ≠ edge true := fun h => ne (congrArg Prod.fst h)
  have eq : {edge false, edge true} = incoming := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (contain false) (singleton_subset_iff.mpr (contain true))
    · rw [card_pair diff]
      exact degree.le
  have hm : (v,M.retic j) ∈ incoming := mem_filter.mpr ⟨hv,rfl⟩
  rw [← eq,mem_insert,mem_singleton] at hm
  rcases hm with h|h
  · exact ⟨false,congrArg Prod.fst h⟩
  · exact ⟨true,congrArg Prod.fst h⟩

private lemma parentTransport {n r : ℕ} (N M : Network n r) (hN : N.Valid) (hM : M.Valid)
    (e : Vertex n r ≃ Vertex n r) (arc : ∀ u v, N.arc u v ↔ M.arc (e u) (e v))
    (i j : Fin r) (ret : e (N.retic i) = M.retic j) :
    ∃ g : Bool ≃ Bool, ∀ b, e (N.parent i b) = M.parent j (g b) := by
  obtain ⟨_,_,ne,parents⟩ := hN.2.2.2.2.1 i
  have matchParent (b : Bool) : ∃ c, e (N.parent i b) = M.parent j c := by
    refine parentCovers M hM j _ ?_
    rw [← ret]
    exact (arc _ _).mp (parents b)
  choose g hg using matchParent
  have inj : Function.Injective g := by
    intro b c h
    have a : N.parent i b = N.parent i c := by
      apply e.injective
      rw [hg b,hg c,h]
    cases b <;> cases c <;> first | rfl | exact (ne a).elim | exact (ne a.symm).elim
  exact ⟨Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩,hg⟩

private lemma switchTransport {n r : ℕ} (N M : Network n r) (hN : N.Valid) (hM : M.Valid)
    (e : Vertex n r ≃ Vertex n r) (arc : ∀ u v, N.arc u v ↔ M.arc (e u) (e v)) :
    ∃ c : Choice r ≃ Choice r,
      (∀ p a b, transition p a b = transition p (c a) (c b)) ∧
      ∀ s uv, uv ∈ N.switchArcs s ↔ e.prodCongr e uv ∈ M.switchArcs (c s) := by
  obtain ⟨f,hf⟩ := reticTransport N M hN hM e arc
  choose g hg using fun i => parentTransport N M hN hM e arc i (f i) (hf i)
  let c : Choice r ≃ Choice r := f.piCongr (W := fun _ => Bool) (Z := fun _ => Bool) g
  have bit (s : Choice r) (i : Fin r) : c s (f i) = g i (s i) :=
    Equiv.piCongr_apply_apply _ _ _ _
  refine ⟨c,?_,?_⟩
  · intro p a b
    unfold transition
    refine Fintype.prod_equiv f _ _ fun i => ?_
    rw [bit,bit]
    simp only [Equiv.apply_eq_iff_eq]
  · rintro s ⟨u,v⟩
    unfold Network.switchArcs
    rw [mem_filter,mem_filter]
    refine and_congr (arc u v) ?_
    change (∀ i, v = N.retic i → u = N.parent i (s i)) ↔
      ∀ j, e v = M.retic j → e u = M.parent j (c s j)
    constructor
    · intro h j hj
      obtain ⟨i,rfl⟩ := f.surjective j
      rw [← hf] at hj
      rw [bit,← hg,h i (e.injective hj)]
    · intro h i hi
      apply e.injective
      rw [hg,← bit]
      exact h _ ((congrArg e hi).trans (hf i))

private lemma emissionTransport {n r q : ℕ} (N M : Network n r)
    (e : Vertex n r ≃ Vertex n r) (leaf : ∀ i, e (N.leaf i) = M.leaf i)
    (s t : Choice r) (switch : ∀ uv, uv ∈ N.switchArcs s ↔ e.prodCongr e uv ∈ M.switchArcs t)
    (μ : ℝ) (x : Pattern n q) : emission N μ s x = emission M μ t x := by
  let a := e.arrowCongr (Equiv.refl (Fin q))
  have transfer (l : Vertex n r → Fin q) (v) : a l (e v) = l v := by
    simp [a]
  unfold emission
  congr 1
  refine Fintype.sum_equiv a _ _ fun l => ?_
  have eq : (∀ i, l (N.leaf i) = x i) ↔ ∀ i, a l (M.leaf i) = x i := by
    simp only [← leaf,transfer]
  refine if_congr eq ?_ rfl
  refine Finset.prod_equiv (e.prodCongr e) switch ?_
  rintro ⟨u,v⟩ _
  change mutation μ (l u) (l v) = mutation μ (a l (e u)) (a l (e v))
  rw [transfer,transfer]

theorem word_iso {n r t q : ℕ} (N : Network n r) (M : Network n t)
    (hN : N.Valid) (hM : M.Valid) (iso : N.Isomorphic M)
    (μ p : ℝ) (w : List (Pattern n q)) :
    wordLaw M μ p w = wordLaw N μ p w := by
  obtain ⟨e,leaf,arc⟩ := iso
  have hr : r = t := by
    have size := Fintype.card_congr e
    simp only [Vertex,Fintype.card_fin] at size
    omega
  subst t
  obtain ⟨c,step,switch⟩ := switchTransport N M hN hM e arc
  have emit (s : Choice r) (x : Pattern n q) : emission N μ s x = emission M μ (c s) x :=
    emissionTransport N M e leaf _ _ (switch s) μ x
  have suffix (v : List (Pattern n q)) (s : Choice r) :
      suffixLaw N μ p v s = suffixLaw M μ p v (c s) := by
    induction v generalizing s with
    | nil => rfl
    | cons x v ih =>
      rw [suffixLaw,suffixLaw]
      refine Fintype.sum_equiv c _ _ fun a => ?_
      rw [step p s a,emit a x,ih a]
  cases w with
  | nil => rfl
  | cons x v =>
    symm
    rw [wordLaw,wordLaw]
    congr 1
    refine Fintype.sum_equiv c _ _ fun s => ?_
    rw [emit s x,suffix v s]

end RMNetwork
