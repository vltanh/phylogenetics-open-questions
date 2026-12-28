module

public import TripartitionFibres.Words
public import TripartitionFibres.ChainWeight

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

open Network Spine Spot
namespace Spine
variable {d k l a' : ℕ} {f : Assignment d k} {t : Assignment l k}

theorem hybrid_iff (hf : Anchored f) (x : Spot d k) :
    2 ≤ (full f).inDegree x ↔ ∃ j, x = get d j := by
  constructor
  · intro hh
    by_contra hn
    have he : x ≠ start d k := by
      intro e
      rw [e,in_root] at hh
      omega
    rw [in_one f he (fun j h => hn ⟨j,h⟩)] at hh
    omega
  · rintro ⟨j,rfl⟩
    rw [in_get]
    have := many_pos f hf.onto j
    omega

theorem collapse_get (j : Option (Fin k)) : collapse l (get d j) = get l j := by
  cases j <;> simp [get,collapse,g]

theorem sees_get {x : Spot d k} {y : Spot l k} (hc : collapse a' x = collapse a' y)
    (j : Option (Fin k)) : sees x (get d j) ↔ sees y (get l j) := by
  have aux (u : ℕ) (v : Spot u k) :
      sees v (get u j) ↔ sees (collapse a' v) (get a' j) := by
    cases v <;> cases j <;> simp only [collapse] <;> (try split_ifs) <;>
      simp [get,g,p,start,sees] <;> omega
  rw [aux d x,aux l y,hc]

theorem collapse_weight (hf : Anchored f) (ht : Anchored t)
    (x : Spot d k) (y : Spot l k) (hc : collapse a' x = collapse a' y) (i : Fin (k+2)) :
    (full f).weight x (tip d i) ≤ (full t).weight y (tip l i) := by
  apply weight_map (collapse l)
  · intro u v hu hv he
    obtain ⟨a,rfl⟩ := (hybrid_iff hf u).mp hu
    obtain ⟨b,rfl⟩ := (hybrid_iff hf v).mp hv
    rw [collapse_get,collapse_get] at he
    rw [get_inj.mp he]
  · intro u hu
    obtain ⟨j,rfl⟩ := (hybrid_iff hf u).mp hu
    exact (hybrid_iff ht _).mpr ⟨j,collapse_get j⟩
  · intro u hu hr
    obtain ⟨j,rfl⟩ := (hybrid_iff hf u).mp hu
    rw [collapse_get,reach (form t),← sees_get hc]
    exact (reach (form f) _ _).mp hr
  · intro u _ hr
    rw [reach (form t),← collapse_sees]
    exact (reach (form f) _ _).mp hr
  · intro u v hu hv hr
    obtain ⟨j,rfl⟩ := (hybrid_iff hf u).mp hu
    obtain ⟨w,rfl⟩ := (hybrid_iff hf v).mp hv
    rw [reach (form t),collapse_get (j:=w)]
    exact (sees_get (a':=l) (x:=get d j) (y:=collapse l (get d j))
      (by rw [collapse_get,collapse_get]) w).mp ((reach (form f) _ _).mp hr)

theorem collapse_detail (hf : Anchored f) (ht : Anchored t) (flag : Bool) (x : Spot d k) :
    (full f).detail flag x = (full t).detail flag (collapse l x) := by
  have he : collapse l x = collapse l (collapse l x) := by
    cases x <;> simp only [collapse]
    split_ifs <;> simp [start,p]
    split_ifs <;> simp [Fin.ext_iff] <;> omega
  have hw (i) := (collapse_weight hf ht _ _ he i).antisymm (collapse_weight ht hf _ _ he.symm i)
  unfold detail
  rw [common_profile hf ht]
  congr 1
  funext i
  change (if _ then (full f).weight x (tip d i) else 0) =
    (if _ then (full t).weight (collapse l x) (tip l i) else 0)
  rw [hw]

theorem collapse_included (hf : Anchored f) (ht : Anchored t) (flag : Bool) :
    (full f).detailSet flag ⊆ (full t).detailSet flag := by
  rintro a ⟨x,rfl,hx⟩
  refine ⟨_,(collapse_detail hf ht flag x).symm,in_nonroot (valid (form t)) ?_⟩
  intro he
  rw [(collapse_root x).mp he,in_root] at hx
  omega

theorem detailed_mass {q : Assignment d k} (hf : Anchored f) (hq : Anchored q)
    (hm : many f = many q) (flag : Bool) :
    (full f).detailMultiplicity flag = (full q).detailMultiplicity flag := by
  have hd (x : Spot d k) : (full f).inDegree x = (full q).inDegree x := by
    by_cases e : x = start d k
    · rw [e,in_root,in_root]
    by_cases he : ∃ i, x = get d i
    · obtain ⟨i,rfl⟩ := he
      rw [in_get,in_get,hm]
    have hn : ∀ i, x ≠ get d i := fun i h => he ⟨i,h⟩
    rw [in_one f e hn,in_one q e hn]
  have hp (x : Spot d k) : (full f).detail flag x = (full q).detail flag x :=
    (collapse_detail hf hq flag x).trans (collapse_detail hq hq flag x).symm
  funext key
  unfold detailMultiplicity
  refine sum_congr rfl (fun x _ => ?_)
  rw [hp,hd]

end Spine

theorem weighted_infinite {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : ℕ → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ flag i j, (G i).detailSet flag = (G j).detailSet flag) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let w := fun i (_ : Fin i) => (none : Option (Fin k))
  refine ⟨fun i => full (word (w i)),fun i => arbitrary _ (word_ok _).onto,?_,?_⟩
  · exact fun flag i j => Set.Subset.antisymm
      (collapse_included (word_ok _) (word_ok _) flag)
      (collapse_included (word_ok _) (word_ok _) flag)
  rintro i j hn ⟨e,_⟩
  have h : Fintype.card (Spot (k+i) k) = Fintype.card (Spot (k+j) k) := Fintype.card_congr e
  rw [spot_card,spot_card] at h
  omega

theorem weighted_unbounded {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ flag i j, (G i).detailMultiplicity flag = (G j).detailMultiplicity flag) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  have hk : 0 < k := by omega
  exact ⟨fun i => full (word (star hk i)),fun i => arbitrary _ (word_ok _).onto,
    fun flag i j => detailed_mass (word_ok _) (word_ok _) (star_equal hk i j) flag,
    fun i j hn e => hn (star_inj hk (word_inj (assignments_equal _ _ e)))⟩

theorem profile_pigeonhole {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (f : α → β) : ∃ m, Fintype.card α ≤ Fintype.card β * m ∧
      ∃ g : Fin m → α, Function.Injective g ∧ ∀ i j, f (g i) = f (g j) := by
  classical
  let B := fun y => univ.filter (fun x => f x = y)
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun z => (B z).card) univ_nonempty
  refine ⟨(B y).card,?_,?_⟩
  · have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
      (fun _ _ => mem_univ _)
    rw [← card_univ,h]
    exact (sum_le_sum hy).trans (by simp [nsmul_eq_mul])
  · let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (B y))).symm
    exact ⟨fun i => (e i).val,fun i j h => e.injective (Subtype.ext h),
      fun i j => (mem_filter.mp (e i).property).2.trans (mem_filter.mp (e j).property).2.symm⟩

theorem arbitrary_growth (k m : ℕ) :
    ∃ r, (k+1)^m ≤ (k+m+2)^(k+1) * r ∧
      ∃ G : Fin r → Network (k+2),
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i, @Fintype.card (G i).Vertex (G i).verticesFinite = m + 4*k+5) ∧
      (∀ flag i j, (G i).detailMultiplicity flag = (G j).detailMultiplicity flag) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  let summary := fun (w : Fin m → Option (Fin k)) (z : Option (Fin k)) =>
    (⟨many (word w) z, by
      have hh := card_le_univ (univ.filter (fun i => word w i = z))
      rw [Fintype.card_fin] at hh
      exact Nat.lt_succ_of_le hh⟩ : Fin (k+m+2))
  obtain ⟨r,hb,g,hi,he⟩ := profile_pigeonhole summary
  have hm (i j) : many (word (g i)) = many (word (g j)) :=
    funext fun z => congrArg Fin.val (congrFun (he i j) z)
  refine ⟨r,?_,fun i => full (word (g i)),fun i => arbitrary _ (word_ok _).onto,?_,
    fun flag i j => detailed_mass (word_ok _) (word_ok _) (hm i j) flag,
    fun i j hn e => hn (hi (word_inj (assignments_equal _ _ e)))⟩
  · simpa only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using hb
  · intro i
    change Fintype.card (Spot (k+m) k) = _
    rw [spot_card]
    omega

end TripartitionFibresChallenge
