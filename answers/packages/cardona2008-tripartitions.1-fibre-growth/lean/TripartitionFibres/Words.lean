module

public import TripartitionFibres.Colours
public import TripartitionFibres.Names

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

open Spine Network
namespace Spine
variable {k m : ℕ}

def word (w : Fin m → Option (Fin k)) : Assignment (k+m) k := fun i =>
  if h : i.val ≤ k then finSuccEquiv k ⟨i.val,by omega⟩
  else w ⟨i.val-k-1,by omega⟩

theorem word_ok (w : Fin m → Option (Fin k)) : Anchored (word w) := by
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := (finSuccEquiv k).surjective j
    refine ⟨⟨i.val,by omega⟩,?_⟩
    simp [word,show i.val ≤ k by omega]
  · simp [word]

def atPos (k : ℕ) (i : Fin m) : Fin (k+m+1) := ⟨k+1+i.val,by omega⟩

theorem word_at (w : Fin m → Option (Fin k)) (i : Fin m) :
    word w (atPos k i) = w i := by
  unfold word
  split
  · rename_i h
    simp [atPos] at h
    omega
  · congr 1
    apply Fin.ext
    dsimp [atPos]
    omega

theorem word_inj : Function.Injective (word (m:=m) (k:=k)) := by
  intro u v he
  funext i
  rw [← word_at u i,he,word_at]

def star (hk : 0 < k) (i j : Fin m) : Option (Fin k) :=
  if j = i then some ⟨0,hk⟩ else none

theorem star_inj (hk : 0 < k) : Function.Injective (star (m:=m) hk) := by
  intro i j he
  by_contra hn
  have := congrFun he i
  simp [star,hn] at this

theorem star_equal (hk : 0 < k) (i j : Fin m) :
    many (word (star hk i)) = many (word (star hk j)) := by
  let e := Equiv.swap (atPos k i) (atPos k j)
  have he (v) : word (star hk i) v = word (star hk j) (e v) := by
    by_cases hi : v = atPos k i
    · rw [hi,word_at,show e (atPos k i) = atPos k j from Equiv.swap_apply_left _ _,word_at]
      simp [star]
    by_cases hj : v = atPos k j
    · rw [hj,word_at,show e (atPos k j) = atPos k i from Equiv.swap_apply_right _ _,word_at]
      simp [star,eq_comm]
    rw [show e v = v from by simp [e,Equiv.swap_apply_def,hi,hj]]
    unfold word
    split
    · rfl
    · rename_i h
      have hn : ∀ l : Fin m, v ≠ atPos k l → (⟨v.val-k-1,by omega⟩ : Fin m) ≠ l := by
        intro l hl he
        apply hl
        have := congrArg Fin.val he
        apply Fin.ext
        dsimp [atPos] at *
        omega
      simp [star,hn _ hi,hn _ hj]
  funext j'
  unfold many
  exact Finset.card_bij (fun v _ => e v)
    (fun v hv => mem_filter.mpr ⟨mem_univ _,(he v).symm.trans (mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h => e.injective h) (fun v hv =>
      ⟨e.symm v,mem_filter.mpr ⟨mem_univ _,by rw [he,Equiv.apply_symm_apply];exact
        (mem_filter.mp hv).2⟩,e.apply_symm_apply v⟩)

end Spine

theorem support_on_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : ℕ → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let w := fun i (_ : Fin i) => (none : Option (Fin k))
  refine ⟨fun i => full (word (w i)),fun i => arbitrary _ (word_ok _).onto,
    fun i j => same_support (word_ok _) (word_ok _),?_⟩
  rintro i j hn ⟨e,_⟩
  have h : Fintype.card (Spot (k+i) k) = Fintype.card (Spot (k+j) k) := Fintype.card_congr e
  rw [spot_card,spot_card] at h
  omega

theorem infinite_common_support {n : ℕ} (hn : 4 ≤ n) :
    ∃ G : ℕ → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact support_on_two (by omega)

theorem multiset_on_three {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  have hk : 0 < k := by omega
  exact ⟨fun i => full (word (star hk i)),fun i => arbitrary _ (word_ok _).onto,
    fun i j => mass_eq (word_ok _) (word_ok _) (star_equal hk i j),
    fun i j hn e => hn (star_inj hk (word_inj (assignments_equal _ _ e)))⟩

theorem unbounded_multiset_fibres {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact multiset_on_three (by omega) m

end TripartitionFibresChallenge
