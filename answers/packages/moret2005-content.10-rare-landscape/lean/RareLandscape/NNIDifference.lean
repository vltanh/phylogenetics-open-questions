module

public import RareLandscape.NNIMove

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

variable [Fintype V]
variable {T U : Tree X V} {a b x y : V}

def mismatchSet (η ξ : V → Bool) : Finset V := univ.filter fun u => η u ≠ ξ u

lemma mem_mismatchBoundary (T : Tree X V) (η ξ : V → Bool) (e : Sym2 V) :
    e ∈ treeBoundary T (mismatchSet η ξ) ↔
      (e ∈ flipEdges T η ∧ e ∉ flipEdges T ξ) ∨
      (e ∈ flipEdges T ξ ∧ e ∉ flipEdges T η) := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [mem_treeBoundary,mem_flip,mem_flip]
    cases hu : η u <;> cases hv : η v <;> cases h' : ξ u <;> cases g : ξ v <;>
      simp [mismatchSet,hu,hv,h',g]

lemma mismatch_lower (T : Tree X V) (η ξ : V → Bool) (hl : ∀ x, η (T.leaf x) = ξ (T.leaf x))
    (hn : η ≠ ξ) : (mismatchSet η ξ).card + 2 ≤ (treeBoundary T (mismatchSet η ξ)).card := by
  apply treeBoundary_lower
  · obtain ⟨u,h⟩ := Function.ne_iff.mp hn
    exact ⟨u, by simp [mismatchSet,h]⟩
  · intro x
    simp [mismatchSet,hl x]

lemma low_equal (T : Tree X V) (η ξ : V → Bool) (hl : ∀ x, η (T.leaf x) = ξ (T.leaf x))
    (h : numFlips T η ≤ 1) (g : numFlips T ξ ≤ 1) : η = ξ := by
  by_contra hn
  have hm := mismatch_lower T η ξ hl hn
  have hs : treeBoundary T (mismatchSet η ξ) ⊆ flipEdges T η ∪ flipEdges T ξ := by
    intro e he
    rw [mem_mismatchBoundary] at he
    exact mem_union.mpr (he.imp And.left And.left)
  have hu := (card_le_card hs).trans (card_union_le _ _)
  rw [flip_card,flip_card] at hu
  obtain ⟨u,hne⟩ := Function.ne_iff.mp hn
  have hp := card_pos.mpr (show (mismatchSet η ξ).Nonempty from ⟨u,by simp [mismatchSet,hne]⟩)
  omega

lemma triple_not_two (T : Tree X V) (η ξ : V → Bool) (hl : ∀ u, η (T.leaf u) = ξ (T.leaf u))
    {f g k : Sym2 V} (hf : f ∈ flipEdges T ξ) (hg : g ∈ flipEdges T ξ)
    (hg' : k ∈ flipEdges T ξ) (hne : f ≠ g) (hne' : f ≠ k) (dis : ∀ v ∈ g, v ∉ k)
    (ht : flipEdges T ξ ⊆ {f,g,k}) (hc : f ∈ flipEdges T η)
    (hc' : numFlips T η ≤ 2) : False := by
  have hcnt : ((flipEdges T η).erase f).card ≤ 1 := by
    rw [card_erase_of_mem hc, flip_card]; omega
  have hgk : g ≠ k := by
    rintro rfl
    induction g using Sym2.inductionOn with
    | _ u v => exact dis u (by simp) (by simp)
  have hor : g ∉ flipEdges T η ∨ k ∉ flipEdges T η := by
    by_contra! h
    exact hgk (card_le_one.mp hcnt g (mem_erase.mpr ⟨hne.symm,h.1⟩) k
      (mem_erase.mpr ⟨hne'.symm,h.2⟩))
  have hn : η ≠ ξ := by
    rintro rfl
    exact hor.elim (fun h => h hg) (fun h => h hg')
  have hm := mismatch_lower T η ξ hl hn
  let B := treeBoundary T (mismatchSet η ξ)
  let R := (flipEdges T η).erase f
  have sub : B ⊆ insert g (insert k R) := by
    intro e he
    rcases (mem_mismatchBoundary T η ξ e).mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨by rintro rfl; exact hb hf,ha⟩))
    · have : e ∈ ({f,g,k} : Finset (Sym2 V)) := ht ha
      simp only [mem_insert,mem_singleton] at this
      rcases this with rfl|rfl|rfl
      · exact False.elim (hb hc)
      · simp
      · simp
  have h3 : B.card ≤ 3 := by
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right hcnt 1)) 1))
  have hm₀ : 0 < (mismatchSet η ξ).card := by
    obtain ⟨u,hne⟩ := Function.ne_iff.mp hn
    exact card_pos.mpr ⟨u,by simp [mismatchSet,hne]⟩
  change (mismatchSet η ξ).card + 2 ≤ B.card at hm
  have hgm : g ∈ B := by
    by_contra hg
    have s : B ⊆ insert k R := fun e he => (mem_insert.mp (sub he)).resolve_left
      (fun eq => hg (eq ▸ he))
    have := (card_le_card s).trans (card_insert_le _ _)
    change R.card ≤ 1 at hcnt
    omega
  have hkm : k ∈ B := by
    by_contra hk
    have s : B ⊆ insert g R := by
      intro e he
      rcases mem_insert.mp (sub he) with eq | h
      · exact mem_insert.mpr (.inl eq)
      · exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun eq => hk (eq ▸ he)))
    have := (card_le_card s).trans (card_insert_le _ _)
    change R.card ≤ 1 at hcnt
    omega
  obtain ⟨v,hv,hg⟩ := (mem_filter.mp hgm).2.1
  obtain ⟨w,hw,hk⟩ := (mem_filter.mp hkm).2.1
  have hwv := card_le_one.mp (show (mismatchSet η ξ).card ≤ 1 by omega) w hw v hv
  exact dis v hg (hwv ▸ hk)

end RareLandscapeProof
