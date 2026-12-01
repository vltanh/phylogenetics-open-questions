module
public import LinearQuartets.SmallModels

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private theorem trans_right_injective {j k n : ℕ} (e : Scope k n)
    {a b : Scope j k} (h : a.trans e = b.trans e) : a = b := by
  ext i
  exact e.injective (congrArg (fun f : Scope j n => f i) h)

private theorem local_holes_unique {k n : ℕ} (P : PartialSystem n)
    (hP : LinearHoles P) (e : Scope k n) (hk : k ≤ 6) :
    ∀ a b : Cell k, partialPull P e a = none → partialPull P e b = none → a = b := by
  intro a b ha hb
  apply trans_right_injective e
  exact holes_unique_in_scope P hP e hk (a.trans e) (b.trans e)
    (taxa_trans_subset a e) (taxa_trans_subset b e) ha hb

private theorem local_five_for_scope {n : ℕ} (P : PartialSystem n)
    (hP : LinearHoles P) (hl : LocalThree P) (e : Scope 5 n) : LocalExtension P e :=
  local_five_exists (partialPull P e) (hl.1 e) (local_holes_unique P hP e (by decide))

private theorem local_six_for_scope {n : ℕ} (P : PartialSystem n)
    (hP : LinearHoles P) (hl : LocalThree P) (e : Scope 6 n)
    (c : Cell n) (hc : taxa c ⊆ taxa e) (hp : P c = none) : LocalExtension P e := by
  obtain ⟨d,hd⟩ := factor_embedding c e hc
  apply local_six_exists (partialPull P e) (hl.2 e) (local_holes_unique P hP e (by decide))
  refine ⟨d,?_⟩
  simpa only [partialPull,hd] using hp

private theorem restrict_local_extension {j k n : ℕ} (P : PartialSystem n)
    (e : Scope k n) (f : Scope j n) (d : Scope j k) (hd : d.trans e = f)
    (Q : System k) (hQ : Extends Q (partialPull P e)) :
    Extends (pull Q d) (partialPull P f) := by
  intro c v hv
  apply hQ (c.trans d) v
  change P (c.trans (d.trans e)) = some v
  rw [hd]
  exact hv

/-- Five-taxon completions agree wherever their supports overlap. -/
theorem five_patches_coherent {n : ℕ} (hn : 6 ≤ n) (P : PartialSystem n)
    (hP : LinearHoles P) (hl : LocalThree P)
    (a b : Scope 5 n) (A B : System 5)
    (hA : TreeLike A ∧ Extends A (partialPull P a))
    (hB : TreeLike B ∧ Extends B (partialPull P b))
    (ca cb : Cell 5) (he : ca.trans a = cb.trans b) : A ca = B cb := by
  cases hp : P (ca.trans a) with
  | some v =>
      have hpa : partialPull P a ca = some v := hp
      have hpb : partialPull P b cb = some v := by simpa only [partialPull,← he] using hp
      exact (hA.2 ca v hpa).trans (hB.2 cb v hpb).symm
  | none =>
      have hca : taxa (ca.trans a) ⊆ taxa a := taxa_trans_subset ca a
      have hcb : taxa (ca.trans a) ⊆ taxa b := he.symm ▸ taxa_trans_subset cb b
      obtain ⟨e,ha,hb⟩ := common_six_scope hn a b (ca.trans a) hca hcb
      obtain ⟨d,hd⟩ := factor_embedding a e ha
      obtain ⟨f,hf⟩ := factor_embedding b e hb
      obtain ⟨Q,hQt,hQe⟩ := local_six_for_scope P hP hl e (ca.trans a)
        (subset_trans hca ha) hp
      have hAe : A = pull Q d := local_five_unique (partialPull P a)
        (local_holes_unique P hP a (by decide)) A (pull Q d) hA.1
        (pull_treeLike Q d hQt) hA.2 (restrict_local_extension P e a d hd Q hQe)
      have hBe : B = pull Q f := local_five_unique (partialPull P b)
        (local_holes_unique P hP b (by decide)) B (pull Q f) hB.1
        (pull_treeLike Q f hQt) hB.2 (restrict_local_extension P e b f hf Q hQe)
      have hdf : ca.trans d = cb.trans f := by
        apply trans_right_injective e
        change ca.trans (d.trans e) = cb.trans (f.trans e)
        rw [hd,hf]
        exact he
      rw [hAe,hBe]
      exact congrArg Q hdf

/-- Concrete gluing of the actual five-taxon quartet tables. -/
theorem linear_local_completion {n : ℕ} (hn : 5 ≤ n) (P : PartialSystem n)
    (hP : LinearHoles P) (hl : LocalThree P) :
    ∃ Q : System n, TreeLike Q ∧ Extends Q P := by
  classical
  by_cases hn6 : 6 ≤ n
  · have hex : ∀ e : Scope 5 n, ∃ W : System 5,
        TreeLike W ∧ Extends W (partialPull P e) := local_five_for_scope P hP hl
    choose W hW using hex
    have hin : ∀ c : Cell n, ∃ e : Scope 5 n, ∃ d : Cell 5, d.trans e = c := by
      intro c
      obtain ⟨e,he⟩ := containing_scope c (by decide) hn
      obtain ⟨d,hd⟩ := factor_embedding c e he
      exact ⟨e,d,hd⟩
    choose chart coord hcoord using hin
    let Q : System n := fun c => W (chart c) (coord c)
    have hrestrict : ∀ e : Scope 5 n, pull Q e = W e := by
      intro e
      funext c
      exact five_patches_coherent hn6 P hP hl (chart (c.trans e)) e
        (W (chart (c.trans e))) (W e) (hW _) (hW e)
        (coord (c.trans e)) c (hcoord (c.trans e))
    refine ⟨Q,?_,?_⟩
    · intro e
      obtain ⟨r,hr⟩ := (hW e).1 (OrderEmbedding.refl (Fin 5))
      refine ⟨r,?_⟩
      funext i
      have hh := congrFun (hrestrict e) (cell5 i)
      exact hh.trans (congrFun hr i)
    · intro c v hv
      apply (hW (chart c)).2 (coord c) v
      change P ((coord c).trans (chart c)) = some v
      rw [hcoord c]
      exact hv
  · have hn5 : n = 5 := by omega
    subst n
    have hh := local_five_for_scope P hP hl (OrderEmbedding.refl (Fin 5))
    simpa only [LocalExtension,partialPull] using hh

/-- Once a compatible completion exists, linear holes force its uniqueness. -/
theorem linear_completion_unique {n : ℕ} (hn : 5 ≤ n) (P : PartialSystem n)
    (hP : LinearHoles P) (Q R : System n) (hQ : TreeLike Q) (hR : TreeLike R)
    (heQ : Extends Q P) (heR : Extends R P) : Q = R := by
  funext c
  obtain ⟨e,he⟩ := containing_scope c (by decide) hn
  obtain ⟨d,hd⟩ := factor_embedding c e he
  have hh := local_five_unique (partialPull P e) (local_holes_unique P hP e (by decide))
    (pull Q e) (pull R e) (pull_treeLike Q e hQ) (pull_treeLike R e hR)
    (pull_extends Q P e heQ) (pull_extends R P e heR)
  have hv := congrFun hh d
  simpa only [pull,hd] using hv

theorem extension_threeCompatible {n : ℕ} (P : PartialSystem n) (Q : System n)
    (hQ : TreeLike Q) (he : Extends Q P) : ThreeCompatible P := by
  intro a b c x y z ha hb hc
  exact ⟨Q,hQ,he a x ha,he b y hb,he c z hc⟩

theorem threeCompatible_local {n : ℕ} (P : PartialSystem n) (h : ThreeCompatible P) :
    LocalThree P := ⟨fun e => pull_threeCompatible P e h, fun e => pull_threeCompatible P e h⟩

/-- Main local theorem: triples contained in at most six taxa suffice. -/
theorem linear_completion_iff_local_three {n : ℕ} (hn : 5 ≤ n)
    (P : PartialSystem n) (hP : LinearHoles P) :
    (∃! Q : System n, TreeLike Q ∧ Extends Q P) ↔ LocalThree P := by
  constructor
  · rintro ⟨Q,hQ,_⟩
    exact threeCompatible_local P (extension_threeCompatible P Q hQ.1 hQ.2)
  · intro hl
    obtain ⟨Q,hQ⟩ := linear_local_completion hn P hP hl
    refine ⟨Q,hQ,?_⟩
    intro R hR
    exact linear_completion_unique hn P hP R Q hR.1 hQ.1 hR.2 hQ.2

/-- The requested extension of the complete-system triplewise theorem. -/
theorem linear_completion_iff_three {n : ℕ} (hn : 5 ≤ n)
    (P : PartialSystem n) (hP : LinearHoles P) :
    (∃! Q : System n, TreeLike Q ∧ Extends Q P) ↔ ThreeCompatible P := by
  constructor
  · rintro ⟨Q,hQ,_⟩
    exact extension_threeCompatible P Q hQ.1 hQ.2
  · intro ht
    exact (linear_completion_iff_local_three hn P hP).mpr (threeCompatible_local P ht)

end LinearQuartets
