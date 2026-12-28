module

public import MasnHardness.Zones

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ} {M F : Finset (Triple q)} {e f : Triple q}
  {a : Token q t} {i : Slot q} {c : Axis}
variable {A B C : Set (Point q t)} {x y z : Point q t}
  {s l r : Form (Token q t)} {hq : 0 < q} {h : DegreeThree M}
open Point

def collectedMatching (M : Finset (Triple q)) (A : Set (Point q t)) (n score : ℕ) :=
  ∃ F ⊆ M, Matching F ∧ (∀ e ∈ F, ∀ c, hub c (port e c) ∈ A) ∧
    score ≤ (t+2) + 2*n + F.card

lemma append_matching (hm : Matching F)
    (d : ∀ f ∈ F, ∀ c, port e c ≠ port f c) :
    Matching (insert e F) := by
  rw [matching_iff]
  intro x hx y hy ne c
  rcases mem_insert.mp hx with rfl|g <;> rcases mem_insert.mp hy with rfl|k
  · contradiction
  · exact d y k c
  · exact (d x g c).symm
  · exact matching_iff.mp hm x g y k ne c

lemma join_charge {n : ℕ}
    (P : Span (board hq t) B (.seat i) l)
    (u : B ⊆ A) (v : C ⊆ A) (d : Disjoint B C)
    (left : separated (guards q t) (menu h) l)
    (right : collectedMatching M C n r.tags.card) :
    collectedMatching M A (n+1) (l.tags.card + r.tags.card) := by
  obtain ⟨F,sub,m,used,b⟩ := right
  by_cases small : l.tags.card ≤ 2
  · exact ⟨F,sub,m,fun e he c => v (used e he c),by omega⟩
  obtain ⟨s,f,g⟩ := left _ l.contains_self (no_guard P)
  have k := card_le_card g
  obtain ⟨e,mem,rfl⟩ := large_group f (by omega)
  rw [parcel_card] at k
  have eq := eq_of_subset_of_card_le g (by rw [parcel_card];omega)
  have via : ∀ c, hub c (port e c) ∈ B := by
    intro c
    apply charges (e:=e) (h:=h) P
    rw [eq]
    exact parcel_mem.mpr ⟨_,rfl⟩
  have fresh : ∀ f ∈ F, ∀ c, port e c ≠ port f c := by
    intro f hf c e
    have p := via c
    rw [e] at p
    exact Set.disjoint_left.mp d p (used _ hf c)
  have new : e ∉ F := fun z => fresh _ z 0 rfl
  refine ⟨insert e F,insert_subset mem sub,append_matching m fresh,?_,?_⟩
  · intro x hx c
    rcases mem_insert.mp hx with rfl|p
    · exact u (via c)
    · exact v (used x p c)
  · rw [card_insert_of_notMem new]
    omega

inductive Chain : Point q t → ℕ → Prop
  | start (i : Slot q) : Chain (.spine i) (q-i.val+1)
  | finish : Chain (.trail 0) 0

lemma chain_next (i : Slot q) : Chain (Point.next i : Point q t) (q-i.val) := by
  unfold Point.next
  split
  next h =>
    have e : q-i.val = q-(advance i).val+1 := by rw [adv_eq h];omega
    rw [e]
    exact .start _
  next h =>
    rw [show q-i.val = 0 by omega]
    exact .finish

def proceeds (h : DegreeThree M) (A : Set (Point q t))
    (x : Point q t) (s : Form (Token q t)) :=
  ∀ n, Chain x n → separated (guards q t) (menu h) s →
    ¬ Disjoint s.tags (guards q t) → collectedMatching M A n s.tags.card

lemma final_match (P : Span (board hq t) A (.trail 0) s) :
    collectedMatching M A 0 s.tags.card := by
  have u := card_le_card (all_guard P)
  rw [guard_card] at u
  exact ⟨∅,empty_subset _,by simp [Matching],by simp,by omega⟩

lemma extract (P : Span (board hq t) A x s) : proceeds h A x s := by
  induction P with
  | tip _ e =>
    intro n ch
    cases ch <;> contradiction
  | pass u e g ih =>
    intro n ch l r
    cases ch with
    | finish => exact final_match (.pass u e g)
    | start i =>
      have m := grid_edge.mp e
      rw [output,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact (r (no_guard g)).elim
      · obtain ⟨F,s,mat,v,b⟩ := ih _ (chain_next i) l r
        exact ⟨F,s,mat,v,by omega⟩
  | @fork A x y z l r B C hu e f i j d g k ih it =>
    intro n ch sep kept
    cases ch with
    | finish => exact final_match (.fork hu e f i j d g k)
    | start idx =>
      have m := grid_edge.mp e
      have p := grid_edge.mp f
      rw [output,mem_insert,mem_singleton] at m p
      have sl := sep.sub (Child.left l r).isNode
      have sr := sep.sub (Child.right l r).isNode
      rw [Form.tags,disjoint_union_left] at kept
      rw [Form.tags,card_union_of_disjoint (Span.fork hu e f i j d g k).sound.2.2]
      rcases m with rfl|rfl <;> rcases p with rfl|rfl
      · exact (Set.disjoint_left.mp d g.mem k.mem).elim
      · exact join_charge g i j d sl (it _ (chain_next idx) sr (fun x => kept ⟨no_guard g,x⟩))
      · rw [Nat.add_comm l.tags.card]
        exact join_charge k j i d.symm sr (ih _ (chain_next idx) sl (fun x => kept ⟨x,no_guard k⟩))
      · exact (Set.disjoint_left.mp d g.mem k.mem).elim

lemma matching_le (u : F ⊆ M) (v : Matching F) : F.card ≤ MatchingOpt M := by
  unfold MatchingOpt
  exact le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr u,v⟩)

lemma matching_card (m : Matching M) : M.card ≤ q := by
  have g : Set.InjOn Prod.fst (M : Set (Triple q)) :=
    fun x hx y hy e => Classical.byContradiction fun n => (m _ hx _ hy n).1 e
  rw [← card_image_iff.mpr g]
  exact (card_le_univ _).trans (by simp)

lemma matching_max (M : Finset (Triple q)) :
    ∃ F ⊆ M, Matching F ∧ F.card = MatchingOpt M := by
  let S := M.powerset.filter Matching
  have n : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Matching]⟩⟩
  obtain ⟨F,m,k⟩ := S.exists_mem_eq_sup n card
  exact ⟨F,mem_powerset.mp (mem_filter.mp m).1,(mem_filter.mp m).2,k.symm⟩

lemma tree_upper (hq : 0 < q) (h : DegreeThree M) (t : ℕ)
    (tail : 11*(q+1) ≤ t+2+2*(q+1)) (s : Form (Token q t))
    (a : realizes (canonical (base h t) (base_sound h t)) s)
    (b : realizes (board hq t) s) :
    s.tags.card ≤ t+2+2*(q+1)+MatchingOpt M := by
  by_cases d : Disjoint s.tags (guards q t)
  · have g : s.tags ⊆ univ \ guards q t :=
      fun x m => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp d m⟩
    exact (card_le_card g).trans ((spare_size q t).trans_le (tail.trans (Nat.le_add_right _ _)))
  have fit : Fits s (comb (menu h) (tailForm q t 0)) := fits_of_span a.at_start
  have sep := fit.separate (free_menu h t) (by rw [tail_tags]; exact d)
  rw [tail_tags] at sep
  obtain ⟨F,u,v,_,w⟩ :=
    extract (h:=h) b.at_start _ (Chain.start 0) sep d
  have := matching_le u v
  simp only [Fin.val_zero,Nat.sub_zero] at w
  omega

end
end MasnHardnessChallenge
