module
public import LevelTwoWern.Blobs
public import LevelTwoWern.Validity
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Relation Theta

private lemma test_core (N : Network) (tip : ℕ → ℕ)
    (test : (∀ a ∈ nodes, a ∈ N.vertices.erase N.root) ∧
      (∀ a ∈ nodes, ∀ b ∈ nodes, UAdj N a b ↔ b ∈ links a) ∧
      (∀ a ∈ N.vertices.erase N.root, a ∉ nodes →
        ∀ z ∈ N.vertices.erase N.root, UAdj N a z → z = tip a)) : Fixed N := by
  refine ⟨test.1,test.2.1,?_⟩
  intro S thick a ha
  obtain ⟨b,_,c,_,ne,p,q⟩ := thick a ha
  by_contra off
  have uniq := test.2.2 a p.1 off
  exact ne ((uniq b p.2.1 p).trans (uniq c q.2.1 q).symm)

lemma first_core : Fixed firstNet := by
  apply test_core _ (fun x => x + 9)
  unfold UAdj RawAdj
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

lemma second_core : Fixed secondNet := by
  apply test_core _ (fun x => exchange x + 9)
  unfold UAdj RawAdj
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem base_cycles :
    ExactLevelTwo firstNet ∧ ExactLevelTwo secondNet ∧ GirthSix firstNet ∧ GirthSix secondNet := by
  exact ⟨exact_two first_core,exact_two second_core,girth first_core,girth second_core⟩

private lemma leaf_neighbour {N : Network} (v : Valid N) {x y z : ℕ} (tip : x ∈ N.leaves)
    (e : (z,x) ∈ N.genetic) (nr : z ≠ N.root) (u : UAdj N x y) : y = z := by
  obtain ⟨_,sub,_,contacts,_,_,parent,_,leaves,_⟩ := v
  have raw (w : ℕ) (r : RawAdj N x w) : w = z := by
    rcases r with r|r
    · rcases mem_union.mp r with g|c
      · have empty := card_eq_zero.mp (leaves x tip)
        have p : (x,w) ∈ N.genetic.filter (fun e => e.1 = x) := mem_filter.mpr ⟨g,rfl⟩
        rw [empty] at p
        exact (notMem_empty _ p).elim
      · exact ((contacts (x,w) c).1 tip).elim
    · rcases mem_union.mp r with g|c
      · exact (parent x (sub tip)).unique g e
      · exact ((contacts (w,x) c).2.1 tip).elim
  rcases u.2.2.2 with r|r
  · exact raw _ r
  · exact (nr (raw _ r.1).symm).elim

private lemma graft_core_step (N : Network) (l z : ℕ) (v : Valid N) (fix : Fixed N)
    (nr : (N.root,0) ∉ N.genetic) (hl : l ∉ N.vertices) (hz : z ∉ N.vertices)
    (g : Valid (graftOne N l z)) (tip : 0 ∈ N.leaves) :
    Fixed (graftOne N l z) ∧ (N.root,0) ∉ (graftOne N l z).genetic := by
  let M := graftOne N l z
  let safe (x : ℕ) := x ≠ 0 ∧ x ≠ l ∧ x ≠ z
  have old {x : ℕ} (hx : x ∈ N.vertices) : x ≠ l ∧ x ≠ z :=
    ⟨fun e => hl (e ▸ hx),fun e => hz (e ▸ hx)⟩
  have root : safe N.root := ⟨(mem_erase.mp (v.2.1 tip)).1.symm,old v.1⟩
  have core {x : ℕ} (hx : x ∈ nodes) : safe x :=
    ⟨fun eq => (show 0 ∉ nodes by decide) (eq ▸ hx),old (mem_erase.mp (fix.live x hx)).2⟩
  have live (x : ℕ) (hx : safe x) :
      x ∈ M.vertices.erase M.root ↔ x ∈ N.vertices.erase N.root := by
    simp only [M,graftOne,mem_erase,mem_insert,hx.2.1,hx.2.2,false_or]
  have raw (x y : ℕ) (hx : safe x) (hy : safe y) : RawAdj M x y ↔ RawAdj N x y := by
    simp only [RawAdj,M,mem_union,graft_arc,show (graftOne N l z).contacts = N.contacts from rfl,
      hx.1,hy.1,hx.2.2,hy.2.2]
    simp [hx.1,hy.1]
  have keep (x y : ℕ) (hx : safe x) (hy : safe y) : UAdj M x y ↔ UAdj N x y := by
    unfold UAdj
    rw [live x hx,live y hy,show M.root = N.root from rfl,
      raw x y hx hy,raw x _ hx root,raw _ y root hy]
  have from_z {y : ℕ} (e : RawAdj M z y) : y = 0 ∨ y = l ∨ (y,z) ∈ M.genetic := by
    rcases e with e|e
    · rcases mem_union.mp e with arc|contact
      · rcases (graft_arc _ _ _ _ _).mp arc with h|h|h
        · exact (hz (vgen v h.1).1).elim
        · exact (hz (vgen v h.1).1).elim
        · exact h.2.imp_right Or.inl
      · exact (hz (vcon v contact).1).elim
    · rcases mem_union.mp e with arc|contact
      · exact .inr (.inr arc)
      · exact (hz (vcon v contact).2.1).elim
  have absent : ¬ RawAdj M z M.root := by
    intro e
    have arc := ((from_z e).resolve_left root.1).resolve_left root.2.1
    rcases (graft_arc _ _ _ _ _).mp arc with h|h|h
    · exact hz (vgen v h.1).2.1
    · exact nr h.1
    · exact root.2.2 h.1
  refine ⟨⟨fun x hx => (live x (core hx)).mpr (fix.live x hx),
    fun x hx y hy => (keep x y (core hx) (core hy)).trans (fix.edge x hx y hy),?_⟩,?_⟩
  · intro S thick
    have avoid (x : ℕ) (hx : x ∈ M.leaves) (ex : (z,x) ∈ M.genetic) : x ∉ S := by
      intro mem
      obtain ⟨u,_,w,_,ne,a,b⟩ := thick x mem
      have nz : z ≠ M.root := root.2.2.symm
      exact ne ((leaf_neighbour g hx ex nz a).trans (leaf_neighbour g hx ex nz b).symm)
    have a0 : 0 ∉ S := avoid 0 (mem_insert_of_mem tip)
      ((graft_arc _ _ _ _ _).mpr (.inr (.inr ⟨rfl,.inl rfl⟩)))
    have al : l ∉ S := avoid l (mem_insert_self _ _)
      ((graft_arc _ _ _ _ _).mpr (.inr (.inr ⟨rfl,.inr rfl⟩)))
    have az : z ∉ S := by
      intro mem
      obtain ⟨u,hu,w,hw,ne,a,b⟩ := thick z mem
      have up (y : ℕ) (hy : y ∈ S) (e : UAdj M z y) : (y,z) ∈ M.genetic := by
        have r := from_z (e.2.2.2.resolve_right (fun h => absent h.1))
        exact (r.resolve_left (fun eq => a0 (eq ▸ hy))).resolve_left (fun eq => al (eq ▸ hy))
      exact ne ((g.2.2.2.2.2.2.1 z a.1).unique (up u hu a) (up w hw b))
    have use {x : ℕ} (hx : x ∈ S) : safe x :=
      ⟨fun e => a0 (e ▸ hx),fun e => al (e ▸ hx),fun e => az (e ▸ hx)⟩
    apply fix.core
    intro x hx
    obtain ⟨u,hu,w,hw,ne,a,b⟩ := thick x hx
    exact ⟨u,hu,w,hw,ne,(keep x u (use hx) (use hu)).mp a,(keep x w (use hx) (use hw)).mp b⟩
  · simp [graft_arc,nr,root.2.2]

lemma graft_core (N : Network) (hn : N = firstNet ∨ N = secondNet)
    (valid : ∀ k, Valid (graft N k) ∧ (graft N k).vertices = Finset.range (17 + 2*k))
    (k : ℕ) : Fixed (graft N k) ∧ ((graft N k).root,0) ∉ (graft N k).genetic := by
  induction k with
  | zero =>
    rcases hn with rfl|rfl
    · exact ⟨first_core,by decide⟩
    · exact ⟨second_core,by decide⟩
  | succ k ih =>
    refine graft_core_step (graft N k) (17+2*k) (18+2*k) (valid k).1 ih.1 ih.2 ?_ ?_
      (valid (k+1)).1 (graft_zero N hn k)
    all_goals rw [(valid k).2,mem_range]; omega

theorem graft_cycles (N : Network) (hn : N = firstNet ∨ N = secondNet)
    (valid : ∀ k, Valid (graft N k) ∧ (graft N k).vertices = Finset.range (17 + 2*k))
    (k : ℕ) : ExactLevelTwo (graft N k) ∧ GirthSix (graft N k) := by
  have fixed := (graft_core N hn valid k).1
  exact ⟨exact_two fixed,girth fixed⟩

end LevelTwoWern
