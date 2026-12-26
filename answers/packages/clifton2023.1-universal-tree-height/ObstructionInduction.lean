module
public import ObstructionSemantics
import Mathlib.Tactic

@[expose] public section
namespace UniversalHeight.Obstruction
open LeafGrowth

def Safe (H : Tree) :=
  (leaves H≤14 → ∃x∈smallFront (leaves H),Upper x.d H) ∧
  (leaves H≤28 → ∀t∈forb (leaves H),¬Contains t H)

theorem safe_leaf : Safe .leaf := by
  constructor
  · intro _
    have existsLeaf : (smallFront 1).any (fun x => x.d==1)=true := by decide
    obtain ⟨x,mem,eq⟩ := List.any_eq_true.mp existsLeaf
    exact ⟨x,mem,by simpa [beq_iff_eq.mp eq] using leaf_upper⟩
  · intro _ t m; simp [leaves,forb] at m

theorem bounded_projected (cert : ∀n≤28,layer n=true) {i : ℕ} (h : i≤14)
    {x : Entry} (mem : x∈smallFront i) : projected x=true := by
  have ch := cert i (by omega)
  simp only [layer,ite_eq_left h,Bool.and_eq_true] at ch
  exact List.all_eq_true.mp ch.1.1 _ mem

theorem safe_sorted (cert : ∀n≤28,layer n=true) {A B : Tree} (l : leaves A≤leaves B)
    (ha : Safe A) (hb : Safe B) : Safe (.node A B) := by
  let a := leaves A
  let b := leaves B
  let n := a+b
  have sort : a≤b := l
  have ap : 0<a := leaves_pos A
  have eq : n-a=b := by dsimp [n]; omega
  have mem : a∈List.range (n/2+1) := by
    simp only [List.mem_range]; dsimp [n]; omega
  have ne : (a==0)=false := by simp [show a≠0 by omega]
  have size : leaves (.node A B)=n := rfl
  have upper (ns : n≤14) : ∃x∈smallFront n,Upper x.d (.node A B) := by
    have an : a≤14 := by dsimp [n] at ns; omega
    have bn : b≤14 := by dsimp [n] at ns; omega
    obtain ⟨x,xm,xu⟩ := ha.1 an
    obtain ⟨y,ym,yu⟩ := hb.1 bn
    have ch := cert n (by omega)
    simp only [layer,ite_eq_left ns,Bool.and_eq_true] at ch
    have step := List.all_eq_true.mp ch.2 a mem
    simp only [ne,Bool.false_or,eq] at step
    obtain ⟨z,zm,sub⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp step x xm) y ym)
    refine ⟨z,zm,?_⟩
    intro i e
    exact sub_iff.mp sub i (join_upper xu yu (bounded_projected cert an xm) (bounded_projected cert bn ym) i e)
  constructor
  · simpa only [size] using upper
  · rw [size]
    intro ns t tm both
    have ch := cert n ns
    by_cases low : n≤14
    · obtain ⟨x,xm,xu⟩ := upper low
      simp only [layer,ite_eq_left low,Bool.and_eq_true] at ch
      have impossible := List.all_eq_true.mp (List.all_eq_true.mp ch.1.2 t tm) x xm
      simp [both.sub_upper xu] at impossible
    · have an : a≤14 := by dsimp [n] at ns; omega
      have bn : b≤28 := by dsimp [n] at ns; omega
      obtain ⟨x,xm,xu⟩ := ha.1 an
      simp only [layer,ite_eq_right low] at ch
      have step := List.all_eq_true.mp ch a mem
      simp only [ne,Bool.false_or,eq] at step
      have test := List.all_eq_true.mp (List.all_eq_true.mp step t tm) x xm
      have valid := clauses_sound xu (bounded_projected cert an xm)
        (rs:=rules.filter (fun r => t.testBit r.i))
        (fun r hr => (List.mem_filter.mp hr).1) (fun r hr => both.at r.i (List.mem_filter.mp hr).2)
      obtain ⟨s,sm,sub⟩ := List.any_eq_true.mp test
      exact hb.2 bn s sm ((forced_sound valid).subset sub)

theorem swap_emb {T A B : Tree} : Emb T (.node A B) ↔ Emb T (.node B A) := by
  rw [emb_iff,emb_iff,deck,deck,merge_comm]

theorem safe_swap {A B : Tree} (s : Safe (.node A B)) : Safe (.node B A) := by
  have size : leaves (.node B A)=leaves (.node A B) := Nat.add_comm ..
  constructor
  · intro small; obtain ⟨x,xm,xu⟩ := s.1 (size ▸ small)
    exact ⟨x,size ▸ xm,fun _ e => xu _ (swap_emb.mp e)⟩
  · intro small t mem both
    apply s.2 (size ▸ small) t (size ▸ mem)
    intro i bit
    obtain ⟨j,h,e⟩ := both i bit
    exact ⟨j,h,swap_emb.mp e⟩

theorem safe_all (cert : ∀n≤28,layer n=true) (H : Tree) : Safe H := by
  induction H with
  | leaf => exact safe_leaf
  | node A B ha hb =>
    rcases le_total (leaves A) (leaves B) with h|h
    · exact safe_sorted cert h ha hb
    · exact safe_swap (safe_sorted cert h hb ha)

def pad : ℕ→Tree→Tree
  | 0,H => H
  | k+1,H => .node .leaf (pad k H)

theorem pad_size (k : ℕ) (H : Tree) : leaves (pad k H)=leaves H+k := by
  induction k with
  | zero => simp [pad]
  | succ k ih => simp only [pad,leaves,ih]; omega

theorem pad_emb {S H : Tree} (e : Emb S H) (k : ℕ) : Emb S (pad k H) := by
  induction k with
  | zero => exact e
  | succ k ih => exact Emb.right ih

set_option maxRecDepth 20000 in
theorem obstruction_lower_of_layers (cert : ∀n≤28,layer n=true)
    (H : Tree) (h : Contains target H) : 28≤leaves H := by
  by_contra! low
  let K := pad (27-leaves H) H
  have sz : leaves K=27 := by dsimp [K]; rw [pad_size]; omega
  have tmem : target∈forb (leaves K) := by rw [sz]; decide
  apply (safe_all cert K).2 (by omega) target tmem
  intro j bit
  obtain ⟨i,eq,e⟩ := h j bit
  exact ⟨i,eq,pad_emb e _⟩

theorem height_obstruction_of_layers (cert : ∀n≤28,layer n=true)
    (H : Tree) (h : Contains heightTarget H) : 29≤leaves H := by
  by_contra! low
  let K := pad (28-leaves H) H
  have sz : leaves K=28 := by dsimp [K]; rw [pad_size]; omega
  have tmem : heightTarget∈forb (leaves K) := by rw [sz]; decide
  apply (safe_all cert K).2 sz.le heightTarget tmem
  intro j bit
  obtain ⟨i,eq,e⟩ := h j bit
  exact ⟨i,eq,pad_emb e _⟩

theorem contains_of_emb {t : Nat} (bound : t<2^61) {H : Tree}
    (has : ∀i:Ix,t.testBit i=true → Emb (pat i) H) : Contains t H := by
  intro j bit
  have inRange : j<61 := by
    by_contra! h
    have lim : t<2^j := bound.trans_le (Nat.pow_le_pow_right (by decide) h)
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow lim).symm.trans bit)
  let i : Ix := ⟨j,inRange⟩
  exact ⟨i,rfl,has i bit⟩

set_option maxRecDepth 20000 in
theorem universal_lower_of_layers (cert : ∀n≤28,layer n=true)
    (H : Tree) (u : Universal 12 H) : 28≤leaves H := by
  apply obstruction_lower_of_layers cert H (contains_of_emb (by decide) ?_)
  have size : ∀k:Ix,target.testBit k=true → leaves (pat k)=12 := by decide +kernel
  exact fun i b => u (pat i) (size i b)

set_option maxRecDepth 20000 in
theorem universal_height_of_layers (cert : ∀n≤28,layer n=true)
    (H : Tree) (u : Universal 12 H) (sz : leaves H=28) : height H=11 := by
  have lo : 11≤height H := universal_height u
  by_contra! ne
  have catEmb := (cat_display 12 H).mpr (show 12≤height H by omega)
  have hm : heightTarget∈forb (leaves H) := by rw [sz]; decide
  apply (safe_all cert H).2 sz.le heightTarget hm (contains_of_emb (by decide) ?_)
  have spec : ∀i:Ix,heightTarget.testBit i=true → leaves (pat i)=12 ∨ pat i=cat 12 := by decide +kernel
  intro i bit
  rcases spec i bit with s|s
  · exact u _ s
  · rwa [s]

end UniversalHeight.Obstruction
