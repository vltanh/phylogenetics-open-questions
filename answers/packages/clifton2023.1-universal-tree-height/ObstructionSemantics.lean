module
public import ObstructionCheck
import Mathlib.Tactic

@[expose] public section
namespace UniversalHeight.Obstruction
open LeafGrowth

def Upper (d : Nat) (H : Tree) := ∀ i : Ix, Emb (pat i) H → d.testBit i=true
def Contains (d : Nat) (H : Tree) := ∀ i : Nat, d.testBit i=true →
  ∃ j : Ix, j.val=i ∧ Emb (pat j) H

theorem sub_iff {d u : Nat} : sub d u=true ↔ ∀i,d.testBit i=true → u.testBit i=true := by
  simp only [sub,beq_iff_eq,Nat.eq_iff_testBit_eq,Nat.testBit_and]
  constructor
  · intro h i di
    simpa [di] using h i
  · intro h i; cases di:d.testBit i <;> simp [di,h i]

theorem Contains.at {d : Nat} {H : Tree} (h : Contains d H) (i : Ix) (b : d.testBit i=true) :
    Emb (pat i) H := by
  obtain ⟨j,v,e⟩ := h i b
  exact (Fin.ext v : j=i) ▸ e

theorem Contains.insert {d : Nat} {H : Tree} (h : Contains d H) {i : Ix} (e : Emb (pat i) H) :
    Contains (d ||| 2^i.val) H := by
  intro j b
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at b
  rcases b with b|rfl
  · exact h j b
  · exact ⟨i,rfl,e⟩

theorem Contains.subset {t d : Nat} {H : Tree} (h : Contains d H) (b : sub t d=true) :
    Contains t H := fun j e => h j (sub_iff.mp b j e)

theorem Contains.sub_upper {t d : Nat} {H : Tree} (h : Contains t H) (upper : Upper d H) :
    sub t d=true := by
  apply sub_iff.mpr
  intro i b; obtain ⟨j,rfl,e⟩ := h i b; exact upper j e

theorem rows_correct : ∀r∈rules, pat r.i=.node (pat r.l) (pat r.r) := by decide +kernel

theorem index_covered (i : Ix) : i=0 ∨ ∃r∈rules,r.i=i := by
  have v : ∀i:Ix,i=0 ∨ (rules.any fun r => r.i==i)=true := by decide +kernel
  simpa using v i

theorem zero_leaf : pat 0=.leaf := by rfl

theorem leaf_upper : Upper 1 .leaf := by
  intro i h
  rcases index_covered i with rfl|⟨r,m,rfl⟩
  · decide
  · rw [rows_correct r m] at h
    cases h

theorem EmbParts {l r H : Tree} (e : Emb (.node l r) H) : Emb l H ∧ Emb r H := by
  have h := (emb_iff ..).mp e
  obtain ⟨a,b⟩ := children_mem h
  exact ⟨(emb_iff ..).mpr a,(emb_iff ..).mpr b⟩

theorem EmbCases {l r A B : Tree} (e : Emb (.node l r) (.node A B)) :
    Emb (.node l r) A ∨ Emb (.node l r) B ∨ (Emb l A ∧ Emb r B) ∨ (Emb r A ∧ Emb l B) := by
  cases e with
  | left h => exact .inl h
  | right h => exact .inr (.inl h)
  | branch h j => exact .inr (.inr (.inl ⟨h,j⟩))
  | flip h j => exact .inr (.inr (.inr ⟨h,j⟩))

theorem entry_fields {x : Entry} (h : projected x=true) {r : Rule} (m : r∈rules) :
    (x.d.testBit r.l=true → x.a.testBit r.i=true) ∧
    (x.d.testBit r.r=true → x.b.testBit r.i=true) := by
  have z := List.all_eq_true.mp h r m
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at z
  exact ⟨fun y => z.1.resolve_left (by simp [y]),fun y => z.2.resolve_left (by simp [y])⟩

theorem join_upper {x y : Entry} {A B : Tree} (a : Upper x.d A) (b : Upper y.d B)
    (px : projected x=true) (py : projected y=true) : Upper (join x y) (.node A B) := by
  intro i e
  simp only [join,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
  rcases index_covered i with rfl|⟨r,m,rfl⟩
  · exact .inl (.inl (.inl (a 0 (zero_leaf ▸ Emb.leaf _))))
  · have e' := rows_correct r m ▸ e
    obtain ha|hb|⟨al,br⟩|⟨ar,bl⟩ := EmbCases e'
    · exact .inl (.inl (.inl (a r.i (rows_correct r m ▸ ha))))
    · exact .inl (.inl (.inr (b r.i (rows_correct r m ▸ hb))))
    · exact .inl (.inr ⟨(entry_fields px m).1 (a _ al),(entry_fields py m).2 (b _ br)⟩)
    · exact .inr ⟨(entry_fields px m).2 (a _ ar),(entry_fields py m).1 (b _ bl)⟩

/-- A compiled clause is a necessary positive requirement on the second
child for every demanded pattern absent from the first child's upper bound. -/
theorem clauses_sound {x : Entry} {A B : Tree} (up : Upper x.d A) (px : projected x=true)
    {rs : List Rule} (valid : ∀r∈rs,r∈rules) (has : ∀r∈rs,Emb (pat r.i) (.node A B)) :
    ∀q∈clauses rs x, Emb (pat q.1) B ∨ Emb (pat q.2) B := by
  intro q mem
  obtain ⟨r,hr,eq⟩ := List.mem_filterMap.mp mem
  have m := valid r hr
  have shape := rows_correct r m
  have p := entry_fields px m
  have e := has r hr
  unfold clauses at mem
  split at eq
  · simp at eq
  · rename_i nope
    have alt : Emb (pat r.i) B ∨ (Emb (pat r.l) A ∧ Emb (pat r.r) B) ∨
        (Emb (pat r.r) A ∧ Emb (pat r.l) B) := by
      have options :=  (EmbCases (shape ▸ e)).resolve_left (fun j => nope (up _ (shape ▸ j)))
      simpa only [←shape] using options
    split at eq
    · split at eq
      · simp only [Option.some.injEq] at eq; subst q
        rcases alt with e|⟨_,e⟩|⟨_,e⟩
        · exact .inl (EmbParts (shape ▸ e)).2
        · exact .inl e
        · exact .inr e
      · rename_i noR
        simp only [Option.some.injEq] at eq; subst q
        rcases alt with e|⟨_,e⟩|⟨a,_⟩
        · exact .inl (EmbParts (shape ▸ e)).2
        · exact .inl e
        · exact (noR (p.2 (up _ a))).elim
    · rename_i noL
      split at eq
      · simp only [Option.some.injEq] at eq; subst q
        rcases alt with e|⟨a,_⟩|⟨_,e⟩
        · exact .inl (EmbParts (shape ▸ e)).1
        · exact (noL (p.1 (up _ a))).elim
        · exact .inl e
      · rename_i noR
        simp only [Option.some.injEq] at eq; subst q
        rcases alt with e|⟨a,_⟩|⟨a,_⟩
        · exact .inl e
        · exact (noL (p.1 (up _ a))).elim
        · exact (noR (p.2 (up _ a))).elim

theorem forced_sound {B : Tree} {cs : List (Ix×Ix)}
    (valid : ∀q∈cs,Emb (pat q.1) B ∨ Emb (pat q.2) B) : Contains (forced cs) B := by
  induction cs with
  | nil => intro i b; simp [forced] at b
  | cons q qs ih =>
    obtain ⟨i,j⟩ := q
    have h := ih (fun k mem => valid k (List.mem_cons_of_mem _ mem))
    by_cases eq : i=j
    · subst j; simp only [forced,ite_true]
      exact h.insert (or_self_iff.mp (valid _ List.mem_cons_self))
    · simpa [forced,eq] using h

end UniversalHeight.Obstruction
