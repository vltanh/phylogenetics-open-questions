module
public import MultideckUpper
public import SpineReconstruction
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction.Finite
open LeafGrowth UniversalHeight

/-- Counting by the root recursion avoids explicitly listing all leaf subsets. -/
def count : Tree→Tree→ℕ
  | .leaf,.leaf=>1
  | .leaf,.node _ _=>0
  | .node A B,t=>count A t+count B t+
      match t with
      | .leaf=>0
      | .node a b=>if code a=code b then count A a*count B a
        else count A a*count B b+count A b*count B a
termination_by structural H _=>H

theorem count_eq (H t:Tree) : count H t=multiplicity t H := by
  induction H generalizing t with
  | leaf=>cases t with
    | leaf=>rfl
    | node a b=>simp [count,multiplicity,cards,code,(fork_pos ..).ne]
  | node A B ia ib=>cases t with
    | leaf=>simp [count,multiplicity,cards,code,cross_tip,ia,ib]
    | node a b=>simp [count,multiplicity,cards,code,cross_join,ia,ib,Nat.add_assoc]

theorem check_iff (t H:Tree) : displays t H=true ↔ Emb t H := by
  refine ⟨displays_sound,?_⟩
  intro e
  induction e with
  | leaf H=>cases H <;> rfl
  | @left s A B _ ih=>cases s <;> simp_all [displays,checkHost]
  | @right s A B _ ih=>cases s <;> simp_all [displays,checkHost]
  | branch ea eb ia ib=>simp_all [displays,checkHost]
  | flip ea eb ia ib=>simp_all [displays,checkHost]

def observe (multi:Bool) (H t:Tree) := if multi then count H t else if displays t H then 1 else 0

def equalAt (multi:Bool) (k:ℕ) (A B:Tree) := ∀t,leaves t=k → observe multi A t=observe multi B t
def determines (multi:Bool) (n k:ℕ) := ∀A B:Tree,leaves A=n→leaves B=n→equalAt multi k A B→code A=code B

theorem eq_multi {k A B} : equalAt true k A B ↔ SameMulti k A B := by simp [equalAt,SameMulti,observe,count_eq]
theorem eq_set {k A B} : equalAt false k A B ↔ SameSet k A B := by
  simp only [equalAt,observe,SameSet]
  constructor
  · intro h t st
    have q:=h t st;rw [←check_iff,←check_iff]
    split_ifs at q <;> simp_all
  · intro h t st
    have q:=h t st;rw [←check_iff,←check_iff] at q
    split_ifs <;> simp_all

theorem observed_code {s t H J:Tree} (m:Bool) (target:code s=code t) (host:code H=code J) :
    observe m H s=observe m J t := by
  have z:=congrFun (host_invariant host) s
  simp only [profile,Int.natCast_inj] at z
  have q:multiplicity s H=multiplicity t J:=z.trans (by simp [multiplicity,target])
  cases m with
  | true=>simpa [observe,count_eq] using q
  | false=>
    simp only [observe]
    have e:displays s H=true ↔ displays t J=true:=by rw [check_iff,check_iff,←positive_iff,←positive_iff,q]
    split_ifs <;> simp_all

inductive Key where
  | tag (i:ℕ)
  | test (card:Tree) (threshold:ℕ) (below above:Key)
def identify (m:Bool) (H:Tree) : Key→ℕ
  | .tag i=>i
  | .test p q l r=>if observe m H p<q then identify m H l else identify m H r

def legal (k:ℕ) : Key→Bool
  | .tag _=>true
  | .test card _ u v=>(leaves card==k) && legal k u && legal k v

theorem fixed_id {k m A B} (eq:equalAt m k A B) (c:Key) (ok:legal k c=true) :
    identify m A c=identify m B c := by
  induction c with
  | tag=>rfl
  | test card q u v lu lv=>
    simp only [legal,Bool.and_eq_true,beq_iff_eq] at ok
    simp only [identify,eq card ok.1.1,lu ok.1.2,lv ok.2]

def upperCheck (n k:ℕ) (m:Bool) (c:Key) := legal k c &&
  ((shapes n).map (fun t=>identify m t c) == List.range (shapes n).length)

private theorem unique_map {α β:Type} {f:α→β} {a b:α} {xs:List α}
    (uniq:(xs.map f).Nodup) (ma:a∈xs) (mb:b∈xs) (eq:f a=f b) : a=b := by
  induction xs with
  | nil=>simp at ma
  | cons x xs ih=>
    simp only [List.map_cons,List.nodup_cons] at uniq
    simp only [List.mem_cons] at ma mb
    rcases ma with rfl|ha <;> rcases mb with rfl|hb
    · rfl
    · exact (uniq.1 (List.mem_map.mpr ⟨_,hb,eq.symm⟩)).elim
    · exact (uniq.1 (List.mem_map.mpr ⟨_,ha,eq⟩)).elim
    · exact ih uniq.2 ha hb

theorem check_upper {m n k} {c:Key} (h:upperCheck n k m c=true) : determines m n k := by
  simp only [upperCheck,Bool.and_eq_true,beq_iff_eq] at h
  intro A B sa sb agree
  obtain ⟨a,ma,ea⟩:=shapes_complete A
  obtain ⟨b,mb,eb⟩:=shapes_complete B
  rw [sa] at ma;rw [sb] at mb
  have h':equalAt m k a b:=by
    intro t st
    rw [←observed_code m (s:=t) rfl ea,←observed_code m (s:=t) rfl eb];exact agree _ st
  have same:=unique_map (h.2 ▸ List.nodup_range) ma mb (fixed_id h' c h.1)
  exact ea.trans (same ▸ eb.symm)

def lowerCheck (n k:ℕ) (m:Bool) (A B:Tree) := (leaves A==n) && (leaves B==n) &&
  (code A != code B) && (shapes k).all (fun t=>observe m A t==observe m B t)

theorem check_lower {m n k} {A B:Tree} (h:lowerCheck n k m A B=true) (kn:k≤n) :
    ∀i,i≤k → ¬determines m n i := by
  simp only [lowerCheck,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  have sa:=h.1.1.1;have sb:=h.1.1.2
  have known:equalAt m k A B:=by
    intro t st;obtain ⟨p,mp,eq⟩:=shapes_complete t;rw [st] at mp
    have z:=beq_iff_eq.mp (List.all_eq_true.mp h.2 _ mp)
    rw [observed_code m eq (H:=A) rfl,observed_code m eq (H:=B) rfl];exact z
  intro i le recon
  apply h.1.2 (recon _ _ sa sb ?_)
  by_cases pos : 0 < i
  · cases m with
    | true=>exact eq_multi.mpr (multi_down pos le kn sa sb (eq_multi.mp known))
    | false=>exact eq_set.mpr (set_down le (by omega) (by omega) (eq_set.mp known))
  · intro t ht;have:=leaves_pos t;omega

/-- The exact least determining card size for the selected observation. -/
def Exact (m:Bool) (n k:ℕ) := determines m n k ∧ ∀i,i<k → ¬determines m n i

end TreeReconstruction.Finite
