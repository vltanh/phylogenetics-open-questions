module
public import LevelTwoWern.Options
public import LevelTwoWern.Cuts
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset
open scoped Classical

lemma Live.symm {N : Network} {h : History} {x y : ℕ} (e : Live N h x y) : Live N h y x := by
  rcases e with ⟨c,mc,u⟩|⟨⟨vx,vy,ne,p⟩,nx,ny⟩
  · exact .inl ⟨c,mc,u.symm⟩
  · refine .inr ⟨⟨vy,vx,ne.symm,?_⟩,ny,nx⟩
    rcases p with g|g|⟨a,b⟩
    · exact .inr (.inl g)
    · exact .inl g
    · exact .inr (.inr ⟨b,a⟩)

private lemma active_contact {N : Network} {h : History} {x y : ℕ}
    (e : Active N h x y) : ContactAdj N x y := by
  obtain ⟨c,mc,d|d⟩ := e
  · exact (Switched.contact_edge ⟨c,mc,d⟩).1
  · exact Or.symm (Switched.contact_edge ⟨c,mc,d⟩).1

lemma Live.adj {N : Network} (v : Valid N) {h : History} {x y : ℕ}
    (e : Live N h x y) : UAdj N x y :=
  (adj_split v x y).mpr (e.elim (fun c => .inr (active_contact c)) (fun p => .inl p.1))

private lemma tip_leaf {N : Network} (F : Frame N) (i : Fin 6) : F.tip i ∈ N.leaves :=
  (F.tips _).mpr ⟨i,rfl⟩

private lemma pos_vertex {N : Network} (F : Frame N) (i : Fin 8) :
    F.pos i ∈ N.vertices.erase N.root := (F.body _).mpr (.inl ⟨i,rfl⟩)

lemma live_pendant {N : Network} (v : Valid N) (s : SimpleSuppression N)
    (F : Frame N) (h : History) (i : Fin 6) : Live N h (F.tip i) (F.pos (port i)) := by
  by_contra absent
  let f (x : ℕ) := decide (x = F.tip i)
  have avoid {x y : ℕ} (e : Live N h x y) : x ≠ F.tip i := by
    rintro rfl
    have eq := (F.pendant i y).mp (e.adj v)
    exact absent (eq ▸ e)
  have const (x y : ℕ) (e : Live N h x y) : f x = f y := by
    simp [f,avoid e,avoid e.symm]
  have eq := live_connected N v s h f const _ _ (v.2.1 (tip_leaf F i)) (pos_vertex F (port i))
  have ne : F.pos (port i) ≠ F.tip i := ((F.pendant i _).mpr rfl).ne.symm
  simp [f,ne] at eq

lemma up_core (N : Network) (v : Valid N) (s : SimpleSuppression N) (F : Frame N) :
    ∀ x y z, ContactAdj N x y → Up N x z → z ≠ N.root → ∃ i, F.pos i = z := by
  intro x y z c u nr
  have vx := ((adj_split v x y).mpr (.inr c)).1
  have back : BackboneAdj N x z := by
    rcases u with g|⟨a,b,ne⟩
    · exact ⟨vx,mem_erase.mpr ⟨nr,(vgen v g).1⟩,(vgen v g).2.2.symm,.inr (.inl g)⟩
    · exact ⟨vx,mem_erase.mpr ⟨nr,(vgen v b).2.1⟩,ne,.inr (.inr ⟨a,b⟩)⟩
  have receive : ∃ h, Takes N h x := by
    rcases c with e|e
    · exact ⟨fun _ => .backward,(x,y),e,.inr ⟨rfl,rfl⟩⟩
    · exact ⟨fun _ => .forward,(y,x),e,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨h,t⟩ := receive
  apply ((F.body z).mp back.2.1).resolve_right
  rintro ⟨i,rfl⟩
  have eq := (F.pendant i x).mp ((adj_split v _ _).mpr (.inl back)).symm
  have live : Live N h x (F.tip i) := by rw [eq]; exact (live_pendant v s F h i).symm
  rcases live with active|⟨_,kept,_⟩
  · exact no_overlap v s back (active_contact active)
  · exact kept ⟨u,t⟩

private lemma coordinates {N : Network} (F : Frame N) :
    ∃ P : ℕ → Fin 8, (∀ i, P (F.pos i) = i) ∧ (∀ i, P (F.tip i) = port i) := by
  let Q := Function.extend F.tip port (fun _ => 0)
  refine ⟨Function.extend F.pos id Q,fun i => F.pos_inj.extend_apply _ _ i,?_⟩
  intro i
  have off : ¬ ∃ j, F.pos j = F.tip i := by
    rintro ⟨j,eq⟩
    exact F.internal j (eq.symm ▸ tip_leaf F i)
  rw [Function.extend_apply' id Q _ off]
  exact F.tip_inj.extend_apply _ _ i

private lemma core_edge {N : Network} (F : Frame N) {P : ℕ → Fin 8}
    (pos : ∀ i, P (F.pos i) = i) (tip : ∀ i, P (F.tip i) = port i)
    {x y : ℕ} (e : UAdj N x y) (ne : P x ≠ P y) : F.pos (P x) = x := by
  rcases (F.body x).mp e.1 with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [pos]
  · have eq := (F.pendant i y).mp e
    exact (ne (by rw [eq,tip,pos])).elim

lemma schedule_spans {N : Network} (v : Valid N) (s : SimpleSuppression N) (F : Frame N)
    {o p : Options} (sc : Schedule F o p) (t u : Transfer) :
    Spans (o.drop t) (p.drop u) := by
  obtain ⟨h,spec⟩ := sc.2.2.2.2 t u
  obtain ⟨P,pos,tip⟩ := coordinates F
  intro f const i j
  have same (x y : ℕ) (e : Live N h x y) : f (P x) = f (P y) := by
    by_contra diff
    have ne : P x ≠ P y := mt (congrArg f) diff
    apply diff
    apply const
    apply (spec (P x) (P y)).mp
    rw [core_edge F pos tip (e.adj v) ne,core_edge F pos tip (e.adj v).symm ne.symm]
    exact e
  have eq := live_connected N v s h (fun x => f (P x)) same _ _
    (pos_vertex F i) (pos_vertex F j)
  simpa only [pos] using eq

private lemma tips_agree {N : Network} (v : Valid N) (s : SimpleSuppression N) (F : Frame N)
    {h : History} {f : ℕ → Bool} (cut : OneCut (Live N h) f) {a b c d : Fin 6}
    (ab : a ≠ b) (cd : c ≠ d) (fa : f (F.tip a) = true) (fb : f (F.tip b) = true)
    (fc : f (F.tip c) = false) (fd : f (F.tip d) = false)
    (i : Fin 6) : f (F.pos (port i)) = f (F.tip i) := by
  by_contra change
  let g (x : ℕ) := if x = F.tip i then f (F.pos (port i)) else f x
  have equal (x y : ℕ) (e : Live N h x y) : g x = g y := by
    by_cases hx : x = F.tip i
    · subst x
      have eq := (F.pendant i y).mp (e.adj v)
      rw [eq]
      simp [g]
    by_cases hy : y = F.tip i
    · subst y
      have eq := (F.pendant i x).mp (e.adj v).symm
      rw [eq]
      simp [g]
    simp only [g,hx,hy,ite_false]
    by_contra ne
    rcases cut _ _ _ _ e (live_pendant v s F h i) ne (Ne.symm change) with ⟨eq,_⟩|⟨_,eq⟩
    · exact hx eq
    · exact hy eq
  have witness {j k : Fin 6} {color : Bool} (ne : j ≠ k)
      (fj : f (F.tip j) = color) (fk : f (F.tip k) = color) :
      ∃ m, g (F.tip m) = color := by
    by_cases ej : j = i
    · subst j
      exact ⟨k,by simp [g,F.tip_inj.ne ne.symm,fk]⟩
    · exact ⟨j,by simp [g,F.tip_inj.ne ej,fj]⟩
  obtain ⟨m,hm⟩ := witness ab fa fb
  obtain ⟨n,hn⟩ := witness cd fc fd
  have eq := live_connected N v s h g equal _ _
    (v.2.1 (tip_leaf F m)) (v.2.1 (tip_leaf F n))
  rw [hm,hn] at eq
  contradiction

lemma schedule_displays {N : Network} (v : Valid N) (s : SimpleSuppression N) (F : Frame N)
    {o p : Options} (sc : Schedule F o p) (a b c d : Fin 6)
    (distinct : ({a,b,c,d} : Finset (Fin 6)).card = 4) :
    Displays N (F.tip a) (F.tip b) (F.tip c) (F.tip d) ↔ Shows o p a b c d := by
  have card : ({F.tip a,F.tip b,F.tip c,F.tip d} : Finset ℕ).card = 4 := by
    simpa using (card_image_of_injective _ F.tip_inj).trans distinct
  have sub : {F.tip a,F.tip b,F.tip c,F.tip d} ⊆ N.leaves := by
    simp [insert_subset_iff,tip_leaf]
  rw [displays_cut N v s _ _ _ _ card sub]
  constructor
  · rintro ⟨h,f,fa,fb,fc,fd,cut⟩
    obtain ⟨t,u,spec⟩ := sc.2.2.2.1 h
    have pairs : a ≠ b ∧ c ≠ d := by
      simp only [card_insert_eq_ite,card_singleton,mem_insert,mem_singleton] at distinct
      split_ifs at distinct <;> grind
    have same := tips_agree v s F cut pairs.1 pairs.2 fa fb fc fd
    refine ⟨t,u,fun i => f (F.pos i),(same a).trans fa,(same b).trans fb,
      (same c).trans fc,(same d).trans fd,?_⟩
    intro x y z w e r k l
    have eq := cut _ _ _ _ ((spec x y).mpr e) ((spec z w).mpr r) k l
    simpa only [F.pos_inj.eq_iff] using eq
  · rintro ⟨t,u,f,fa,fb,fc,fd,cut⟩
    obtain ⟨h,spec⟩ := sc.2.2.2.2 t u
    obtain ⟨P,pos,tip⟩ := coordinates F
    let g (x : ℕ) := f (P x)
    have core {x y : ℕ} (e : Live N h x y) (k : g x ≠ g y) :
        F.pos (P x) = x ∧ F.pos (P y) = y ∧ afterDrop (o.drop t) (p.drop u) (P x) (P y) := by
      have ne : P x ≠ P y := mt (congrArg f) k
      have ax := core_edge F pos tip (e.adj v) ne
      have ay := core_edge F pos tip (e.adj v).symm ne.symm
      exact ⟨ax,ay,(spec _ _).mp (by rwa [ax,ay])⟩
    refine ⟨h,g,by simpa only [g,tip] using fa,by simpa only [g,tip] using fb,
      by simpa only [g,tip] using fc,by simpa only [g,tip] using fd,?_⟩
    intro x y z w e r k l
    obtain ⟨ax,ay,e'⟩ := core e k
    obtain ⟨az,aw,r'⟩ := core r l
    have lift {i j : ℕ} (a : F.pos (P i) = i) (b : F.pos (P j) = j)
        (eq : P i = P j) : i = j := a.symm.trans ((congrArg F.pos eq).trans b)
    rcases cut _ _ _ _ e' r' k l with ⟨p,q⟩ | ⟨p,q⟩
    · exact .inl ⟨lift ax az p,lift ay aw q⟩
    · exact .inr ⟨lift ax aw p,lift ay az q⟩

end LevelTwoWern
