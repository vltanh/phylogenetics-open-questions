module

public import OrderedDisplays.NetworkRecovery
public import OrderedDisplays.MutationModel
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X V W : Type} {N : Net X V} {M : Net X W}
  {u w : Node X} {a b : Arc X} {p q r : Route X} {i j : Key X} {x : X} {d : ℝ}

lemma active_true {p : Route X} {v : Node X} : active p v = true ↔ passes p v := by
  simp [active]

lemma passes_suffix {p q : Route X} {v : Node X} (hp : passes p v) (h : p <:+ q) : passes q v :=
  let ⟨a,ha⟩ := hp
  ⟨a,h.subset ha⟩

namespace Net

variable {s : N.Space} {z y : Option (Node X)}

lemma selected_unique (h : N.Sound) (hp : Path (N.selected s) z p)
    (hq : Path (N.selected s) z q) : p = q := by
  induction hp generalizing q with
  | root => cases hq; rfl
  | go ha _ ih =>
    cases hq with
    | go hb hq =>
      have e := unique_selected h s ha hb
      subst_vars
      rw [ih hq]

lemma selected_suffix (h : N.Sound) (hp : Path (N.selected s) (some u) p)
    (hq : Path (N.selected s) z q) (hu : passes q u) : p <:+ q := by
  induction hq with
  | root => simp [passes] at hu
  | @go v a q ha hq ih =>
    obtain ⟨b,hb⟩ := hu
    rcases List.mem_cons.mp hb with he|hm
    · cases he
      rw [selected_unique h hp (.go ha hq)]
    · exact (ih ⟨b,hm⟩).trans (List.suffix_cons _ _)

lemma common_route (h : N.Sound) (hp : Path (N.selected s) z p)
    (hq : Path (N.selected s) y q) :
    ∃ r, r <:+ p ∧ r <:+ q ∧
      (∀ a : Route X, a <:+ p → a <:+ q → a <:+ r) ∧
      ∀ u, passes r u ↔ passes p u ∧ passes q u := by
  induction hp with
  | root => exact ⟨[],self_suffix _,bottom_suffix _,fun _ h _ => h,by simp [passes]⟩
  | @go v a p ha hp ih =>
    by_cases hv : passes q v
    · have h' := selected_suffix h (.go ha hp) hq hv
      exact ⟨_,self_suffix _,h',fun _ h _ => h,fun _ =>
        ⟨fun hu => ⟨hu,passes_suffix hu h'⟩,fun hu => hu.1⟩⟩
    · obtain ⟨r,hr,hs,hl,he⟩ := ih
      refine ⟨r,hr.trans (List.suffix_cons _ _),hs,?_,?_⟩
      · intro t ht ht'
        rcases List.suffix_cons_iff.mp ht with e|ht
        · subst t
          exact (hv (passes_suffix ⟨a,List.mem_cons_self⟩ ht')).elim
        · exact hl t ht ht'
      · intro u
        rw [he]
        refine ⟨fun e => ⟨passes_suffix e.1 (List.suffix_cons _ _),e.2⟩,?_⟩
        rintro ⟨⟨b,hb⟩,hq⟩
        rcases List.mem_cons.mp hb with e|hm
        · cases e; exact (hv hq).elim
        · exact ⟨⟨b,hm⟩,hq⟩

variable [DecidableEq V]

lemma active_cons (h : N.Sound) {v : V} (ha : (experiment (N.tree v)).output (s v) = a)
    (hp : Path (N.selected s) a.1 p) (w : V) :
    switchFactor (active ((N.tag v,a)::p) (N.tag w)) (N.edgeSignal s w) =
      (if w = v then attenuation a.2 else 1) *
      switchFactor (active p (N.tag w)) (N.edgeSignal s w) := by
  classical
  obtain ⟨S⟩ := h.2.2.1
  by_cases e : w = v
  · subst w
    have hn : ¬ passes p (N.tag v) := by
      rintro ⟨b,hb⟩
      have hv : N.graph (N.tag v) a := selected_graph s _ _ ⟨v,rfl,ha⟩
      exact lt_irrefl _ ((hp.mono (selected_graph s)).strict S hv hb)
    have he : passes ((N.tag v,a)::p) (N.tag v) := ⟨a,List.mem_cons_self⟩
    simp [active,he,hn,switchFactor,edgeSignal,ha]
  · have he : passes ((N.tag v,a)::p) (N.tag w) ↔ passes p (N.tag w) := by
      simp [passes,h.1.ne e]
    simp [active,he,e]

variable [Fintype V]

lemma path_product (h : N.Sound) (hp : Path (N.selected s) z p) :
    (∏ v, switchFactor (active p (N.tag v)) (N.edgeSignal s v)) = attenuation (length p) := by
  induction hp with
  | root => simp [switchFactor,active,passes,length,attenuation]
  | @go u a p ha hp ih =>
    obtain ⟨v,rfl,hv⟩ := ha
    simp only [active_cons h hv hp,Finset.prod_mul_distrib,Fintype.prod_ite_eq',ih,length_cons]
    simp [attenuation,mul_add,Real.exp_add]

lemma overlap_product (h : N.Sound) (hp : Path (N.selected s) z p)
    (hq : Path (N.selected s) y q) (hr : r <:+ p)
    (he : ∀ u, passes r u ↔ passes p u ∧ passes q u) :
    (∏ v, switchFactor (Bool.xor (active p (N.tag v)) (active q (N.tag v)))
      (N.edgeSignal s v)) * attenuation (length r) ^ 2 =
      attenuation (length p) * attenuation (length q) := by
  obtain ⟨_,ht⟩ := hp.suffix hr
  rw [← path_product h ht,← path_product h hp,← path_product h hq,pow_two,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases h₁ : passes p (N.tag v) <;> by_cases h₂ : passes q (N.tag v) <;>
    simp [active,he,h₁,h₂,switchFactor]

omit [DecidableEq V] in
theorem tracks_exist (h : N.Sound) (covered : ∀ x : X, ∃ v, N.tag v = .inl x) :
    ∃ R, N.Tracks R := by
  have exists_path (s : N.Space) (x : X) : ∃ p, Path (N.selected s) (some (.inl x)) p := by
    obtain ⟨v,hv⟩ := covered x
    rw [← hv]
    exact selected_route h s v
  choose R hR using exists_path
  exact ⟨R,hR⟩

end Net

end Network

end OrderedDisplays
