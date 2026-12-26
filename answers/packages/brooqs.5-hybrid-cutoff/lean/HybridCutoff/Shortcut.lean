module

public import HybridCutoff.Cycle

@[expose] public noncomputable section

open HybridCutoff Finset
open scoped Classical

namespace HybridCutoffProof

variable {d : ℕ}

private lemma root_pair {l : List (Fin d)} {a f z : Fin d} (h : l.Nodup)
    (hn : 2 ≤ l.length) (ha : l[0]? = some a) (hf : l[1]? = some f)
    (hz : l[l.length - 1]? = some z) (x : Fin d) :
    neighbors l a x ↔ x = f ∨ x = z := by
  have inj {i j : ℕ} (hi : l[i]? = some a) (hj : l[j]? = some a) : i = j := by
    obtain ⟨hi,hei⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj,hej⟩ := List.getElem?_eq_some_iff.mp hj
    exact h.getElem_inj.mp (hei.trans hej.symm)
  constructor
  · rintro ⟨i,u,v,hu,hv,hxy⟩
    rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hi := inj hu ha
      rw [hi,Nat.zero_add,Nat.mod_eq_of_lt (by omega)] at hv
      exact .inl (Option.some.inj (hv.symm.trans hf))
    have hi := inj hv ha
    have hi' := (List.getElem?_eq_some_iff.mp hu).choose
    have he : i = l.length - 1 := by
      by_contra he
      rw [Nat.mod_eq_of_lt (by omega)] at hi
      omega
    rw [he] at hu
    exact .inr (Option.some.inj (hu.symm.trans hz))
  rintro (rfl|rfl)
  · refine ⟨0,a,x,ha,?_,.inl ⟨rfl,rfl⟩⟩
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    exact hf
  refine ⟨l.length - 1,x,a,hz,?_,.inr ⟨rfl,rfl⟩⟩
  rw [Nat.sub_add_cancel (by omega),Nat.mod_self]
  exact ha

private lemma last_of_append (l : List (Fin d)) (z : Fin d) :
    (l ++ [z])[(l ++ [z]).length - 1]? = some z := by
  rw [List.length_append]
  simp

variable {C : Cycle d} (hC : Valid C)

include hC in
lemma card_inner {a : Fin d} (ha : C.rootSide = some a) :
    3 ≤ (inner C).card := by
  have he : inner C = univ.erase a := by ext; simp [ha,ne_comm]
  have := hC.1
  rw [he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

include hC in
lemma path_ends {a : Fin d} (ha : C.rootSide = some a)
    (hp : C.left = [] ∨ C.right = []) :
    ∃ f z, f ∈ inner C ∧ z ∈ inner C ∧ z ≠ C.hybrid ∧
      (∀ i ∈ inner C, i ≠ f → C.age i < C.age f) ∧
      (∀ i ∈ inner C, i ≠ z → i ≠ C.hybrid → C.age z < C.age i) ∧
      neighbors (cycleOrder C) a C.hybrid ∧ ¬neighbors (cycleOrder C) a z := by
  have len : (cycleOrder C).length = d := by
    rw [← List.toFinset_card_of_nodup hC.2.1,hC.2.2.1,card_univ,Fintype.card_fin]
  have ln : 2 ≤ (C.left ++ C.right).length := by
    have := hC.1
    simp [cycleOrder,ha] at len
    rw [List.length_append]
    omega
  obtain ⟨f,l,z,he⟩ : ∃ f l z, C.left ++ C.right = (f :: l) ++ [z] := by
    cases norm : C.left ++ C.right with
    | nil => simp [norm] at ln
    | cons f l =>
      have hn : l ≠ [] := by intro h; simp [norm,h] at ln
      exact ⟨f,l.dropLast,l.getLast hn,by simp [List.dropLast_append_getLast hn]⟩
  have hs : (C.left ++ C.right).Pairwise (fun i j => C.age j < C.age i) := by
    rcases hp with hp|hp
    · simpa [hp] using hC.2.2.2.2.2.2.2.1
    simpa [hp] using hC.2.2.2.2.2.2.1
  rw [he] at hs
  have htz : ∀ i ∈ f :: l, C.age z < C.age i := fun i hi =>
    (List.pairwise_append.mp hs).2.2 i hi z (by simp)
  have htf : ∀ i ∈ l ++ [z], C.age i < C.age f :=
    (List.pairwise_cons.mp hs).1
  have hfz := htz f (by simp)
  have hif (i : Fin d) : i ∈ inner C ↔ i = C.hybrid ∨ i ∈ (f :: l) ++ [z] := by
    rw [← he,(inner_partition hC i).1,List.mem_append]
  have hfn : f ∈ inner C := (hif f).mpr (.inr (by simp))
  have hzn : z ∈ inner C := (hif z).mpr (.inr (by simp))
  have hzh : z ≠ C.hybrid := by
    have hm : z ∈ C.left ++ C.right := by rw [he]; simp
    intro h
    exact not_or.mpr ((inner_partition hC z).2.1 h) (List.mem_append.mp hm)
  have hfhy : C.age C.hybrid < C.age f := ((age_bounds hC hzn).2 hzh).trans hfz
  refine ⟨f,z,hfn,hzn,hzh,?_,?_,?_⟩
  · intro i hi hn
    rcases (hif i).mp hi with rfl|hi
    · exact hfhy
    exact htf i ((List.mem_cons.mp hi).resolve_left hn)
  · intro i hi hn hh
    have hm := ((hif i).mp hi).resolve_left hh
    exact htz i ((List.mem_append.mp hm).resolve_right (by simpa using hn))
  have hne : z ≠ f := by intro h; simp [h] at hfz
  have hn : 2 ≤ (cycleOrder C).length := by rw [len]; exact (le_trans (by decide : 2 ≤ 4) hC.1)
  have ha0 : (cycleOrder C)[0]? = some a := by simp [cycleOrder,ha]
  rcases hp with hp|hp
  · have hr : C.right = (f :: l) ++ [z] := by simpa [hp] using he
    have ho : cycleOrder C = (a :: C.hybrid :: z :: l.reverse) ++ [f] := by
      simp [cycleOrder,hp,ha,hr]
    have eq := root_pair hC.2.1 hn ha0 (f := C.hybrid) (z := f)
      (by rw [ho]; rfl) (by rw [ho]; exact last_of_append _ _)
    simp [eq,hzh,hne]
  have hl : C.left = (f :: l) ++ [z] := by simpa [hp] using he
  have ho : cycleOrder C = (a :: f :: l ++ [z]) ++ [C.hybrid] := by
    simp [cycleOrder,hp,ha,hl]
  have eq := root_pair hC.2.1 hn ha0 (f := f) (z := C.hybrid)
    (by rw [ho]; rfl) (by rw [ho]; exact last_of_append _ _)
  simp [eq,hzh,hne]

include hC in
lemma inner_value (hp : C.left = [] ∨ C.right = []) (e : Pair d) (he : e ∈ edges (inner C)) :
    cutoff C e = max (C.age e.val.1) (C.age e.val.2) := by
  obtain ⟨hi,hj⟩ := mem_edges.mp he
  have hor := not_or.mpr ⟨mem_inner.mp hi,mem_inner.mp hj⟩
  simp only [cutoff,hor,ite_false]
  have hn := e.property.ne
  split
  · next he =>
      exact (max_eq_right (he.symm ▸ ((age_bounds hC hj).2 (by grind)).le)).symm
  split
  · next hi' he =>
      exact (max_eq_left (he.symm ▸ ((age_bounds hC hi).2 hi').le)).symm
  have hmem := (inner_partition hC _).1.mp hi
  have hmem' := (inner_partition hC _).1.mp hj
  rcases hp with h|h <;> simp only [h,List.not_mem_nil] at * <;> grind

include hC in
lemma shortcut_graphs {a : Fin d} (ha : C.rootSide = some a)
    (hp : C.left = [] ∨ C.right = []) :
    ∃ (f : Fin d) (e : Pair d), f ∈ inner C ∧
      nearExtreme (edges (inner C)) (cutoff C) 0 true = star (inner C) f ∧
      nearExtreme (edges (inner C)) (cutoff C) 0 false = {e} ∧
      (endpoints e).filter (neighbors (cycleOrder C) a) = {C.hybrid} := by
  obtain ⟨f,z,hf,hz,hn,htop,hbot,hh,hz'⟩ := path_ends hC ha hp
  obtain ⟨e,he⟩ := pair_exists hn
  have hhy := hybrid_mem hC
  have he' : e ∈ edges (inner C) := by rw [mem_edges]; grind
  refine ⟨f,e,hf,?_,?_,?_⟩
  · apply star_top (card_inner hC ha) hf (t := C.age f)
    intro q hq
    rw [inner_value hC hp q hq,ends_mem]
    obtain ⟨hi,hj⟩ := mem_edges.mp hq
    rcases eq_or_ne q.val.1 f with ha|ha
    · rcases eq_or_ne q.val.2 f with hb|hb
      · simp [ha,hb]
      rw [ha,max_eq_left (htop _ hj hb).le]
      simp
    rcases eq_or_ne q.val.2 f with hb|hb
    · rw [hb,max_eq_right (htop _ hi ha).le]
      simp
    have hm := max_lt (htop _ hi ha) (htop _ hj hb)
    exact ⟨hm.le,iff_of_false hm.ne (not_or.mpr ⟨ha.symm,hb.symm⟩)⟩
  · apply bottom_graph he'
    intro q hq hne
    rw [inner_value hC hp q hq,inner_value hC hp e he']
    have eq : max (C.age e.val.1) (C.age e.val.2) = C.age z := by
      have hh := ((age_bounds hC hz).2 hn).le
      rcases he with ⟨he₁,he₂⟩|⟨he₁,he₂⟩
      · rw [he₁,he₂,max_eq_left hh]
      rw [he₁,he₂,max_eq_right hh]
    rw [eq,lt_max_iff]
    obtain ⟨hi,hj⟩ := mem_edges.mp hq
    by_contra! h
    have he1 := hbot _ hi
    have he2 := hbot _ hj
    have hnq := q.property.ne
    apply hne
    exact pair_unique (by grind) he
  ext i
  rw [mem_filter,ends_mem,mem_singleton]
  grind

end HybridCutoffProof
