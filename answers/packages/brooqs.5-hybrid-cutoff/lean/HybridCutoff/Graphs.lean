module

public import HybridCutoff.Defs

@[expose] public noncomputable section

open HybridCutoff Finset
open scoped Classical

namespace HybridCutoffProof

variable {d : ℕ}

def edges (V : Finset (Fin d)) := univ.filter fun e : Pair d => endpoints e ⊆ V

def star (V : Finset (Fin d)) (a : Fin d) :=
  univ.filter fun e : Pair d => endpoints e ⊆ V ∧ a ∈ endpoints e

def bip (L R : Finset (Fin d)) := univ.filter fun p : Pair d =>
  (p.val.1 ∈ L ∧ p.val.2 ∈ R) ∨ (p.val.2 ∈ L ∧ p.val.1 ∈ R)

@[simp] lemma ends_mem {x : Fin d} {e : Pair d} :
    x ∈ endpoints e ↔ x = e.val.1 ∨ x = e.val.2 := by simp [endpoints]

@[simp] lemma ends_sub {V : Finset (Fin d)} {e : Pair d} :
    endpoints e ⊆ V ↔ e.val.1 ∈ V ∧ e.val.2 ∈ V := by simp [endpoints,Finset.insert_subset_iff]

@[simp] lemma mem_edges {V : Finset (Fin d)} {e : Pair d} :
    e ∈ edges V ↔ e.val.1 ∈ V ∧ e.val.2 ∈ V := by simp [edges]

@[simp] lemma mem_star {V : Finset (Fin d)} {a : Fin d} {e : Pair d} :
    e ∈ star V a ↔ endpoints e ⊆ V ∧ a ∈ endpoints e := by simp [star]

@[simp] lemma mem_bip {L R : Finset (Fin d)} {e : Pair d} :
    e ∈ bip L R ↔ (e.val.1 ∈ L ∧ e.val.2 ∈ R) ∨ (e.val.2 ∈ L ∧ e.val.1 ∈ R) := by simp [bip]

@[simp] lemma edges_all : edges (univ : Finset (Fin d)) = univ := by ext; simp

lemma edges_erase (a : Fin d) :
    edges (univ.erase a) = univ.filter (fun e : Pair d => a ∉ endpoints e) := by
  ext
  simp [ne_comm]

lemma pair_exists {i j : Fin d} (h : i ≠ j) :
    ∃ e : Pair d, (e.val.1 = i ∧ e.val.2 = j) ∨ (e.val.1 = j ∧ e.val.2 = i) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨⟨(i,j),h⟩,.inl ⟨rfl,rfl⟩⟩
  exact ⟨⟨(j,i),h⟩,.inr ⟨rfl,rfl⟩⟩

lemma pair_unique {i j : Fin d} {e f : Pair d}
    (he : (e.val.1 = i ∧ e.val.2 = j) ∨ (e.val.1 = j ∧ e.val.2 = i))
    (hf : (f.val.1 = i ∧ f.val.2 = j) ∨ (f.val.1 = j ∧ f.val.2 = i)) : e = f := by
  have he' := e.property
  have hf' := f.property
  apply Subtype.ext
  ext <;> grind

@[simp] lemma singleton_some {α : Type*} (a : α) : asSingleton {a} = some a := by
  simp [asSingleton]

@[simp] lemma singleton_empty {α : Type*} : asSingleton (∅ : Finset α) = none := by
  simp [asSingleton]

lemma star_incident {V : Finset (Fin d)} {a : Fin d} (hV : 3 ≤ V.card) (ha : a ∈ V) :
    incident (star V a) = V := by
  ext x
  rw [incident,mem_biUnion]
  constructor
  · rintro ⟨e,he,hx⟩
    exact (mem_star.mp he).1 hx
  intro hx
  obtain ⟨b,hb,hne⟩ := exists_mem_ne (s := V) (by omega) a
  by_cases hxa : x = a
  · subst x
    obtain ⟨e,he⟩ := pair_exists hne
    exact ⟨e,by simp only [mem_star,ends_mem,ends_sub]; grind,by simp only [ends_mem]; grind⟩
  obtain ⟨e,he⟩ := pair_exists hxa
  exact ⟨e,by simp only [mem_star,ends_mem,ends_sub]; grind,by simp only [ends_mem]; grind⟩

lemma star_center {V : Finset (Fin d)} {a : Fin d} (hV : 3 ≤ V.card) (ha : a ∈ V) :
    starCenter V (star V a) = some a := by
  have he : V.filter (fun x => star V a = star V x) = {a} := by
    ext x
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hx,he⟩
      by_contra hxa
      obtain ⟨b,hb,hbx⟩ := exists_mem_ne (s := V.erase a)
        (by rw [card_erase_of_mem ha]; omega) x
      obtain ⟨hba,hb⟩ := mem_erase.mp hb
      obtain ⟨e,hp⟩ := pair_exists hba
      have h : e ∈ star V a := by simp only [mem_star,ends_mem,ends_sub]; grind
      rw [he,mem_star,ends_mem] at h
      grind
    rintro rfl
    exact ⟨ha,rfl⟩
  exact (congrArg asSingleton he).trans (singleton_some _)

lemma bip_incident {L R : Finset (Fin d)} (hl : L.Nonempty) (hr : R.Nonempty)
    (hd : Disjoint L R) : incident (bip L R) = L ∪ R := by
  ext x
  rw [incident,mem_biUnion,mem_union]
  constructor
  · rintro ⟨e,he,hx⟩
    rw [mem_bip] at he
    rw [ends_mem] at hx
    grind
  intro hx
  rcases hx with hx|hx
  · obtain ⟨y,hy⟩ := hr
    have hn : x ≠ y := by rintro rfl; exact disjoint_left.mp hd hx hy
    obtain ⟨e,he⟩ := pair_exists hn
    exact ⟨e,by rw [mem_bip]; grind,by rw [ends_mem]; grind⟩
  obtain ⟨y,hy⟩ := hl
  have hn : x ≠ y := by rintro rfl; exact disjoint_left.mp hd hy hx
  obtain ⟨e,he⟩ := pair_exists hn
  exact ⟨e,by rw [mem_bip]; grind,by rw [ends_mem]; grind⟩

lemma top_graph {V E : Finset (Pair d)} {f : Pair d → ℝ} {t : ℝ}
    (hE : E.Nonempty) (h : ∀ e, e ∈ E ↔ e ∈ V ∧ f e = t) (hb : ∀ e ∈ V, f e ≤ t) :
    nearExtreme V f 0 true = E := by
  obtain ⟨u,hu⟩ := hE
  obtain ⟨hum,hut⟩ := (h u).mp hu
  ext e
  simp only [nearExtreme,mem_filter,ite_true,add_zero,h]
  exact and_congr_right fun he => ⟨fun hl => le_antisymm (hb e he) (hut ▸ hl u hum),
    fun hft i hi => hft.symm ▸ hb i hi⟩

lemma bottom_graph {V : Finset (Pair d)} {u : Pair d} {f : Pair d → ℝ}
    (hu : u ∈ V) (h : ∀ e ∈ V, e ≠ u → f u < f e) :
    nearExtreme V f 0 false = {u} := by
  ext e
  simp only [nearExtreme,mem_filter,mem_singleton,Bool.false_eq_true,ite_false,add_zero]
  constructor
  · exact fun ⟨he,hb⟩ => by_contra fun hn => (h e he hn).not_ge (hb u hu)
  rintro rfl
  exact ⟨hu,fun i hi => (eq_or_ne i _).elim (fun e => le_of_eq (congrArg f e.symm)) fun hn => (h i hi hn).le⟩

end HybridCutoffProof
