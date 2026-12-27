module
public import BackboneDegree.Fill
public import BackboneDegree.Reduce
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}


theorem fork_nodup {α : Type} [DecidableEq α] {l b : Shape α} :
    (Shape.fork l b).labels.Nodup ↔
    l.labels.Nodup ∧ b.labels.Nodup ∧ Disjoint (taxa l) (taxa b) := by
  simp [labels,List.nodup_append,taxa,Finset.disjoint_left]
  grind

theorem outside_pair (hd : Disjoint s u) :
    (univ \ s).image c = u.image c ∪ (univ \ (s ∪ u)).image c := by
  rw [← image_union]
  congr 1
  ext x
  have : x ∈ s → x ∉ u := fun hx => disjoint_left.mp hd hx
  simp
  grind

theorem critical_edges (c : Fin n → Fin r) (ht : t.labels.Nodup) :
    critical c t ((univ \ taxa t).image c) ↔
      ∀ a ∈ t.clades, (crosses c a).card ≤ 1 := by
  induction t with
  | tip a =>
    simp only [critical,clades,List.mem_singleton,true_iff,forall_eq]
    exact (card_le_card inter_subset_left).trans (by simp)
  | fork l b il ib =>
    obtain ⟨hl,hb,hd⟩ := fork_nodup.mp ht
    have h1 := il hl
    have h2 := ib hb
    rw [outside_pair hd] at h1
    rw [outside_pair hd.symm,union_comm (taxa b) (taxa l)] at h2
    rw [critical,taxa_fork]
    unfold states at *
    rw [← image_union,h1,h2]
    simp only [clades,List.mem_cons,List.mem_append,List.toFinset_append,crosses,taxa]
    grind

theorem full_edges (c : Fin n → Fin r) (ht : t.labels.Nodup) (hu : taxa t = univ) :
    (∃ f, agrees c t f ∧ changes t f + 1 = (univ.image c).card) ↔
      ∀ a ∈ t.clades, (crosses c a).card ≤ 1 := by
  have eq : states c t = univ.image c := by rw [states,hu]
  rw [← critical_edges c ht,← eq,hu,Finset.sdiff_self,image_empty]
  constructor
  · rintro ⟨f,hf,he⟩
    obtain ⟨hl,hh⟩ := score_lower hf
    have hs : (states c t).card ≤ (insert (f []) (states c t)).card :=
      card_le_card (subset_insert _ _)
    exact hh (by omega) _ (by simp)
  intro h
  obtain ⟨f,ha,he,_⟩ := score_upper h
  exact ⟨f,ha,he⟩

theorem binary_edge_criterion {n r : Nat} (o : Fin n) (c : Fin n → Fin r)
    (t : Shape (Fin n)) (ht : Topology Fin.val (Finset.univ.erase o) t) :
    Convex c o t ↔ ∀ a ∈ t.clades, Allowed (k := 1) (fun _ => c) a := by
  have he : taxa t = univ.erase o := ht.2.1
  have hu : taxa (.fork (.tip o) t) = univ := by simp [he]
  have hn : (Shape.fork (.tip o) t).labels.Nodup :=
    fork_nodup.mpr ⟨by simp [labels],ht.1,by simp [he]⟩
  unfold Convex
  rw [full_edges c hn hu]
  have ht' : (crosses c {o}).card ≤ 1 :=
    (card_le_card inter_subset_left).trans (by simp)
  have h0 : (crosses c univ).card ≤ 1 := by simp [crosses]
  rw [clades,clades]
  change (∀ a ∈ taxa (.fork (.tip o) t) :: ([{o}] ++ t.clades), (crosses c a).card ≤ 1) ↔ _
  rw [hu]
  constructor
  · exact fun h a ha _ => h a (by simp [ha])
  · intro h a ha
    simp only [List.singleton_append,List.mem_cons] at ha
    rcases ha with rfl|rfl|ha
    · exact h0
    · exact ht'
    exact h a ha 0

theorem all_edges {o : Fin n} (ht : Topology Fin.val (univ.erase o) t) :
    (∀ j, Convex (C j) o t) ↔ ∀ a ∈ t.clades, Allowed C a := by
  constructor
  · exact fun h a ha j => (binary_edge_criterion o (C j) t ht).mp (h j) a ha 0
  · exact fun h j => (binary_edge_criterion o (C j) t ht).mpr (fun a ha _ => h a ha j)

theorem preserve_topologies {n k r : ℕ} (C : Fin k → Fin n → Fin r) (hr : 0 < r) :
    ∃ J : Finset (Fin k), J.card ≤ limit r n ∧ ∀ o t,
      Topology Fin.val (univ.erase o) t →
        ((∀ j ∈ J, Convex (C j) o t) ↔ ∀ j, Convex (C j) o t) := by
  obtain ⟨J,hj,h⟩ := compress_columns C hr
  refine ⟨J,hj,fun o t ht => ⟨?_,fun g j _ => g j⟩⟩
  intro g
  apply (all_edges ht).mpr
  exact fun a ha => (h a).mp (fun j hi =>
    (binary_edge_criterion o (C j) t ht).mp (g j hi) a ha 0)

end BackboneDegree
