module
public import StackOrientation.Layout
import StackOrientation.Cut
@[expose] public noncomputable section
namespace StackOrientation
open Finset

variable {H : Graph} {r : ℕ} {T : Decomp} {m : State} {A : Finset Arc}

def stacked (A : Finset Arc) (e : Arc) :=
  (parents A e.1).card = 2 ∧ (parents A e.2).card = 2

instance (A : Finset Arc) (e : Arc) : Decidable (stacked A e) := by
  unfold stacked
  infer_instance

theorem unoriented_count (s : Simple H) (ha : oriented H r A) :
    «stacks» A = (H.edges.filter (stacked A)).card := by
  apply card_bij (fun a _ => edge a.1 a.2)
  · intro a h
    obtain ⟨m,p,q⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨ha.1 _ m,?_⟩
    rcases edge_cases a.1 a.2 with e|e <;> rw [e]
    · exact ⟨p,q⟩
    exact ⟨q,p⟩
  · intro a h b k eq
    rcases (edge_eq ..).mp eq with ⟨x,y⟩|⟨x,y⟩
    · exact Prod.ext x y
    apply False.elim
    apply no_reverse ha (show (a.1,a.2) ∈ A from (mem_filter.mp h).1)
    rw [x,y]
    exact (mem_filter.mp k).1
  intro e h
  obtain ⟨he,p,q⟩ := mem_filter.mp h
  rcases (ha.2.1 _ he).1 with x|x
  · exact ⟨e,mem_filter.mpr ⟨x,p,q⟩,s.canon he⟩
  exact ⟨(e.2,e.1),mem_filter.mpr ⟨x,q,p⟩,(edge_comm ..).trans (s.canon he)⟩

theorem cost (s : Simple H) (ha : oriented H r A) (ht : Valid H T) {S : ℕ → State}
    (eq : ∀ i < T.count, restrict m (T.bag i) = S i)
    (p : ∀ v ∈ H.vertices, parents A v = predSet m v) : familyCost H T S = «stacks» A := by
  let F := H.edges.filter (stacked A)
  have each (i) (hi : i ∈ range T.count) :
      charge H T i (S i) = (F.filter fun e => T.owner e = i).card := by
    unfold charge
    congr 1
    ext e
    simp only [F,mem_filter,stacked]
    by_cases he : e ∈ H.edges
    case neg => simp [he]
    by_cases ho : T.owner e = i
    case neg => simp [ho]
    subst i
    have d := (ht.2.2.2.2.1 e he).2
    have ends := s _ he
    rw [←eq _ (mem_range.mp hi),pred_restrict d.1,pred_restrict d.2,←p _ ends.1,←p _ ends.2.1]
    simp [he]
  rw [familyCost,sum_congr rfl each,unoriented_count s ha]
  have step := collect_by F (range T.count) T.owner (fun _ => 1)
  have inside (a) (h : a ∈ F) : (if T.owner a ∈ range T.count then 1 else 0 : ℕ) = 1 :=
    ite_eq_left (mem_range.mpr (ht.2.2.2.2.1 _ (mem_filter.mp h).1).1)
  rw [sum_congr rfl inside] at step
  simpa [F] using step

theorem compatible_cost_iff {G : Graph} {e : Arc} {r : ℕ} {T : Decomp}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hT : Valid (split G e r) T) (c : ℕ) :
    (∃ S, Compatible (split G e r) r T S ∧ familyCost (split G e r) T S = c) ↔
      ∃ A, oriented (split G e r) r A ∧ «stacks» A = c := by
  have s := split_simple hG.1 he hr
  constructor
  · rintro ⟨S,hs,hc⟩
    obtain ⟨m,hm,eq⟩ := global_fit hT hs
    obtain ⟨A,ha,p⟩ := realize s hm
    exact ⟨A,ha,(cost s ha hT eq p).symm.trans hc⟩
  rintro ⟨A,ha,hc⟩
  obtain ⟨m,hm,p⟩ := layout_of s ha
  exact ⟨_,family_of_fit hT hm,(cost s ha hT (fun _ _ => rfl) p).trans hc⟩

end StackOrientation
