module
public import RankedDistance.Tests
public import RankedDistance.Fan
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

abbrev Signal (n : ℕ) := Cluster n → Cluster n

def live (C : Cover n) (f : Signal n) : Prop := ∀ A ∈ C, (f A).Nonempty

def reads (C : Cover n) (f : Signal n) (U : Cluster n) : Prop :=
  ∀ x, x ∈ U ↔ ∀ A ∈ C, x ∈ A → f A ⊆ U

theorem reads.uniform {f : Signal n} (p : reads C f H) (h : partition C) :
    RankedDistance.uniform C H := by
  intro A i x l y r t
  apply (p y).mpr
  intro B j u
  rw [h.eq j i u r]
  exact (p x).mp t A i l

theorem start_reads (n : ℕ) (U : Cluster n) : reads (start n) id U := by
  intro x
  constructor
  · intro h A j l
    obtain ⟨a,_,rfl⟩ := mem_image.mp j
    simpa [mem_singleton.mp l] using h
  intro h
  exact h {x} (mem_image_of_mem _ (mem_univ x)) (mem_singleton_self x) (mem_singleton_self x)

def cert (P C : Cover n) (k : ℕ) :=
  ∃ E : Tests n, E.card ≤ k ∧ solid E ∧ ∃ f : Signal n, live C f ∧
    ∀ U, meets E U → uniform P U ∧ reads C f U

theorem start_cert (n : ℕ) : cert (start n) (start n) 0 :=
  ⟨∅,by simp,by intro a h;simp at h,id,(start_proper n).1.2,
    fun U _ => ⟨(start_reads n U).uniform (start_proper n).1.1,start_reads n U⟩⟩

variable {k l : ℕ}

theorem cert.mono (h : cert P C k) (r : k ≤ l) : cert P C l := by
  obtain ⟨E,b,p,z⟩ := h
  exact ⟨E,b.trans r,p,z⟩

theorem cert.anchor (h : cert P C k) (r : partition C) : cert C C k := by
  obtain ⟨E,b,p,f,m,w⟩ := h
  exact ⟨E,b,p,f,m,fun U t => ⟨((w U t).2.uniform r),(w U t).2⟩⟩

end RankedDistance
