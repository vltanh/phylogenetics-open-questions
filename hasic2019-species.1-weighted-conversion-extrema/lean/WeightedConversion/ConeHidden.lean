import WeightedConversion.ConeGraft
import WeightedConversion.ConePairing

namespace WeightedConversion
namespace Cone

variable {α : Type*} [DecidableEq α]

/-- Remove a lowest hidden duplication. In the converted case its extinct
child is transplanted to the paired loss. The proof distinguishes a loss in
either immediate child from a disjoint loss in the surrounding context. -/
theorem remove_hidden_left {S T : Tree α} (K : Context S T)
    (E B : History T) (hE : Normal E) (hpE : E.project = none) (hB : Normal B)
    (P : Pairing (K.fill (.dup E B))) : Improves P := by
  have hED : E.dups = 0 := normal_none_dups E hE hpE
  by_cases hs : T ∈ P.converted
  · by_cases he : E = .loss T
    · subst E
      let Q := K.fill B
      have hd : Q.dups + {T} = (K.fill (.dup (.loss T) B)).dups := by
        simp [Q,History.dups,add_assoc,add_left_comm,add_comm]
      have hl : Q.losses + {T} = (K.fill (.dup (.loss T) B)).losses := by
        simp [Q,History.losses,add_assoc,add_left_comm,add_comm]
      refine ⟨Q,dropPairing P T hd hl,?_,mass_drop T hd,drop_dominates P T hs hd hl⟩
      simpa [Q,Context.fill_project,History.project,merge] using
        optionIso_refl (K.fill B).project
    · by_cases hb : B = .loss T
      · subst B
        let Q := K.fill E
        have hd : Q.dups + {T} = (K.fill (.dup E (.loss T))).dups := by
          simp [Q,History.dups,add_assoc,add_left_comm,add_comm]
        have hl : Q.losses + {T} = (K.fill (.dup E (.loss T))).losses := by
          simp [Q,History.losses,add_assoc,add_left_comm,add_comm]
        refine ⟨Q,dropPairing P T hd hl,?_,mass_drop T hd,drop_dominates P T hs hd hl⟩
        simpa [Q,Context.fill_project,History.project,merge] using
          optionIso_refl (K.fill E).project
      · have hEL : T ∉ E.losses := fun h => he (normal_dead_root_loss E hE hpE h)
        have hBL : T ∉ B.losses := by
          by_cases hpB : B.project = none
          · exact fun h => hb (normal_dead_root_loss B hB hpB h)
          · exact normal_live_no_root_loss B hB hpB
        have hKL : T ∈ K.losses := by
          have h := Multiset.mem_of_le P.le_losses hs
          simpa [Context.fill_losses,History.losses,hEL,hBL] using h
        rcases K.graft_loss E hpE hKL with ⟨K',hkP,hkD,hkL⟩
        have hkD' : K'.dups = K.dups := by simpa [hED] using hkD
        let Q := K'.fill B
        have hd : Q.dups + {T} = (K.fill (.dup E B)).dups := by
          simp [Q,History.dups,hED,hkD',add_assoc,add_left_comm,add_comm]
        have hl : Q.losses + {T} = (K.fill (.dup E B)).losses := by
          simpa [Q,Context.fill_losses,History.losses,add_assoc,add_left_comm,add_comm] using
            congrArg (fun M => M + B.losses) hkL
        refine ⟨Q,dropPairing P T hd hl,?_,mass_drop T hd,drop_dominates P T hs hd hl⟩
        simpa [Q,Context.fill_project,History.project,hpE,merge,hkP] using
          optionIso_refl (K.project B.project)
  · let Q := K.fill B
    have hd : Q.dups + {T} = (K.fill (.dup E B)).dups := by
      simp [Q,History.dups,hED,add_assoc,add_left_comm,add_comm]
    have hl : (K.fill (.dup E B)).losses = Q.losses + E.losses := by
      simp [Q,History.losses,add_assoc,add_left_comm,add_comm]
    have hbudget : P.converted ≤ Q.dups :=
      unpaired_bound P T 0 hs (by simpa using hd)
    refine ⟨Q,prunePairing P E.losses hbudget hl,?_,mass_drop T hd,
      prune_dominates P E.losses hbudget hl (count_drop T hd)⟩
    simpa [Q,Context.fill_project,History.project,hpE,merge] using
      optionIso_refl (K.fill B).project

/-- Reorder the two daughters of a duplication. This changes neither event
counts nor the unordered observed gene tree, and transfers any strict step. -/
theorem improves_swap {S T : Tree α} (K : Context S T) (A B : History T)
    (P : Pairing (K.fill (.dup A B)))
    (h : ∀ J : Pairing (K.fill (.dup B A)), Improves J) : Improves P := by
  have hd : (K.fill (.dup B A)).dups = (K.fill (.dup A B)).dups := by
    simp [History.dups,add_assoc,add_left_comm,add_comm]
  have hl : (K.fill (.dup B A)).losses = (K.fill (.dup A B)).losses := by
    simp [History.losses,add_assoc,add_left_comm,add_comm]
  let J : Pairing (K.fill (.dup B A)) :=
    ⟨P.converted,by simpa only [hd] using P.le_dups,
      by simpa only [hl] using P.le_losses⟩
  rcases h J with ⟨Q,I,hp,hm,hdom⟩
  refine ⟨Q,I,?_,?_,?_⟩
  · apply optionIso_trans _ hp
    simpa only [Context.fill_project,History.project] using
      K.project_congr (merge_swap A.project B.project)
  · have he : mass (K.fill (.dup B A)) = mass (K.fill (.dup A B)) := by
      simp only [mass,hd]
    simpa only [he] using hm
  · simpa only [Dominates,History.D,History.L,Pairing.C,J,hd,hl] using hdom

theorem remove_hidden_right {S T : Tree α} (K : Context S T)
    (A E : History T) (hA : Normal A) (hE : Normal E) (hpE : E.project = none)
    (P : Pairing (K.fill (.dup A E))) : Improves P := by
  apply improves_swap K A E P
  intro J
  exact remove_hidden_left K E A hE hpE hA J

end Cone
end WeightedConversion
