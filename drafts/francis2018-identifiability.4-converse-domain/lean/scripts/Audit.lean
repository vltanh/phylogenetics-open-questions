module

public meta import Lean.Elab.Command
import all ConverseDomain.Defs
import all ConverseDomain.Main
import all ConverseDomain.Solution

open Lean Elab Command

namespace ConverseDomainAudit

meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
meta def targets : List Name := [
  ``ConverseDomain.valid_choice_exists,
  ``ConverseDomain.choice_with_value,
  ``ConverseDomain.all_choices_keep_iff,
  ``ConverseDomain.avoiding_choice_exists,
  ``ConverseDomain.all_choices_have_child_iff,
  ``ConverseDomain.all_switchings_domain_iff,
  ``ConverseDomain.tail_law_equiv,
  ``ConverseDomain.word_law_equiv,
  ``ConverseDomainChallenge.valid_choice_exists,
  ``ConverseDomainChallenge.choice_with_value,
  ``ConverseDomainChallenge.all_choices_keep_iff,
  ``ConverseDomainChallenge.avoiding_choice_exists,
  ``ConverseDomainChallenge.all_choices_have_child_iff,
  ``ConverseDomainChallenge.all_switchings_domain_iff,
  ``ConverseDomainChallenge.tail_law_equiv,
  ``ConverseDomainChallenge.word_law_equiv]

elab "#audit" : command => do
  for n in targets do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    unless axs.all (fun a => permitted.contains a) do
      throwError m!"Unpermitted axiom in {n}: {axs}"
  logInfo "All 16 library/Solution declarations passed the transitive axiom check."

end ConverseDomainAudit

#audit
