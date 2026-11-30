import PerlLocal.MultiTargetCurrentCallback
import PerlLocal.MultiTargetPeerPopValidity
import PerlLocal.MultiTargetProgram

/-! Actual successful interrupted callback/rendezvous schedules on current
shared storage. Peer-pop authority is recovered from the actual public call. Guest structural
operations remain separate gates; no endpoint validity is assumed. -/
namespace PerlLocal.MultiTargetAsyncProgram
open MultiTargetFinalization MultiTargetProgram
set_option autoImplicit false

def callbackAction : Action → Bool
  | .start _ | .tick _ | .request _ _ | .peerPop _ | .reply _ _ _ | .resume _ => true
  | _ => false

theorem supported_actual_callback_or_rendezvous_action_preserves_complete_validity
    (cfg : Config) (action : Action) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before) (supported : callbackAction action = true)
    (actual : execute cfg action before = some after) : MultiTargetInvariant.Valid cfg after := by
  cases action with
  | localize who selector text | select who | pop who | removeAt who index | leave who => cases supported
  | start who => exact MultiTargetCurrentBody.actual_registration_preserves_complete_current_state_validity cfg who before after valid actual
  | tick who => exact MultiTargetCurrentCallback.successful_actual_tick_preserves_complete_current_state_validity cfg who before after valid actual
  | request who peer => exact MultiTargetRequest.actual_peer_request_preserves_complete_current_state_validity cfg who peer before after valid actual
  | peerPop request => exact MultiTargetPeerPopValidity.successful_public_peer_pop_preserves_complete_current_state_validity cfg request before after valid actual
  | reply request index text => exact MultiTargetReply.actual_reply_preserves_complete_current_state_validity cfg request index text before after valid actual
  | resume request => exact MultiTargetResume.actual_guarded_resume_preserves_complete_current_state_validity cfg request before after valid actual

theorem supported_actual_interrupted_program_preserves_complete_validity
    (cfg : Config) (actions : List Action) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before) (supported : actions.all callbackAction = true)
    (actual : run cfg actions before = some after) : MultiTargetInvariant.Valid cfg after := by
  induction actions generalizing before with
  | nil => cases actual; exact valid
  | cons action rest ih =>
    have admitted := (Bool.and_eq_true _ _).mp supported
    simp only [run,Option.bind_eq_some_iff] at actual
    obtain ⟨next,executed,completed⟩ := actual
    have current := supported_actual_callback_or_rendezvous_action_preserves_complete_validity cfg action before next valid admitted.1 executed
    exact ih next current admitted.2 completed

theorem every_successful_supported_prefix_has_complete_validity_even_if_a_later_action_fails
    (cfg : Config) (prefixActions rest : List Action) (before current : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (supported : (prefixActions ++ rest).all callbackAction = true)
    (actualPrefix : run cfg prefixActions before = some current) : MultiTargetInvariant.Valid cfg current := by
  have admitted := (Bool.and_eq_true _ _).mp (by simpa only [List.all_append] using supported)
  exact supported_actual_interrupted_program_preserves_complete_validity cfg prefixActions before current valid admitted.1 actualPrefix

end PerlLocal.MultiTargetAsyncProgram
