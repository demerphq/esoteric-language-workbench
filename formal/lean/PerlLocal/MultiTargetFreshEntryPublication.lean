import PerlLocal.MultiTargetFreshEntryControl

/-! Fresh child episode partition, bounded ticket history, exact waiting peer
links and selected runnable capsule. Freshness follows from original history. -/
namespace PerlLocal.MultiTargetFreshEntryPublication
open MultiTargetFinalization MultiTargetPeerPopSource MultiTargetPeerChildEntry
open MultiTargetFreshEntryControl MultiTargetGuestPeers
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

theorem actual_fresh_peer_child_adds_exactly_one_ticket_to_the_episode_partition
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (inactive : (before.rows target).active = none)
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    (MultiTargetInvariant.episodeIdentities entered).Perm (MultiTargetInvariant.episodeIdentities before ++ [before.nextTicket]) := by
  let source := releaseInput cfg request remaining cell target before
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) source entered actual
  have sourceTicket : source.nextTicket = before.nextTicket := rfl
  have guard := (MultiTargetSingletonEntryOwnership.actual_entry_stores_its_exact_ticket_and_capsule cfg target (.peer request) source entered actual).1
  have returns : entered.returned = before.returned := (actual_fresh_entry_publishes_readonly_and_keeps_current_request_and_return_records cfg target (.peer request) source entered actual).2.2
  cases target with
  | first =>
    have other : entered.rows .second = before.rows .second := footprint.otherRows .second (by decide)
    simp only [MultiTargetInvariant.episodeIdentities,List.filterMap_cons,List.filterMap_nil,guard,inactive,other,
      Option.map_some,Option.map_none,returns,entryTicket,sourceTicket]
    cases active : (before.rows .second).active <;>
      simp only [Option.map_some,Option.map_none,List.nil_append,List.cons_append,List.append_nil]
    · exact List.perm_append_comm (l₁ := [before.nextTicket]) (l₂ := before.returned.map (fun entry => entry.2.1))
    · rename_i ticket
      exact List.perm_append_comm (l₁ := [before.nextTicket]) (l₂ := ticket.identity :: before.returned.map (fun entry => entry.2.1))
  | second =>
    have other : entered.rows .first = before.rows .first := footprint.otherRows .first (by decide)
    simp only [MultiTargetInvariant.episodeIdentities,List.filterMap_cons,List.filterMap_nil,guard,inactive,other,
      Option.map_some,Option.map_none,returns,entryTicket,sourceTicket]
    cases active : (before.rows .first).active <;>
      simp only [Option.map_some,Option.map_none,List.nil_append,List.cons_append,List.append_nil]
    · exact List.perm_append_comm (l₁ := [before.nextTicket]) (l₂ := before.returned.map (fun entry => entry.2.1))
    · apply List.Perm.cons
      exact List.perm_append_comm (l₁ := [before.nextTicket]) (l₂ := before.returned.map (fun entry => entry.2.1))

theorem actual_fresh_peer_child_recovers_complete_publication_and_bounded_history
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (valid : MultiTargetInvariant.Valid cfg before) (inactive : (before.rows target).active = none)
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    MultiTargetInvariant.publication entered = true ∧
      (entered.dispatched.Pairwise (fun first second => first ≠ second) ∧ ∀ ticket, ticket ∈ entered.dispatched → ticket < entered.nextTicket) := by
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) _ entered actual
  have history : entered.dispatched = before.dispatched ++ [before.nextTicket] := footprint.history
  have frontier : entered.nextTicket = before.nextTicket+1 := footprint.frontier
  have inventory := actual_fresh_peer_child_adds_exactly_one_ticket_to_the_episode_partition cfg request remaining cell target before entered inactive actual
  have original := valid.publication
  simp only [MultiTargetInvariant.publication,Bool.and_eq_true] at original
  have bounded (ticket : Nat) (member : ticket ∈ MultiTargetInvariant.episodeIdentities before) : ticket < before.nextTicket :=
    valid.history.2 ticket (of_decide_eq_true (List.all_eq_true.mp original.2 ticket member))
  have pairwise := (MultiTargetGuestControl.fresh_append_preserves_unique_bounded_ticket_history
    (MultiTargetInvariant.episodeIdentities before) before.nextTicket ⟨of_decide_eq_true original.1.1,bounded⟩).1
  have unique := inventory.symm.pairwise pairwise (fun different => Ne.symm different)
  have length := of_decide_eq_true original.1.2
  have counted : (MultiTargetInvariant.episodeIdentities entered).length = entered.dispatched.length := by
    rw [inventory.length_eq,history,List.length_append,List.length_append,length]
  refine ⟨?_,?_⟩
  · simp only [MultiTargetInvariant.publication,Bool.and_eq_true]
    refine ⟨⟨decide_eq_true unique,decide_eq_true counted⟩,?_⟩
    apply List.all_eq_true.mpr
    intro ticket member
    have actualMember := inventory.mem_iff.mp member
    apply decide_eq_true
    rw [history]
    rcases List.mem_append.mp actualMember with old | fresh
    · exact List.mem_append_left _ (of_decide_eq_true (List.all_eq_true.mp original.2 ticket old))
    · exact List.mem_append_right _ fresh
  · rw [history,frontier]
    exact MultiTargetGuestControl.fresh_append_preserves_unique_bounded_ticket_history before.dispatched before.nextTicket valid.history

theorem actual_fresh_peer_child_preserves_complete_waiting_peer_continuations
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (selected : before.selected = request.peer)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target))) (different : target ≠ request.target)
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    MultiTargetInvariant.peerContinuations cfg entered = true := by
  let source := releaseInput cfg request remaining cell target before
  let child := entryCapsule target (.peer request) source
  have sourceSelected : source.selected = request.peer := selected
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) source entered actual
  have installed := (MultiTargetSingletonEntryOwnership.actual_entry_stores_its_exact_ticket_and_capsule cfg target (.peer request) source entered actual).2
  have childStored : (entered.tasks request.peer).callback = some child := by simpa only [sourceSelected] using installed
  obtain ⟨owner,stored,waiting,noWork,site⟩ := authority.owner
  have ownerTask : entered.tasks request.owner = before.tasks request.owner := by
    have kept := footprint.otherTasks request.owner (by change request.owner ≠ before.selected; rw [selected]; exact Ne.symm authority.different)
    simpa only [source,releaseInput,dequeued,setTask,Ne.symm authority.different,↓reduceIte] using kept
  have work : (entered.tasks request.peer).peerWork = some { request,stage := .awaitingChild } := by
    have kept := footprint.selectedPeerWork
    simpa only [source,releaseInput,dequeued,setTask,selected,↓reduceIte] using kept
  have ownerRow : entered.rows request.target = before.rows request.target := footprint.otherRows request.target (Ne.symm different)
  have matched : MultiTargetPeerOperation.matchingWaitingRequest cfg request entered = true := by
    simpa only [MultiTargetPeerOperation.matchingWaitingRequest,ownerTask,ownerRow] using authority.matched
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · apply List.all_eq_true.mpr
    intro task _member
    by_cases peer : task = request.peer
    · subst task
      simp only [work,childStored,child,entryCapsule,Bool.and_eq_true]
      exact ⟨⟨rfl,matched⟩,decide_eq_true ⟨True.intro,different⟩⟩
    · have isOwner : task = request.owner := by have distinct := authority.different; omega
      subst task; simp only [ownerTask,noWork]
  · apply List.all_eq_true.mpr
    intro task _member
    by_cases peer : task = request.peer
    · subst task
      simp only [childStored,child,entryCapsule,work,and_self,decide_true,Bool.and_self]
    · have isOwner : task = request.owner := by have distinct := authority.different; omega
      subst task
      simp only [ownerTask,stored,waiting,site,work,noWork,Option.isNone_none,decide_true,Bool.and_self]

theorem actual_fresh_peer_child_owns_the_runnable_scheduler_selection
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (authority : Authority cfg request before) (selected : before.selected = request.peer)
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    MultiTargetInvariant.scheduler entered = true := by
  let source := releaseInput cfg request remaining cell target before
  have sourceSelected : source.selected = request.peer := selected
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) source entered actual
  have installed := (MultiTargetSingletonEntryOwnership.actual_entry_stores_its_exact_ticket_and_capsule cfg target (.peer request) source entered actual).2
  obtain ⟨owner,stored,waiting,_noWork,_site⟩ := authority.owner
  apply List.all_eq_true.mpr
  intro task _member
  by_cases peer : task = request.peer
  · subst task
    have childStored : (entered.tasks request.peer).callback = some (entryCapsule target (.peer request) source) := by simpa only [sourceSelected] using installed
    simp only [childStored,entryCapsule,footprint.selected,sourceSelected,decide_true]
  · have isOwner : task = request.owner := by have distinct := authority.different; omega
    subst task
    have kept := footprint.otherTasks request.owner (by change request.owner ≠ before.selected; rw [selected]; exact Ne.symm authority.different)
    have ownerTask : entered.tasks request.owner = before.tasks request.owner := by
      simpa only [source,releaseInput,dequeued,setTask,Ne.symm authority.different,↓reduceIte] using kept
    simp only [ownerTask,stored,waiting]

end PerlLocal.MultiTargetFreshEntryPublication
