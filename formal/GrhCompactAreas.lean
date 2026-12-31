/-
GrhCompactAreas.lean — Direct Lean 4 proof over the exact 5-SCC condensation
of `grh-compact`'s 22 `New.*` areas (`grh_compact_areas.blueprint.json`),
built on `LppCore` with zero `sorry`, zero `axiom`, zero `native_decide`.
-/

import LppCore

open LppCore

namespace GrhCompactAreas

def bp : Blueprint :=
  { id := "grh_compact_areas_scc"
    entryState := "opened"
    states := [
      "opened",
      "done_new_heights",
      "done_new_lift",
      "done_new_weil",
      "done_core_scc_18_areas",
      "done_new_main",
      "refused"
    ]
    terminalStates := ["done_new_main", "refused"]
    gates := [
      ("g_core", .expr (.and (.flag "ok_heights") (.and (.flag "ok_lift") (.flag "ok_weil")))),
      ("g_main", .expr (.and (.flag "ok_heights") (.and (.flag "ok_lift") (.and (.flag "ok_weil") (.flag "ok_core")))))
    ]
    actions := [
      ("a_heights", .set "ok_heights" (.bool true)),
      ("a_lift",    .set "ok_lift"    (.bool true)),
      ("a_weil",    .set "ok_weil"    (.bool true)),
      ("a_core",    .set "ok_core"    (.bool true)),
      ("a_main",    .set "ok_main"    (.bool true))
    ]
    transitions := [
      { id := "t_heights",     fromSt := "opened",                 toSt := "done_new_heights",       onEvent := "VERIFY_HEIGHTS", gates := [],         actions := ["a_heights"] },
      { id := "t_ref_heights", fromSt := "opened",                 toSt := "refused",                onEvent := "REFUSE",         gates := [],         actions := [] },
      { id := "t_lift",        fromSt := "done_new_heights",       toSt := "done_new_lift",          onEvent := "VERIFY_LIFT",    gates := [],         actions := ["a_lift"] },
      { id := "t_ref_lift",    fromSt := "done_new_heights",       toSt := "refused",                onEvent := "REFUSE",         gates := [],         actions := [] },
      { id := "t_weil",        fromSt := "done_new_lift",          toSt := "done_new_weil",          onEvent := "VERIFY_WEIL",    gates := [],         actions := ["a_weil"] },
      { id := "t_ref_weil",    fromSt := "done_new_lift",          toSt := "refused",                onEvent := "REFUSE",         gates := [],         actions := [] },
      { id := "t_core",        fromSt := "done_new_weil",          toSt := "done_core_scc_18_areas", onEvent := "VERIFY_CORE",    gates := ["g_core"], actions := ["a_core"] },
      { id := "t_ref_core",    fromSt := "done_new_weil",          toSt := "refused",                onEvent := "REFUSE",         gates := [],         actions := [] },
      { id := "t_main",        fromSt := "done_core_scc_18_areas", toSt := "done_new_main",          onEvent := "VERIFY_MAIN",    gates := ["g_main"], actions := ["a_main"] },
      { id := "t_ref_main",    fromSt := "done_core_scc_18_areas", toSt := "refused",                onEvent := "REFUSE",         gates := [],         actions := [] }
    ] }

def initCtx : Context :=
  [ ("ok_heights", .bool false)
  , ("ok_lift",    .bool false)
  , ("ok_weil",    .bool false)
  , ("ok_core",    .bool false)
  , ("ok_main",    .bool false) ]

def flagTrue (ctx : Context) (k : String) : Prop :=
  ctxGet ctx k = some (.bool true)

/-- Stronger inductive invariant matching stage progress + all upstream flags. -/
def Inv (st : String) (ctx : Context) : Prop :=
  (st = "opened") ∨
  (st = "refused") ∨
  (st = "done_new_heights" ∧ flagTrue ctx "ok_heights") ∨
  (st = "done_new_lift" ∧ flagTrue ctx "ok_heights" ∧ flagTrue ctx "ok_lift") ∨
  (st = "done_new_weil" ∧ flagTrue ctx "ok_heights" ∧ flagTrue ctx "ok_lift" ∧ flagTrue ctx "ok_weil") ∨
  (st = "done_core_scc_18_areas" ∧ flagTrue ctx "ok_heights" ∧ flagTrue ctx "ok_lift" ∧ flagTrue ctx "ok_weil" ∧ flagTrue ctx "ok_core") ∨
  (st = "done_new_main" ∧ flagTrue ctx "ok_heights" ∧ flagTrue ctx "ok_lift" ∧ flagTrue ctx "ok_weil" ∧ flagTrue ctx "ok_core" ∧ flagTrue ctx "ok_main")

/-- Safety invariant matching `grh_compact_areas_scc.inv_all_sccs_before_main`. -/
def MainRequiresAllUpstream (st : String) (ctx : Context) : Prop :=
  st = "done_new_main" →
    flagTrue ctx "ok_heights" ∧ flagTrue ctx "ok_lift" ∧ flagTrue ctx "ok_weil" ∧ flagTrue ctx "ok_core"

private def s1 := runFrame bp emptyReg "opened" initCtx "VERIFY_HEIGHTS"
private def s2 := runFrame bp emptyReg s1.state s1.ctx "VERIFY_LIFT"
private def s3 := runFrame bp emptyReg s2.state s2.ctx "VERIFY_WEIL"
private def s4 := runFrame bp emptyReg s3.state s3.ctx "VERIFY_CORE"
private def s5 := runFrame bp emptyReg s4.state s4.ctx "VERIFY_MAIN"
private def sRef := runFrame bp emptyReg "opened" initCtx "REFUSE"

private theorem inv_step (st : String) (ctx : Context) (ev : String)
    (hInv : Inv st ctx)
    (hOk : (runFrame bp emptyReg st ctx ev).error = none) :
    Inv (runFrame bp emptyReg st ctx ev).state (runFrame bp emptyReg st ctx ev).ctx := by
  unfold Inv at hInv
  rcases hInv with h0 | hR | ⟨h1, hh1⟩ | ⟨h2, hh2, hl2⟩ | ⟨h3, hh3, hl3, hw3⟩
    | ⟨h4, hh4, hl4, hw4, hc4⟩ | ⟨h5, _, _, _, _, _⟩
  · subst h0
    by_cases he : ev = "VERIFY_HEIGHTS"
    · subst he
      simp [Inv, flagTrue, runFrame, runFrameWith, bp, findMatching, firstPassing,
        evalGatesPython, execActions, lookupAction, lookupAssoc, atomMutate, atomTransition, ctxSet, ctxGet]
    · by_cases hr : ev = "REFUSE"
      · subst hr
        simp [Inv, runFrame, runFrameWith, bp, findMatching, firstPassing,
          evalGatesPython, execActions, atomTransition]
      · simp [runFrame, runFrameWith, bp, findMatching,
          beq_false_of_ne (Ne.symm he), beq_false_of_ne (Ne.symm hr)] at hOk
  · subst hR
    simp [runFrame, runFrameWith, bp] at hOk
  · subst h1
    by_cases he : ev = "VERIFY_LIFT"
    · subst he
      simp [Inv, flagTrue, runFrame, runFrameWith, bp, findMatching, firstPassing,
        evalGatesPython, execActions, lookupAction, lookupAssoc, atomMutate, atomTransition, ctxSet, ctxGet]
      simpa [flagTrue] using hh1
    · by_cases hr : ev = "REFUSE"
      · subst hr
        simp [Inv, runFrame, runFrameWith, bp, findMatching, firstPassing,
          evalGatesPython, execActions, atomTransition]
      · simp [runFrame, runFrameWith, bp, findMatching,
          beq_false_of_ne (Ne.symm he), beq_false_of_ne (Ne.symm hr)] at hOk
  · subst h2
    by_cases he : ev = "VERIFY_WEIL"
    · subst he
      simp [Inv, flagTrue, runFrame, runFrameWith, bp, findMatching, firstPassing,
        evalGatesPython, execActions, lookupAction, lookupAssoc, atomMutate, atomTransition, ctxSet, ctxGet]
      exact ⟨by simpa [flagTrue] using hh2, by simpa [flagTrue] using hl2⟩
    · by_cases hr : ev = "REFUSE"
      · subst hr
        simp [Inv, runFrame, runFrameWith, bp, findMatching, firstPassing,
          evalGatesPython, execActions, atomTransition]
      · simp [runFrame, runFrameWith, bp, findMatching,
          beq_false_of_ne (Ne.symm he), beq_false_of_ne (Ne.symm hr)] at hOk
  · subst h3
    by_cases he : ev = "VERIFY_CORE"
    · subst he
      simp [Inv, flagTrue, runFrame, runFrameWith, bp, findMatching, firstPassing,
        evalGatesPython, lookupGate, lookupAssoc, atomEvaluate, execActions, lookupAction,
        atomMutate, atomTransition, ctxSet, ctxGet,
        show ctxGet ctx "ok_heights" = some (.bool true) from hh3,
        show ctxGet ctx "ok_lift" = some (.bool true) from hl3,
        show ctxGet ctx "ok_weil" = some (.bool true) from hw3]
    · by_cases hr : ev = "REFUSE"
      · subst hr
        simp [Inv, runFrame, runFrameWith, bp, findMatching, firstPassing,
          evalGatesPython, execActions, atomTransition]
      · simp [runFrame, runFrameWith, bp, findMatching,
          beq_false_of_ne (Ne.symm he), beq_false_of_ne (Ne.symm hr)] at hOk
  · subst h4
    by_cases he : ev = "VERIFY_MAIN"
    · subst he
      simp [Inv, flagTrue, runFrame, runFrameWith, bp, findMatching, firstPassing,
        evalGatesPython, lookupGate, lookupAssoc, atomEvaluate, execActions, lookupAction,
        atomMutate, atomTransition, ctxSet, ctxGet,
        show ctxGet ctx "ok_heights" = some (.bool true) from hh4,
        show ctxGet ctx "ok_lift" = some (.bool true) from hl4,
        show ctxGet ctx "ok_weil" = some (.bool true) from hw4,
        show ctxGet ctx "ok_core" = some (.bool true) from hc4]
    · by_cases hr : ev = "REFUSE"
      · subst hr
        simp [Inv, runFrame, runFrameWith, bp, findMatching, firstPassing,
          evalGatesPython, execActions, atomTransition]
      · simp [runFrame, runFrameWith, bp, findMatching,
          beq_false_of_ne (Ne.symm he), beq_false_of_ne (Ne.symm hr)] at hOk
  · subst h5
    simp [runFrame, runFrameWith, bp] at hOk

/-- Unbounded-depth proof: NO finite MAX_HISTORY cap. -/
theorem grh_areas_main_requires_all_upstream :
    ∀ st ctx, Reachable bp emptyReg initCtx st ctx → MainRequiresAllUpstream st ctx := by
  intro st ctx hR
  have hInv : Inv st ctx :=
    inductive_invariant bp emptyReg initCtx Inv (Or.inl rfl) inv_step st ctx hR
  intro hMain
  rcases hInv with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hh, hl, hw, hc, _⟩
  · subst h; simp at hMain
  · subst h; simp at hMain
  · subst h; simp at hMain
  · subst h; simp at hMain
  · subst h; simp at hMain
  · subst h; simp at hMain
  · exact ⟨hh, hl, hw, hc⟩

/-- Constructive reachability witness for `done_new_main` (5 steps). -/
theorem grh_areas_main_reachable :
    ∃ ctx, Reachable bp emptyReg initCtx "done_new_main" ctx := by
  have r0 : Reachable bp emptyReg initCtx "opened" initCtx := Reachable.init
  have r1 : Reachable bp emptyReg initCtx s1.state s1.ctx :=
    Reachable.step "VERIFY_HEIGHTS" r0 (by
      simp [runFrame, runFrameWith, bp, initCtx, findMatching, firstPassing,
        evalGatesPython, execActions, lookupAction, lookupAssoc, atomMutate, atomTransition])
  have r2 : Reachable bp emptyReg initCtx s2.state s2.ctx :=
    Reachable.step "VERIFY_LIFT" r1 (by
      simp [s1, runFrame, runFrameWith, bp, initCtx, findMatching, firstPassing,
        evalGatesPython, execActions, lookupAction, lookupAssoc, atomMutate, atomTransition])
  have r3 : Reachable bp emptyReg initCtx s3.state s3.ctx :=
    Reachable.step "VERIFY_WEIL" r2 (by
      simp [s1, s2, runFrame, runFrameWith, bp, initCtx, findMatching, firstPassing,
        evalGatesPython, execActions, lookupAction, lookupAssoc, atomMutate, atomTransition])
  have r4 : Reachable bp emptyReg initCtx s4.state s4.ctx :=
    Reachable.step "VERIFY_CORE" r3 (by
      simp [s1, s2, s3, runFrame, runFrameWith, bp, initCtx, findMatching, firstPassing,
        evalGatesPython, lookupGate, lookupAssoc, atomEvaluate, execActions, lookupAction,
        atomMutate, atomTransition, ctxSet, ctxGet])
  have r5 : Reachable bp emptyReg initCtx s5.state s5.ctx :=
    Reachable.step "VERIFY_MAIN" r4 (by
      simp [s1, s2, s3, s4, runFrame, runFrameWith, bp, initCtx, findMatching, firstPassing,
        evalGatesPython, lookupGate, lookupAssoc, atomEvaluate, execActions, lookupAction,
        atomMutate, atomTransition, ctxSet, ctxGet])
  have hs5 : s5.state = "done_new_main" := by
    simp [s1, s2, s3, s4, s5, runFrame, runFrameWith, bp, initCtx, findMatching, firstPassing,
      evalGatesPython, lookupGate, lookupAssoc, atomEvaluate, execActions, lookupAction,
      atomMutate, atomTransition, ctxSet, ctxGet]
  exact ⟨s5.ctx, hs5 ▸ r5⟩

/-- Constructive 1-step reachability witness for `refused`. -/
theorem grh_areas_refused_reachable :
    Reachable bp emptyReg initCtx "refused" sRef.ctx := by
  have r1 : Reachable bp emptyReg initCtx sRef.state sRef.ctx :=
    Reachable.step "REFUSE" Reachable.init (by
      simp [runFrame, runFrameWith, bp, initCtx, findMatching, firstPassing,
        evalGatesPython, execActions, atomTransition])
  have hs : sRef.state = "refused" := by
    simp [sRef, runFrame, runFrameWith, bp, initCtx, findMatching, firstPassing,
      evalGatesPython, execActions, atomTransition]
  exact hs ▸ r1

end GrhCompactAreas

#print axioms LppCore.atomMutate_frame
#print axioms LppCore.atomMutate_same
#print axioms LppCore.runFrame_deterministic
#print axioms LppCore.runFrame_terminal_stuck
#print axioms LppCore.runFrameWith_error_rollback
#print axioms LppCore.runFrameStrict_gate_sound
#print axioms LppCore.runFrame_missing_gate_fail_open
#print axioms LppCore.runFrameStrict_missing_gate_fail_closed
#print axioms LppCore.inductive_invariant
#print axioms LppCore.initBoolWithDefault_false_exact
#print axioms GrhCompactAreas.grh_areas_main_requires_all_upstream
#print axioms GrhCompactAreas.grh_areas_main_reachable
#print axioms GrhCompactAreas.grh_areas_refused_reachable
