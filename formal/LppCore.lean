/-
LppCore.lean — Pure constructive Lean 4 formalization of L++'s 4 atomic
operations (`atom_EVALUATE`, `atom_TRANSITION`, `atom_MUTATE`, `atom_DISPATCH`)
and `run_frame` semantics from `/Volumes/prod/hunyuan/lpp/src/lpp/core/`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib.
-/

namespace LppCore

/-- Context values modeled concretely for boolean/string/nat/null workflows. -/
inductive Val where
  | bool (b : Bool)
  | nat  (n : Nat)
  | str  (s : String)
  | null
  deriving DecidableEq, Repr

/-- Association-list context preserving exact functional frame semantics. -/
abbrev Context := List (String × Val)

def ctxGet (ctx : Context) (k : String) : Option Val :=
  match ctx with
  | [] => none
  | (k', v) :: rest => if k' == k then some v else ctxGet rest k

def ctxSet (ctx : Context) (k : String) (v : Val) : Context :=
  (k, v) :: ctx

theorem ctxGet_set_same (ctx : Context) (k : String) (v : Val) :
    ctxGet (ctxSet ctx k v) k = some v := by
  simp [ctxGet, ctxSet]

theorem ctxGet_set_ne (ctx : Context) (k k' : String) (v : Val) (h : k ≠ k') :
    ctxGet (ctxSet ctx k v) k' = ctxGet ctx k' := by
  have hbeq : (k == k') = false := beq_false_of_ne h
  simp [ctxGet, ctxSet, hbeq]

/-- Minimal safe boolean expression AST mirroring `lpp.core.safe_eval`. -/
inductive Expr where
  | lit   (b : Bool)
  | flag  (key : String)
  | not   (e : Expr)
  | and   (a b : Expr)
  | or    (a b : Expr)
  | eqStr (key : String) (expected : String)
  deriving DecidableEq, Repr

/-- Atom 1: `atom_EVALUATE` (The Judge). -/
def atomEvaluate (e : Expr) (ctx : Context) : Except String Bool :=
  match e with
  | .lit b => .ok b
  | .flag k =>
    match ctxGet ctx k with
    | some (.bool b) => .ok b
    | some _ => .error s!"EVAL_ERROR: '{k}' is not boolean"
    | none => .error s!"EVAL_ERROR: missing key '{k}'"
  | .not inner =>
    match atomEvaluate inner ctx with
    | .ok b => .ok (!b)
    | .error err => .error err
  | .and a b =>
    match atomEvaluate a ctx with
    | .error err => .error err
    | .ok false => .ok false
    | .ok true => atomEvaluate b ctx
  | .or a b =>
    match atomEvaluate a ctx with
    | .error err => .error err
    | .ok true => .ok true
    | .ok false => atomEvaluate b ctx
  | .eqStr k expected =>
    match ctxGet ctx k with
    | some (.str s) => .ok (s == expected)
    | some _ => .error s!"EVAL_ERROR: '{k}' is not string"
    | none => .error s!"EVAL_ERROR: missing key '{k}'"

/-- Trace record mirroring `TransitionTrace`. -/
structure TransitionTrace where
  fromId : String
  toId   : String
  error  : Option String
  deriving DecidableEq, Repr

/-- Atom 2: `atom_TRANSITION` (The Navigator). -/
def atomTransition (currentId targetId : String) (validStates : Option (List String) := none)
    : (String × TransitionTrace) × Option String :=
  let err : Option String :=
    match validStates with
    | none => none
    | some vs =>
      if !(vs.contains currentId) then some s!"TRANS_ERROR: invalid current_id '{currentId}'"
      else if !(vs.contains targetId) then some s!"TRANS_ERROR: invalid target_id '{targetId}'"
      else none
  ((targetId, { fromId := currentId, toId := targetId, error := err }), err)

/-- Atom 3: `atom_MUTATE` (The Scribe) — single-key top-level functional update. -/
def atomMutate (ctx : Context) (key : String) (val : Val) : Context × Option String :=
  if key.isEmpty then
    (ctx, some "MUTATE_ERROR: path is None or empty")
  else
    (ctxSet ctx key val, none)

theorem atomMutate_empty_err (ctx : Context) (val : Val) :
    atomMutate ctx "" val = (ctx, some "MUTATE_ERROR: path is None or empty") := by
  rfl

theorem atomMutate_same (ctx : Context) (k : String) (v : Val) (hne : k ≠ "") :
    let (ctx', err) := atomMutate ctx k v
    err = none ∧ ctxGet ctx' k = some v := by
  have he : k.isEmpty = false := by
    cases h : k.isEmpty
    · rfl
    · exfalso; exact hne (String.isEmpty_iff.mp h)
  simp [atomMutate, he, ctxGet_set_same]

theorem atomMutate_frame (ctx : Context) (k k' : String) (v : Val) (h : k ≠ k') :
    ctxGet (atomMutate ctx k v).1 k' = ctxGet ctx k' := by
  by_cases he : k.isEmpty = true
  · simp [atomMutate, he]
  · simp [atomMutate, he, ctxGet_set_ne ctx k k' v h]

/-- Atom 4: `atom_DISPATCH` (The Messenger) parameterized by a pure registry. -/
abbrev ComputeRegistry := String → String → Context → Except String Context

def atomDispatch (reg : ComputeRegistry) (sysId opId : String) (payload : Context)
    : Except String Context :=
  reg sysId opId payload

/-- Blueprint definitions matching `lpp/v0.2.0`. -/
inductive GateDef where
  | expr (e : Expr)
  | compute (unit : String)
  deriving DecidableEq, Repr

inductive ActionDef where
  | set (target : String) (val : Val)
  | compute (sysId opId : String)
  deriving DecidableEq, Repr

structure Transition where
  id      : String
  fromSt  : String
  toSt    : String
  onEvent : String
  gates   : List String
  actions : List String
  deriving DecidableEq, Repr

structure Blueprint where
  id             : String
  entryState     : String
  states         : List String
  terminalStates : List String
  gates          : List (String × GateDef)
  actions        : List (String × ActionDef)
  transitions    : List Transition
  deriving Repr

def lookupAssoc {α : Type} (xs : List (String × α)) (key : String) : Option α :=
  match xs with
  | [] => none
  | (k, v) :: rest =>
    if k == key then some v else lookupAssoc rest key

def lookupGate (bp : Blueprint) (gid : String) : Option GateDef :=
  lookupAssoc bp.gates gid

def lookupAction (bp : Blueprint) (aid : String) : Option ActionDef :=
  lookupAssoc bp.actions aid

/--
Gate checker that skips missing/compute gates (models the pre-fix fail-open gap
for compute gates without `expression` at `orchestrator.py:118-131` and bypasses
`Blueprint.get_gate`'s `KeyError`).
-/
def evalGatesPython (bp : Blueprint) (gids : List String) (ctx : Context) : Except String Unit :=
  match gids with
  | [] => .ok ()
  | gid :: rest =>
    match lookupGate bp gid with
    | some (.expr e) =>
      match atomEvaluate e ctx with
      | .ok true => evalGatesPython bp rest ctx
      | .ok false => .error s!"GATES_FAILED: '{gid}' blocked"
      | .error err => .error s!"GATES_FAILED: {err}"
    | _ =>
      -- Python `if gate and gate.expression:` skips missing/compute gates!
      evalGatesPython bp rest ctx

/--
Strict gate checker requiring every referenced gate ID to resolve to a defined
expression gate evaluating to `true`.
-/
def evalGatesStrict (bp : Blueprint) (gids : List String) (ctx : Context) : Except String Unit :=
  match gids with
  | [] => .ok ()
  | gid :: rest =>
    match lookupGate bp gid with
    | some (.expr e) =>
      match atomEvaluate e ctx with
      | .ok true => evalGatesStrict bp rest ctx
      | .ok false => .error s!"GATES_FAILED: '{gid}' blocked"
      | .error err => .error s!"GATES_FAILED: {err}"
    | some (.compute _) => .error s!"GATES_FAILED: '{gid}' is compute gate without expr"
    | none => .error s!"GATES_FAILED: undefined gate '{gid}'"

theorem evalGatesStrict_sound (bp : Blueprint) (gids : List String) (ctx : Context)
    (h : evalGatesStrict bp gids ctx = .ok ()) :
    ∀ gid ∈ gids, ∃ e, lookupGate bp gid = some (.expr e) ∧ atomEvaluate e ctx = .ok true := by
  induction gids with
  | nil =>
    intro gid hmem
    cases hmem
  | cons g gs ih =>
    intro gid hmem
    unfold evalGatesStrict at h
    cases hg : lookupGate bp g with
    | none =>
      simp [hg] at h
    | some gd =>
      cases gd with
      | compute u =>
        simp [hg] at h
      | expr e =>
        cases he : atomEvaluate e ctx with
        | error err =>
          simp [hg, he] at h
        | ok b =>
          cases b with
          | false =>
            simp [hg, he] at h
          | true =>
            simp [hg, he] at h
            cases hmem with
            | head => exact ⟨e, hg, he⟩
            | tail _ hrest => exact ih h gid hrest

def execActions (bp : Blueprint) (reg : ComputeRegistry) (aids : List String) (ctx : Context)
    : Except String Context :=
  match aids with
  | [] => .ok ctx
  | aid :: rest =>
    match lookupAction bp aid with
    | none => execActions bp reg rest ctx
    | some (.set target val) =>
      match atomMutate ctx target val with
      | (ctx', none) => execActions bp reg rest ctx'
      | (_, some err) => .error s!"ACTION_ERROR: {err}"
    | some (.compute sysId opId) =>
      match atomDispatch reg sysId opId ctx with
      | .ok ctx' => execActions bp reg rest ctx'
      | .error err => .error s!"ACTION_ERROR: {err}"

def findMatching (bp : Blueprint) (curSt event : String) : List Transition :=
  bp.transitions.filter fun t =>
    (t.onEvent == event) && ((t.fromSt == "*") || (t.fromSt == curSt))

def firstPassing (gateFn : Blueprint → List String → Context → Except String Unit)
    (bp : Blueprint) (cands : List Transition) (ctx : Context)
    : Except String Transition :=
  match cands with
  | [] => .error "GATES_FAILED: no candidate passed"
  | t :: rest =>
    match gateFn bp t.gates ctx with
    | .ok () => .ok t
    | .error _ => firstPassing gateFn bp rest ctx

structure FrameResult where
  state  : String
  ctx    : Context
  traces : List TransitionTrace
  error  : Option String
  deriving Repr

/-- Core `run_frame` parameterized by gate checker (`evalGatesPython` or `evalGatesStrict`). -/
def runFrameWith (gateFn : Blueprint → List String → Context → Except String Unit)
    (bp : Blueprint) (reg : ComputeRegistry) (curSt : String) (ctx : Context) (event : String)
    : FrameResult :=
  if curSt ∈ bp.terminalStates then
    { state := curSt, ctx := ctx, traces := [], error := some "Already in terminal state" }
  else
    let cands := findMatching bp curSt event
    match cands with
    | [] =>
      { state := curSt, ctx := ctx, traces := [], error := some s!"NO_TRANSITION: '{event}'" }
    | _ =>
      match firstPassing gateFn bp cands ctx with
      | .error err =>
        { state := curSt, ctx := ctx, traces := [], error := some err }
      | .ok t =>
        match execActions bp reg t.actions ctx with
        | .error err =>
          { state := curSt, ctx := ctx, traces := [], error := some err }
        | .ok ctx' =>
          let ((newSt, tr), _) := atomTransition curSt t.toSt none
          { state := newSt, ctx := ctxSet ctx' "_state" (.str newSt), traces := [tr], error := none }

abbrev runFrame := runFrameWith evalGatesPython
abbrev runFrameStrict := runFrameWith evalGatesStrict

/-- Theorem 1: Determinism of `runFrame` for any pure `ComputeRegistry`. -/
theorem runFrame_deterministic (bp : Blueprint) (reg : ComputeRegistry)
    (curSt : String) (ctx : Context) (event : String)
    (r1 r2 : FrameResult)
    (h1 : runFrame bp reg curSt ctx event = r1)
    (h2 : runFrame bp reg curSt ctx event = r2) :
    r1 = r2 := by
  rw [← h1, ← h2]

/-- Theorem 2: Terminal states reject all events without mutating state or context. -/
theorem runFrame_terminal_stuck (bp : Blueprint) (reg : ComputeRegistry)
    (curSt : String) (ctx : Context) (event : String)
    (ht : curSt ∈ bp.terminalStates) :
    runFrame bp reg curSt ctx event =
      { state := curSt, ctx := ctx, traces := [], error := some "Already in terminal state" } := by
  simp [runFrame, runFrameWith, ht]

/-- Theorem 3: Error rollback — any failing `runFrame` preserves `(curSt, ctx)` and emits no trace. -/
theorem runFrameWith_error_rollback (gateFn : Blueprint → List String → Context → Except String Unit)
    (bp : Blueprint) (reg : ComputeRegistry) (curSt : String) (ctx : Context) (event : String)
    (hErr : (runFrameWith gateFn bp reg curSt ctx event).error.isSome = true) :
    (runFrameWith gateFn bp reg curSt ctx event).state = curSt ∧
    (runFrameWith gateFn bp reg curSt ctx event).ctx = ctx ∧
    (runFrameWith gateFn bp reg curSt ctx event).traces = [] := by
  unfold runFrameWith at hErr ⊢
  by_cases ht : curSt ∈ bp.terminalStates
  · simp [ht]
  · simp [ht] at hErr ⊢
    cases hc : findMatching bp curSt event with
    | nil => simp
    | cons t ts =>
      simp [hc] at hErr ⊢
      cases hp : firstPassing gateFn bp (t :: ts) ctx with
      | error e => simp
      | ok tr =>
        simp [hp] at hErr ⊢
        cases ha : execActions bp reg tr.actions ctx with
        | error e => simp
        | ok ctx' => simp [ha] at hErr

/-- Helper: any `firstPassing` winner lies in the candidate list and passed `gateFn`. -/
theorem firstPassing_mem_and_ok (gateFn : Blueprint → List String → Context → Except String Unit)
    (bp : Blueprint) (cands : List Transition) (ctx : Context) (t : Transition)
    (h : firstPassing gateFn bp cands ctx = .ok t) :
    t ∈ cands ∧ gateFn bp t.gates ctx = .ok () := by
  induction cands with
  | nil => simp [firstPassing] at h
  | cons c cs ih =>
    unfold firstPassing at h
    cases hg : gateFn bp c.gates ctx with
    | ok u =>
      cases u
      simp [hg] at h
      subst h
      exact ⟨List.Mem.head _, hg⟩
    | error _ =>
      simp [hg] at h
      obtain ⟨hmem, hok⟩ := ih h
      exact ⟨List.Mem.tail _ hmem, hok⟩

/-- Theorem 4: Strict gate soundness — a succeeding `runFrameStrict` fired a real transition whose every gate evaluated to `true`. -/
theorem runFrameStrict_gate_sound (bp : Blueprint) (reg : ComputeRegistry)
    (curSt : String) (ctx : Context) (event : String)
    (hOk : (runFrameStrict bp reg curSt ctx event).error = none) :
    ∃ t ∈ findMatching bp curSt event,
      (runFrameStrict bp reg curSt ctx event).state = t.toSt ∧
      (runFrameStrict bp reg curSt ctx event).traces.length = 1 ∧
      ∀ gid ∈ t.gates, ∃ e, lookupGate bp gid = some (.expr e) ∧ atomEvaluate e ctx = .ok true := by
  unfold runFrameStrict runFrameWith at hOk ⊢
  by_cases ht : curSt ∈ bp.terminalStates
  · simp [ht] at hOk
  · simp [ht] at hOk ⊢
    cases hc : findMatching bp curSt event with
    | nil => simp [hc] at hOk
    | cons c cs =>
      simp [hc] at hOk ⊢
      cases hp : firstPassing evalGatesStrict bp (c :: cs) ctx with
      | error e => simp [hp] at hOk
      | ok t =>
        simp [hp] at hOk ⊢
        cases ha : execActions bp reg t.actions ctx with
        | error e => simp [ha] at hOk
        | ok ctx' =>
          simp [ha] at hOk ⊢
          obtain ⟨hmem, hgate⟩ := firstPassing_mem_and_ok evalGatesStrict bp (c :: cs) ctx t hp
          have hg := evalGatesStrict_sound bp t.gates ctx hgate
          cases hmem with
          | head => exact Or.inl ⟨rfl, hg⟩
          | tail _ hrest => exact Or.inr ⟨t, hrest, rfl, hg⟩

/--
Theorem 5 (fail-open vs fail-closed contrast):
Skipping an undefined/non-expression gate allows the guarded transition to fire;
`runFrameStrict` blocks it. Python's `loader.py` rejects unknown gate IDs and
`Blueprint.get_gate` raised `KeyError`, while pre-fix `orchestrator.py` silently
skipped `type="compute"` gates without `expression`.
-/
def missingGateBp : Blueprint :=
  { id := "missing_gate_demo"
    entryState := "start"
    states := ["start", "done"]
    terminalStates := ["done"]
    gates := []
    actions := []
    transitions := [{ id := "t0", fromSt := "start", toSt := "done", onEvent := "GO",
                      gates := ["g_nonexistent"], actions := [] }] }

def emptyReg : ComputeRegistry := fun _ _ _ => .error "no units"

theorem runFrame_missing_gate_fail_open :
    (runFrame missingGateBp emptyReg "start" [] "GO").state = "done" ∧
    (runFrame missingGateBp emptyReg "start" [] "GO").error = none := by
  simp [runFrame, runFrameWith, missingGateBp, findMatching, firstPassing,
    evalGatesPython, lookupGate, lookupAssoc, execActions, atomTransition]

theorem runFrameStrict_missing_gate_fail_closed :
    (runFrameStrict missingGateBp emptyReg "start" [] "GO").state = "start" ∧
    (runFrameStrict missingGateBp emptyReg "start" [] "GO").error.isSome = true := by
  simp [runFrameStrict, runFrameWith, missingGateBp, findMatching, firstPassing,
    evalGatesStrict, lookupGate, lookupAssoc]

/-- Reachability relation for arbitrary unbounded execution depth. -/
inductive Reachable (bp : Blueprint) (reg : ComputeRegistry) (initCtx : Context)
    : String → Context → Prop where
  | init : Reachable bp reg initCtx bp.entryState initCtx
  | step {st : String} {ctx : Context} (event : String)
      (hReach : Reachable bp reg initCtx st ctx)
      (hOk : (runFrame bp reg st ctx event).error = none) :
      Reachable bp reg initCtx
        (runFrame bp reg st ctx event).state
        (runFrame bp reg st ctx event).ctx

/-- Theorem 6: Unbounded inductive safety-invariant preservation (no MAX_HISTORY cutoff). -/
theorem inductive_invariant (bp : Blueprint) (reg : ComputeRegistry) (initCtx : Context)
    (Inv : String → Context → Prop)
    (hInit : Inv bp.entryState initCtx)
    (hStep : ∀ st ctx event,
      Inv st ctx →
      (runFrame bp reg st ctx event).error = none →
      Inv (runFrame bp reg st ctx event).state (runFrame bp reg st ctx event).ctx) :
    ∀ st ctx, Reachable bp reg initCtx st ctx → Inv st ctx := by
  intro st ctx hR
  induction hR with
  | init => exact hInit
  | step ev _ hOk ih => exact hStep _ _ ev ih hOk

/-- Theorem 7: `tla.py` boolean-default init rule soundness vs ignoring defaults. -/
def initBoolWithDefault (declaredDefault : Option Bool) : Bool → Prop :=
  match declaredDefault with
  | some d => fun b => b = d
  | none   => fun _ => True

def initBoolIgnoringDefault (_declaredDefault : Option Bool) : Bool → Prop :=
  fun _ => True

theorem initBoolWithDefault_false_exact :
    ∀ b, initBoolWithDefault (some false) b ↔ b = false := by
  intro b; rfl

theorem initBoolIgnoringDefault_allows_true :
    initBoolIgnoringDefault (some false) true ∧ true ≠ false := by
  exact ⟨trivial, by decide⟩

end LppCore
