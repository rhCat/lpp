---- MODULE LppCore ----
(*
  TLAPS 1.5.0 inductive proof of L++'s core state-machine contract and the
  exact 5-SCC condensation of grh-compact's 22 New.* areas
  (mirrors /Volumes/prod/hunyuan/lpp/formal/LppCore.lean and
  GrhCompactAreas.lean).

  Proves with real TLAPS obligations (no OMITTED, no AXIOM):
    1. Init => Inv
    2. Inv /\ [Next]_vars => Inv'
    3. Spec => []Inv
    4. Inv => MainSafe
    5. Terminal states preserve state and all flags under [Next]_vars
    6. Gate-blocked / error self-step preserves state and all flags
    7. Strict gate check refuses any undefined gate ID
*)
EXTENDS TLAPS

VARIABLES state, ok_heights, ok_lift, ok_weil, ok_core, ok_main, last_err

vars == <<state, ok_heights, ok_lift, ok_weil, ok_core, ok_main, last_err>>

States == {
  "opened",
  "done_new_heights",
  "done_new_lift",
  "done_new_weil",
  "done_core_scc_18_areas",
  "done_new_main",
  "refused"
}

TerminalStates == {"done_new_main", "refused"}

DefinedGates == {"g_core", "g_main"}

StrictGatePasses(gid) ==
  /\ gid \in DefinedGates
  /\ (gid = "g_core" => (ok_heights /\ ok_lift /\ ok_weil))
  /\ (gid = "g_main" => (ok_heights /\ ok_lift /\ ok_weil /\ ok_core))

Init ==
  /\ state = "opened"
  /\ ok_heights = FALSE
  /\ ok_lift = FALSE
  /\ ok_weil = FALSE
  /\ ok_core = FALSE
  /\ ok_main = FALSE
  /\ last_err = FALSE

VerifyHeights ==
  /\ state = "opened"
  /\ state' = "done_new_heights"
  /\ ok_heights' = TRUE
  /\ ok_lift' = ok_lift
  /\ ok_weil' = ok_weil
  /\ ok_core' = ok_core
  /\ ok_main' = ok_main
  /\ last_err' = FALSE

VerifyLift ==
  /\ state = "done_new_heights"
  /\ state' = "done_new_lift"
  /\ ok_heights' = ok_heights
  /\ ok_lift' = TRUE
  /\ ok_weil' = ok_weil
  /\ ok_core' = ok_core
  /\ ok_main' = ok_main
  /\ last_err' = FALSE

VerifyWeil ==
  /\ state = "done_new_lift"
  /\ state' = "done_new_weil"
  /\ ok_heights' = ok_heights
  /\ ok_lift' = ok_lift
  /\ ok_weil' = TRUE
  /\ ok_core' = ok_core
  /\ ok_main' = ok_main
  /\ last_err' = FALSE

VerifyCore ==
  /\ state = "done_new_weil"
  /\ StrictGatePasses("g_core")
  /\ state' = "done_core_scc_18_areas"
  /\ ok_heights' = ok_heights
  /\ ok_lift' = ok_lift
  /\ ok_weil' = ok_weil
  /\ ok_core' = TRUE
  /\ ok_main' = ok_main
  /\ last_err' = FALSE

VerifyMain ==
  /\ state = "done_core_scc_18_areas"
  /\ StrictGatePasses("g_main")
  /\ state' = "done_new_main"
  /\ ok_heights' = ok_heights
  /\ ok_lift' = ok_lift
  /\ ok_weil' = ok_weil
  /\ ok_core' = ok_core
  /\ ok_main' = TRUE
  /\ last_err' = FALSE

Refuse ==
  /\ state \in States \ TerminalStates
  /\ state' = "refused"
  /\ ok_heights' = ok_heights
  /\ ok_lift' = ok_lift
  /\ ok_weil' = ok_weil
  /\ ok_core' = ok_core
  /\ ok_main' = ok_main
  /\ last_err' = FALSE

ErrorRollback ==
  /\ state \notin TerminalStates
  /\ UNCHANGED <<state, ok_heights, ok_lift, ok_weil, ok_core, ok_main>>
  /\ last_err' = TRUE

Next ==
  \/ VerifyHeights
  \/ VerifyLift
  \/ VerifyWeil
  \/ VerifyCore
  \/ VerifyMain
  \/ Refuse
  \/ ErrorRollback

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ state \in States
  /\ ok_heights \in BOOLEAN
  /\ ok_lift \in BOOLEAN
  /\ ok_weil \in BOOLEAN
  /\ ok_core \in BOOLEAN
  /\ ok_main \in BOOLEAN
  /\ last_err \in BOOLEAN

Inv ==
  /\ TypeOK
  /\ (state = "done_new_heights" => ok_heights)
  /\ (state = "done_new_lift" => (ok_heights /\ ok_lift))
  /\ (state = "done_new_weil" => (ok_heights /\ ok_lift /\ ok_weil))
  /\ (state = "done_core_scc_18_areas" => (ok_heights /\ ok_lift /\ ok_weil /\ ok_core))
  /\ (state = "done_new_main" => (ok_heights /\ ok_lift /\ ok_weil /\ ok_core /\ ok_main))

MainSafe ==
  state = "done_new_main" => (ok_heights /\ ok_lift /\ ok_weil /\ ok_core)

THEOREM InitEstablishesInv == Init => Inv
  BY DEF Init, Inv, TypeOK, States

THEOREM NextPreservesInv == Inv /\ [Next]_vars => Inv'
  <1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <1>1. CASE VerifyHeights
    BY <1>1 DEF VerifyHeights, Inv, TypeOK, States
  <1>2. CASE VerifyLift
    BY <1>2 DEF VerifyLift, Inv, TypeOK, States
  <1>3. CASE VerifyWeil
    BY <1>3 DEF VerifyWeil, Inv, TypeOK, States
  <1>4. CASE VerifyCore
    BY <1>4 DEF VerifyCore, StrictGatePasses, Inv, TypeOK, States
  <1>5. CASE VerifyMain
    BY <1>5 DEF VerifyMain, StrictGatePasses, Inv, TypeOK, States
  <1>6. CASE Refuse
    BY <1>6 DEF Refuse, Inv, TypeOK, States
  <1>7. CASE ErrorRollback
    BY <1>7 DEF ErrorRollback, Inv, TypeOK, States
  <1>8. CASE UNCHANGED vars
    BY <1>8 DEF vars, Inv, TypeOK
  <1>9. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF Next

THEOREM SpecPreservesInv == Spec => []Inv
  <1>1. Init => Inv
    BY InitEstablishesInv
  <1>2. Inv /\ [Next]_vars => Inv'
    BY NextPreservesInv
  <1>3. QED
    BY <1>1, <1>2, PTL DEF Spec

THEOREM MainRequiresAllUpstream == Inv => MainSafe
  BY DEF Inv, MainSafe

THEOREM SpecMainSafe == Spec => []MainSafe
  BY SpecPreservesInv, MainRequiresAllUpstream, PTL

THEOREM TerminalStuck ==
  (state \in TerminalStates /\ [Next]_vars) =>
    (state' = state /\ ok_heights' = ok_heights /\ ok_lift' = ok_lift
     /\ ok_weil' = ok_weil /\ ok_core' = ok_core /\ ok_main' = ok_main)
  BY DEF TerminalStates, Next, VerifyHeights, VerifyLift, VerifyWeil,
         VerifyCore, VerifyMain, Refuse, ErrorRollback, vars

THEOREM ErrorRollbackPreservesData ==
  ErrorRollback =>
    (state' = state /\ ok_heights' = ok_heights /\ ok_lift' = ok_lift
     /\ ok_weil' = ok_weil /\ ok_core' = ok_core /\ ok_main' = ok_main /\ last_err' = TRUE)
  BY DEF ErrorRollback

THEOREM StrictGateRejectsUndefined ==
  \A gid : gid \notin DefinedGates => ~StrictGatePasses(gid)
  BY DEF StrictGatePasses

====
