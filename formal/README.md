# L++ Core — Standalone Lean 4 Formalization

Pure constructive Lean 4 formalization of L++'s four atomic primitives
(`atom_EVALUATE`, `atom_TRANSITION`, `atom_MUTATE`, `atom_DISPATCH`),
`run_frame` semantics (`src/lpp/core/atoms.py`, `src/lpp/core/orchestrator.py`),
and an unbounded-depth inductive proof over the exact 5-SCC condensation of
`grh-compact`'s 22 `New.*` areas (`grh_compact_areas.blueprint.json`).

No Mathlib, no `sorry`, no `axiom`, no `native_decide`.

## Files

- `LppCore.lean` — Core atoms, blueprint/transition model, `runFrame` (matching
  Python's `if gate and gate.expression` skip), `runFrameStrict` (fail-closed
  gate lookup), `Reachable`, and general meta-theorems:
  - `atomMutate_same`, `atomMutate_frame`, `atomMutate_empty_err`
  - `runFrame_deterministic`, `runFrame_terminal_stuck`, `runFrameWith_error_rollback`
  - `runFrameStrict_gate_sound`
  - `runFrame_missing_gate_fail_open` vs `runFrameStrict_missing_gate_fail_closed`
    (contrasts fail-open skip vs strict fail-closed checking; pre-fix
    `orchestrator.py` silently skipped `type="compute"` gates without
    `expression` and raised `KeyError` via `get_gate` on missing IDs)
  - `inductive_invariant` (arbitrary depth — no `MAX_HISTORY` cutoff)
  - `initBoolWithDefault_false_exact` vs `initBoolIgnoringDefault_allows_true`
- `GrhCompactAreas.lean` — Exact 5-SCC condensation blueprint proof:
  - `grh_areas_main_requires_all_upstream` (all reachable states, unbounded depth)
  - `grh_areas_main_reachable` (5-step constructive witness)
  - `grh_areas_refused_reachable` (1-step constructive witness)
- `LppCore.tla` — Mirror TLAPS 1.5.0 inductive proof (`43/43` obligations proved via `/usr/local/bin/tlapm`).
- `lpp-seal.json` — Dual TLAPS + Lean `v4.37.1` verification stamp binding exact SHA-256 digests of `17` formal/runtime/test files plus `52/52` `run_frame` and `49/49` compiled-`Operator` Lean differential equivalence (`seal_sha256: bc6b503145a74f8ce592e885f2b05d9d3526c8a3c2e752162f1ae405fac8e654`).

## Trust Boundary

- These proofs verify the Lean model of L++'s transition engine and the
  `grh_compact_areas_scc` blueprint — **not** Python's `safe_eval.py`,
  `compiler.py`, or `orchestrator.py` implementation directly, **not** opaque
  `atom_DISPATCH` compute units, and **not** the mathematical truth of leaf
  lemmas in `grh-compact`.
