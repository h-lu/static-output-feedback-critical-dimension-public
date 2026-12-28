# Lean formalization: complete principal classification

All three frozen principal statements in [Solution.lean](Solution.lean) match the corresponding comparison statements in [Challenge.lean](Challenge.lean) and prove the exact V2 paper conclusions. Their expanded types and universe parameters match, and they use only `propext`, `Quot.sound` and `Classical.choice`.

| Target | Local Lean | LeanChecker | Con-Ron | NanoDa |
|---|---|---|---|---|
| CriticalFeedback.theorem_1_1 | PASS | PASS | PASS | PASS |
| CriticalFeedback.density_classification | PASS | PASS | PASS | PASS |
| CriticalFeedback.corollary_1_2 | PASS | PASS | PASS | PASS |

The same final export was accepted by all three independent checkers. Con-Ron verified 69,882 declarations. The target type and axiom readback is in [evidence/targets.json](evidence/targets.json); the independent local exit codes are in [evidence/local-checkers.json](evidence/local-checkers.json). Of 269 active supporting statements, 223 have individual verified proofs. The remaining 46 concern an alternative proof route (15) and additional Appendix A results (31), and none is a dependency of any principal proof. This is complete formalization of the three principal results, not a claim that every auxiliary statement in the paper has been separately proved.

Lean version 4.36.0 and the Mathlib revision recorded in `lakefile.toml` are pinned. In this directory, `lake build +Solution` builds the proof. The protected official GitHub workflow runs an independent comparison and mechanical verification. Official acceptance is pending until that workflow reports success.

The formalization is licensed under Apache-2.0; the paper retains CC BY 4.0. See the root license scope.
