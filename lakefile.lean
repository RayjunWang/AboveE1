import Lake
open Lake DSL

package «hypersmooth-counterexamples-lean» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "c5ea00351c28e24afc9f0f84379aa41082b1188f"

lean_lib Definitions
lean_lib HypersmoothProof
lean_lib ComparisonProof
lean_lib Solutions
lean_lib Theorems
@[default_target] lean_lib HypersmoothCounterexamples
