import Lake
open Lake DSL

package «kcolorable-spectral» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0-rc2"

@[default_target]
lean_lib KColorable where

@[default_target]
lean_lib Challenge

@[default_target]
lean_lib Solution
