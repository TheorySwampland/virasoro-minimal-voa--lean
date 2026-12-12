import Lake
open Lake DSL

package VOA where
  version := v!"0.1.0"
  keywords := #["math"]
  -- The VOA sources use the legacy format alongside module-based Mathlib imports.
  allowNonModules := true
  -- Resource limits are weak arguments: previously checked artifacts stay valid.
  weakLeanArgs := #["-DmaxHeartbeats=2000000"]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩
  ]

require "leanprover-community" / "mathlib" @ git "9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52"

require TauCeti from git "https://github.com/TauCetiProject/TauCeti.git" @ "0ad56898acd612932cd1b43df90a95bf37ea0ad9"

lean_lib VOA where
  allowNonModules := true

@[default_target]
lean_lib VOAMaintained where
  roots := #[`VOA.Maintained]
  allowNonModules := true

lean_lib VOAFoundations where
  roots := #[`VOA.Maintained.Foundations]
  allowNonModules := true

lean_lib VOAModules where
  roots := #[`VOA.Maintained.Modules]
  allowNonModules := true

lean_lib VOAZhu where
  roots := #[`VOA.Maintained.Zhu]
  allowNonModules := true

lean_lib VOAContragredient where
  roots := #[`VOA.Maintained.Contragredient]
  allowNonModules := true

lean_lib VOAIntertwining where
  roots := #[`VOA.Maintained.Intertwining]
  allowNonModules := true

lean_lib VOALogarithmic where
  roots := #[`VOA.Maintained.Logarithmic]
  allowNonModules := true

lean_lib VOATensorCategories where
  roots := #[`VOA.Maintained.TensorCategories]
  allowNonModules := true

lean_lib VOACharacters where
  roots := #[`VOA.Maintained.Characters]
  allowNonModules := true

lean_lib VOAExamples where
  roots := #[`VOA.Maintained.Examples]
  allowNonModules := true


@[default_target]
lean_lib VOAMoonshineGeometry where
  roots := #[`VOA.Moonshine.MoonshineCNGeometry]
  allowNonModules := true
