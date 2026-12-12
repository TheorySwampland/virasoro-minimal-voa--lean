# LeanVOA: A Modular Library for VOA Research

This maintained fork of LeanVOA provides definitions, constructions, and
formalized theorems about vertex operator algebras. It supports VOA research
and formalization in Lean, with nine separately importable areas and a
Conway–Norton Moonshine extension.

We intend to maintain the library, improve its APIs, and contribute reusable
parts to **TauCeti** incrementally.

## Definition conventions

The main `VertexOperatorAlgebra` API assumes **CFT type**: integer weights,
no negative-weight states, and `V₀ = ℂ1`. The library also provides broader
structures:

- `GradedVertexOperatorAlgebra`: integer weights, finite-dimensional weight
  spaces, and a uniform lower bound; negative weights are allowed.
- `NearVOA`: drops both CFT type and weight-space finite-dimensionality,
  without requiring a uniform lower bound.
- `SuperNearVOA`: complex weights and finite-dimensional weight spaces,
  with lower boundedness available as a separate hypothesis.
- `OrdVModule`: complex-weight ordinary modules over the CFT-type VOA API.

The library's `VertexAlgebra` includes translation covariance, but also
inherits an integer grading and finite-dimensional weight spaces. It is
therefore narrower than the ungraded notion used in some literature.
`PreVertexAlgebra` alone does **not** contain translation covariance and
should not be treated as the full vertex-algebra axioms.

Many downstream results still take the CFT-type structure. Their current
verification does not establish the corresponding results for every broader
structure. Generalizing hypotheses and exposing the appropriate APIs is part
of our maintenance work.

## Imports

Import an individual area or the complete maintained entry:

```lean
import VOA.Maintained.Characters
-- or:
import VOA.Maintained
```

The nine areas are Foundations, Modules, Zhu, Contragredient, Intertwining,
Logarithmic, TensorCategories, Characters, and Examples. Each area imports
its required support modules; individual source modules can also be imported
directly.

For the geometric Conway–Norton result:

```lean
import VOA.Moonshine.MoonshineCNGeometry
```

The theorem `VOA.Moonshine.ConwayNorton.conwayNorton_geometric` turns the
analytic Conway–Norton conditions into a holomorphic equivalence between
TauCeti's cusp compactification and the standard Riemann sphere. On the
interior this equivalence is the McKay–Thompson function; it retains the
prescribed cusp value and q-normalization.

This incorporates the geometry bridge from
[upstream PR #1](https://github.com/Fedor-Popov/Lean_VOA/pull/1), adapted to
the current toolchain and TauCeti's standard sphere structure. The theorem
quantifies over the automorphisms of the constructed Moonshine VOA.
Identifying that automorphism group with the Monster remains a separate
step. The default targets do not import the project's CFSG extension.

## Building

With elan installed:

```sh
lake exe cache get
lake build
```

The default build checks both the complete maintained VOA entry and the
geometric Conway–Norton entry. For an individual entry:

```sh
lake build +VOA.Maintained.Characters
lake build +VOA.Moonshine.MoonshineCNGeometry
```

Dependencies are pinned for reproducibility:

- **Lean 4.37.0-rc1**
- **Mathlib `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`**
- **TauCeti `0ad56898acd612932cd1b43df90a95bf37ea0ad9`**

The TauCeti snapshot uses the same Lean version, Mathlib revision, and nine
shared dependency revisions as this fork.

## Verification

The mathematical source snapshot `ff3aef63ddfa` was checked on OD on
2026-12-11:

- The default native build passed, covering **4,988 project modules**.
- The geometric entry's closure contains **972 project modules**: the
  previously checked 963-module analytic closure and nine new modules.
- The nine maintained VOA areas contain **4,570 modules**; their overlap
  with the geometric entry is counted once in the 4,988-module total.
- An axiom-dependency audit covered all declarations originating in these
  project modules and the **794 TauCeti modules** loaded by the combined
  imports: **259,386 declarations**, including **161,646 theorems**.
- No audited declaration depends on axioms beyond `propext`,
  `Classical.choice`, and `Quot.sound`.

Mathlib and Lean's own declarations are outside those declaration counts.
The build reused matching, previously checked dependency artifacts. An
axiom audit checks proof dependencies; mathematical interpretation of the
definitions and theorem statements still requires review.

See `maintenance/geometric-verification.json` for the tested snapshot and
counts. After building, reproduce the declaration audit with:

```sh
lake env lean maintenance/audit-geometric.lean
```

Its output is written under `.lake/geometric-verification/`.
Historical modules outside the default import closures are not covered.

## Maintenance and upstream plans

- **Short term:** Improve documentation and examples, maintain reproducible
  builds and audits, and review the scope of foundational definitions.
- **Medium term:** Align foundational APIs with Mathlib and TauCeti and
  contribute reusable modules as incremental upstream changes.
- **Long term:** Merge maintained content into TauCeti while keeping this
  fork useful for VOA research and upstream integration.

Issue reports, documentation improvements, and contributions are welcome.

## Acknowledgements and license

We thank **Fedor K. Popov** and **Leonardo Rastelli** for the original
LeanVOA work. This maintained fork builds on their formalization.

Licensed under **Apache-2.0**; see `LICENSE`.
