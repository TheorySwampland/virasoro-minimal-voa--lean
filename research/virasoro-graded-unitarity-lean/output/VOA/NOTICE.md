# LeanVOA

Selected modules from [LeanVOA](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965), by Fedor K. Popov and Leonardo Rastelli, are used under the [Apache License, Version 2.0](LICENSE). Individual authors and notices are retained in the source files.

The Atlas 28 port uses Lean 4.37.0-rc1 and mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The original project used Lean 4.35.0-rc3 and mathlib `b63f6e8a68d220e3b3bc4f3792bb53650d375f24`. The original build files are in [the input snapshot](../../input/leanvoa/).

The Virasoro bridge requires only the grading and quasi-primary theorems in `Examples/VirasoroSelfDual.lean`. The port omits the separate self-duality theorem and its import of `VOA.Modules.StronglyRational`. Both retained theorem proofs are unchanged. The short Virasoro tree and the optional reduced transfer use this omission. The unabridged transfer restores the original self-duality file.

For the small standalone connection to GradedUnitary, the two declarations gradedForm and gradedForm_apply have been moved from InvariantFormRadical to GradedForm. The declarations retain their full source text. GradedUnitarity imports this factored file and uses the [jcguu95 fork's](https://github.com/jcguu95/Lean_VOA/tree/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1) simplifier update for the orthogonality API. The unabridged transfer and two-step reconstructions use the original module organization. No conclusion from Li’s radical theorem is used as an extra assumption in the split module.

The short tree also takes the compatibility edits in InvariantFormCanonicalPStep, VirasoroFockConjugation, VirasoroGrading, VirasoroLengthTwoLayerPositive, VirasoroLengthTwoSpanning and VirasoroSpanning from [jcguu95/Lean_VOA at 72b113f9](https://github.com/jcguu95/Lean_VOA/tree/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1), with the original import paths retained. The corresponding unmodified files are preserved in the source supplement. The fork is also distributed under Apache-2.0.

Atlas28.Bottom adapts the occupied-weight argument of Fedor K. Popov's VOA.Modules.ZhuPolynomialSimplicity under Apache-2.0. It proves vanishing directly on the graded subspace using the mode degree. The source header describes this change.

The short and reduced trees narrow the Mathlib umbrella in Leonardo Rastelli's VirasoroLengthTwoArithmetic and restore the direct Orthogonal import in VirasoroLengthTwoTowers. Neither file changes any declaration. Atlas28.CorrectedSource selects universal statements from Fedor Popov's JetStrictSqueeze, BRSTGoodnessMatter, AdamovicSymbolWords and AdamovicSymbolDescent. Atlas28.PrimarySource selects the weight-one arguments from Leonardo Rastelli's AffineSl2Rigidity43. Both selections keep the original proofs in separate namespaces.

The affine entry includes PBWTheorem/Construction, LieRep and Induced from the release. Foundations/AffineLie uses the 4.37 compatibility changes from the same jcguu95 fork described above. Its original file and the sources of the 26-module addition are also preserved in the release supplement.
