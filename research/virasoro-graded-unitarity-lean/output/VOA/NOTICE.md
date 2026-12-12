# LeanVOA

Selected modules from [LeanVOA](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965), by Fedor K. Popov and Leonardo Rastelli, are used under the [Apache License, Version 2.0](LICENSE). Individual authors and notices are retained in the source files.

The Atlas 28 port uses Lean 4.37.0-rc1 and mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The original project used Lean 4.35.0-rc3 and mathlib `b63f6e8a68d220e3b3bc4f3792bb53650d375f24`. The original build files are in [the input snapshot](../../input/leanvoa/).

The Virasoro bridge requires only the grading and quasi-primary theorems in `Examples/VirasoroSelfDual.lean`. The port omits the separate self-duality theorem and its import of `VOA.Modules.StronglyRational`. Both retained theorem proofs are unchanged.
