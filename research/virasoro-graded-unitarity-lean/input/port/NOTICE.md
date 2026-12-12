# LeanVOA compatibility source

The source base is [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965) by Fedor K. Popov and Leonardo Rastelli. Compatibility edits come from [the maintained fork by jcguu95 and contributors](https://github.com/jcguu95/Lean_VOA/tree/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1). Both distributions carry the same Apache License, Version 2.0. Copyright notices remain in the source. See the copy of the license supplied with the VOA sources.

The Atlas 28 adaptation uses the original module paths. Files changed relative to v1.1 have a notice naming the fork and its source path. The two-step verification tree also retains only the grading and quasi-primary part of VirasoroSelfDual. The full transfer uses the complete file.

The fork targets Lean 4.37.0-rc1 and mathlib 9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52. Atlas 28 targets the same Lean release and mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. The fork also depends on TauCeti for a separate development. No TauCeti module occurs in the Atlas 28 import closure. The fork's build and axiom reports concern its own toolchain and sources.
