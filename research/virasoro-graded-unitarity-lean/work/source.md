# 上游声明索引

各节名对应本单元的 Lean 模块。链接逐条指向 Fedor K. Popov 与 Leonardo Rastelli 的 [LeanVOA v1.1 固定源码](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965)，行号按原文件计算。共 109 个声明位置，包括目标定义、证明使用的引理及需要核对的上游数据。当前是否编译过相应声明，请查[模块范围](verification/scope.tsv)及[状态](STATE.md)。源码中有开放问题的旧注释，实际使用的前提以定理类型为准。

* [输入与归属](../input/README.md)记录原版及兼容分叉的区别、许可和具体源码差分。
* [本地证明对照](transition.md)说明每组声明的用途，特别是实际单商的秩界不需要仿射幺正性，最终转移则需要。
* [英文说明](argument.md)解释局部定号的三个分支、两种共轭约定 与平面测试。最终定理必须使用固定题面的第二槽共轭。

## Exhaustive

* `VirasoroFock` 的 [`Lld`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroFock.lean#L32)、[`Lld_virasoro`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroFock.lean#L37)、[`Lld_vacuum`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroFock.lean#L73)、[`vacuum_ne_zero`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroFock.lean#L83)
* `VirasoroNonvanishing` 的 [`exists_lam`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroNonvanishing.lean#L143)

## Connection

* `GradedUnitarity` 的 [`gradedSesq`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L449)、[`signedForm`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L321)、[`layer`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L505)、[`LayerPositive`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L531)、[`LayerNondegenerate`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L520)、[`GradedUnitary`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L557)、[`isPosOn_layer_zero_vacuum`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L712)
* `GoodFiltration` 的 [`GradedFlag`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GoodFiltration.lean#L73)、[`pieceIn`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GoodFiltration.lean#L110)、[`pieceLT`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GoodFiltration.lean#L121)
* `RealStructure` 的 [`RealStructure`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/RealStructure.lean#L79)、[`rho_L`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/RealStructure.lean#L108)
* `InvariantFormRadical` 的 [`gradedForm`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/InvariantFormRadical.lean#L364)、[`gradedForm_apply`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/InvariantFormRadical.lean#L367)

## Virasoro

* `VirasoroGrading` 的 [`energyVir_cons`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGrading.lean#L40)
* `VirasoroSpanning` 的 [`negWordVir_cons`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroSpanning.lean#L58)
* `LeeYangRigidity` 的 [`virasoroVOA_L_eq_Lop`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/LeeYangRigidity.lean#L78)
* `VirasoroSimple` 的 [`virasoroSimple`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroSimple.lean#L221)
* `VirasoroQuotientForm` 的 [`Bsimp`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L64)、[`Bsimp_normalized`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L69)、[`Bsimp_isSymmetric`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L150)、[`Bsimp_isFullyInvariant`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L75)、[`Bsimp_leftRadical`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L80)、[`mkQ_L`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L88)
* `InvariantFormRadical` 的 [`mem_maxGradedIdeal_iff_grading`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/InvariantFormRadical.lean#L344)、[`leftRadical_eq_maxGradedIdeal`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/InvariantFormRadical.lean#L278)
* `VirasoroGoodFiltration` 的 [`virFil`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGoodFiltration.lean#L76)、[`goodFil`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGoodFiltration.lean#L84)、[`virGradedFlag`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGoodFiltration.lean#L223)
* `VirasoroGradedUnitarity` 的 [`VirGradedUnitary`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGradedUnitarity.lean#L140)

## ThroughTwo

* `VirasoroLengthTwoArithmetic` 的 [`boundaryMinimalCentralCharge`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoArithmetic.lean#L297)
* `VirasoroLengthTwoBoundary` 的 [`boundaryCharge`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoBoundary.lean#L35)
* `VirasoroBoundaryRealStructure` 的 [`boundaryVirasoroRealStructure`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroBoundaryRealStructure.lean#L65)
* `VirasoroLengthTwoLayerPositive` 的 [`boundary_gradedUnitaryThroughTwo`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoLayerPositive.lean#L762)

## Transfer

* `TwoSeriesLevels` 的 [`twoSeriesLevels_kA`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesLevels.lean#L219)、[`twoSeriesLevels_c`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesLevels.lean#L229)
* `TwoSeriesAffine` 的 [`targetRealStructure`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L164)
* `TwoSeriesGenIncl` 的 [`twoSeries_gradedUnitary_of_affine_final`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L301)

## Actual

* `TwoSeriesFactors` 的 [`ASpace`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L36)、[`AVOA`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L31)、[`aAction`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L45)
* `TwoSeriesAffine` 的 [`affineForm`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L35)、[`affineRealStructure`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L99)、[`affineFlag`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L38)
* `TwoSeriesHodgeBG` 的 [`affineCompactLayerData`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeBG.lean#L548)、[`aMode_rho`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeBG.lean#L603)
* `TwoSeriesHodgeGeometry` 的 [`affineForm_normalized`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGeometry.lean#L67)
* `TwoSeriesHodgeGoodness` 的 [`aMode`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGoodness.lean#L58)、[`aMode_mkQ`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGoodness.lean#L65)、[`aMode_flag`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGoodness.lean#L79)、[`aMode_adj`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGoodness.lean#L87)
* `AffineSl2` 的 [`fabc`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2.lean#L87)、[`kappa`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2.lean#L97)
* `AffineSl2VermaDual` 的 [`adjointColour`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VermaDual.lean#L22)

## Joint

* `AffineSl2BelowCriticalFlag` 的 [`grading_le_span_creation`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalFlag.lean#L211)
* `AffineSl2JointGram` 的 [`universalForm_invariant`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2JointGram.lean#L26)、[`universalForm_normalized`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2JointGram.lean#L31)
* `ConcreteHodgeSymmetry` 的 [`simpleForm_mkQ`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/ConcreteHodgeSymmetry.lean#L64)

## Horizontal

* `AdamovicSymbolDescent` 的 [`weightPiece_le_wordSpanWt`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolDescent.lean#L116)、[`wordWt`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolDescent.lean#L62)、[`letterWt`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolDescent.lean#L57)、[`correctedWordState_mem_grading`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolDescent.lean#L72)
* `AdamovicSymbolWords` 的 [`letterOp`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolWords.lean#L59)、[`letterOp_current`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolWords.lean#L118)、[`letterOp_sugawara`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolWords.lean#L122)
* `AffineSl2GoodFiltration` 的 [`correctedAffineRFlag_modeCompatible`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GoodFiltration.lean#L758)、[`correctedWordState_mem_piece`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GoodFiltration.lean#L102)、[`conformalVector_mem_piece_one`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GoodFiltration.lean#L187)
* `BRSTGoodnessMatter` 的 [`correctedPiece_J_nonneg`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/BRSTGoodnessMatter.lean#L276)
* `AffineSl2Virasoro` 的 [`Lcomm_J_apply`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2Virasoro.lean#L709)

## Sugawara

* `AffineSl2VOA` 的 [`kappaInv`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VOA.lean#L475)
* `AffineSl2L0Cov` 的 [`Lsug0_eq_finsum_L0sum`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2L0Cov.lean#L882)、[`L0sum_apply`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2L0Cov.lean#L859)、[`sug0TermJ_apply`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2L0Cov.lean#L77)
* `AffineSl2VOAInstance` 的 [`closed_L`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VOAInstance.lean#L108)
* `AffineSl2BelowCriticalFlag` 的 [`J_mem_grading`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalFlag.lean#L183)

## Spectrum

* `TwoSeriesArakawaUnconditional` 的 [`twoSeries_sliceArakawa`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesArakawaUnconditional.lean#L506)
* `TwoSeriesDSSlice` 的 [`twoSeriesModelDetects_of_dsSlice`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesDSSlice.lean#L362)
* `TwoSeriesSliceMap` 的 [`dsSliceMap`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSliceMap.lean#L276)
* `TwoSeriesModelCharEndpoint` 的 [`twoSeriesModelCharacter_all`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesModelCharEndpoint.lean#L97)
* `TwoSeriesGenIncl` 的 [`symArrangementInclusion`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L282)
* `TwoSeriesArrangementSym` 的 [`jetPoincareCoreT0_of_symArrangement`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesArrangementSym.lean#L225)
* `TwoSeriesPoincareZero` 的 [`jetPoincareCore_of_T0`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesPoincareZero.lean#L260)
* `TwoSeriesHighDegSucc` 的 [`jetPoincareHigh2_of_core`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHighDegSucc.lean#L433)、[`jetPoincareHigh_of_two`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHighDegSucc.lean#L439)
* `TwoSeriesHighEndpoint` 的 [`modelSocleMembership_of_jetPoincare`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHighEndpoint.lean#L102)
* `TwoSeriesModelSocleEndpoint` 的 [`modelSocleSpectrum_of_membership`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesModelSocleEndpoint.lean#L234)
* `TwoSeriesStrictEndpoint` 的 [`twoSeriesSocleModel_of_strict`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesStrictEndpoint.lean#L333)
* `TwoSeriesSpectrumModel` 的 [`twoSeriesSocleSpectrum_of_models`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSpectrumModel.lean#L95)
* `TwoSeriesSocleDual` 的 [`TwoSeriesSocleSpectrum`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L145)、[`grDeg_finiteDimensional`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L77)、[`piece_le_aFil'`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L45)
* `TwoSeriesSocleDualCore` 的 [`sing`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDualCore.lean#L46)
* `TwoSeriesInvariantsSocle` 的 [`SocleIndex`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L300)、[`socleDegree`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L296)、[`inversions`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L291)
* `TwoSeriesStrictSqueeze` 的 [`mem_piece_of_mem_aFilL`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesStrictSqueeze.lean#L46)
* `TwoSeriesKoszulGr` 的 [`aFil`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L35)、[`aFilLT`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L38)、[`grKer`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L64)、[`aMode_aFil`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L43)、[`grRho`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L79)、[`grRho_mk`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L82)、[`grDeg`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L87)
