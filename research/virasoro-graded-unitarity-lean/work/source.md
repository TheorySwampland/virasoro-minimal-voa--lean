# 上游声明索引

各节名对应本单元的 Lean 模块。链接逐条指向 Fedor K. Popov 与 Leonardo Rastelli 的 [LeanVOA v1.1 固定源码](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965)，行号按原文件计算。共 318 个声明位置，包括目标定义、证明使用的引理及需要核对的上游数据。当前是否编译过相应声明，请查[模块范围](verification/scope.tsv)及[状态](STATE.md)。源码中有开放问题的旧注释，实际使用的前提以定理类型为准。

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

## Separation

* `InvariantFormRadical` 的 [`mem_maxGradedIdeal_iff_grading`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/InvariantFormRadical.lean#L344)、[`leftRadical_eq_maxGradedIdeal`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/InvariantFormRadical.lean#L278)、[`isSimple_iff_leftRadical_eq_bot`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/InvariantFormRadical.lean#L315)

## Bottom

* `QuotientVOA` 的 [`IsGradedIdeal`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/QuotientVOA.lean#L155)
* `ZhuPolynomialSimplicity` 的 [`exists_nat_weight_ne_bot_of_ideal_ne_bot`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Modules/ZhuPolynomialSimplicity.lean#L65)
* `AffineSl2BoundaryMaximalIdeal` 的 [`singularQuotientCurrentStable_isGraded`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BoundaryMaximalIdeal.lean#L379)、[`exists_positiveCurrentSingular_of_currentStable`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BoundaryMaximalIdeal.lean#L567)

## Quasi

* `GlobalConformalTowers` 的 [`globalDescendantFactor_real_pos`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GlobalConformalTowers.lean#L55)、[`L1_pow_Lneg1_pow`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GlobalConformalTowers.lean#L75)

## Comparison

* `GradedUnitarity` 的 [`GradedUnitaryAt`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/GradedUnitarity.lean#L542)

## Virasoro

* `VirasoroGrading` 的 [`energyVir_cons`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGrading.lean#L40)
* `VirasoroSpanning` 的 [`negWordVir_cons`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroSpanning.lean#L58)
* `LeeYangRigidity` 的 [`virasoroVOA_L_eq_Lop`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/LeeYangRigidity.lean#L78)
* `VirasoroSimple` 的 [`virasoroSimple`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroSimple.lean#L221)、[`virasoroSimple_isSimple`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroSimple.lean#L250)
* `VirasoroQuotientForm` 的 [`Bsimp`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L64)、[`Bsimp_normalized`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L69)、[`Bsimp_isSymmetric`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L150)、[`Bsimp_isFullyInvariant`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L75)、[`mkQ_L`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L88)
* `VirasoroGoodFiltration` 的 [`virFil`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGoodFiltration.lean#L76)、[`goodFil`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGoodFiltration.lean#L84)、[`virGradedFlag`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGoodFiltration.lean#L223)
* `VirasoroGradedUnitarity` 的 [`VirGradedUnitary`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGradedUnitarity.lean#L140)

## ThroughTwo

* `VirasoroLengthTwoArithmetic` 的 [`boundaryMinimalCentralCharge`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoArithmetic.lean#L297)
* `VirasoroLengthTwoBoundary` 的 [`boundaryCharge`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoBoundary.lean#L35)
* `VirasoroBoundaryRealStructure` 的 [`boundaryVirasoroRealStructure`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroBoundaryRealStructure.lean#L65)
* `VirasoroLengthTwoLayerPositive` 的 [`boundary_gradedUnitaryThroughTwo`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoLayerPositive.lean#L762)

## PrimarySource

* `AffineSl2Rigidity43` 的 [`weightOne_adj`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2Rigidity43.lean#L701)、[`wordDegA_nonneg`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2Rigidity43.lean#L717)、[`wordDegA_eq_nil_of_zero`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2Rigidity43.lean#L726)、[`wordDegA_eq_one`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2Rigidity43.lean#L735)、[`omega2_hspan_one`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2Rigidity43.lean#L752)、[`L1_grading_one`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2Rigidity43.lean#L767)
* `Induced` 的 [`bottom_injective`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Foundations/PBWTheorem/Induced.lean#L88)
* `AffineLie` 的 [`pbw`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Foundations/AffineLie.lean#L930)、[`vacuumVector_ne_zero`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Foundations/AffineLie.lean#L942)
* `AffineSl2VOAInstance` 的 [`closed_vacuum_ne_zero`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VOAInstance.lean#L207)

## SimpleAffine

* `QuotientVOA` 的 [`maxGradedIdeal`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/QuotientVOA.lean#L553)、[`isSimple_maxQuotientVOA'`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/QuotientVOA.lean#L723)、[`vacuum_not_mem_maxGradedIdeal`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/QuotientVOA.lean#L567)、[`quotientVOA_mkQ_smul`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/QuotientVOA.lean#L479)、[`maxQuotientVOA`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/QuotientVOA.lean#L586)
* `InvariantFormFHL2` 的 [`canonicalInvariantForm`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/InvariantFormFHL2.lean#L564)、[`canonicalInvariantForm_normalized`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/InvariantFormFHL2.lean#L573)、[`canonicalInvariantForm_isFullyInvariant`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/InvariantFormFHL2.lean#L568)
* `AffineSl2GoodFiltration` 的 [`correctedAffineRQuotientFlag`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GoodFiltration.lean#L778)、[`correctedAffineRQuotientFlag_piece`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GoodFiltration.lean#L785)、[`mode_piece_mem_piece_add`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GoodFiltration.lean#L457)
* `AffineSl2VOAInstance` 的 [`smul_currentState_eq_J`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VOAInstance.lean#L167)、[`currentState_mem_grading`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VOAInstance.lean#L173)
* `AffineSl2GeneralWordRelations` 的 [`simpleCurrent`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GeneralWordRelations.lean#L25)、[`simpleCurrent_mode_mkQ`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GeneralWordRelations.lean#L32)、[`simple_quasiPrimary`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GeneralWordRelations.lean#L42)、[`simpleForm`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GeneralWordRelations.lean#L49)
* `AffineSl2Reconstruction` 的 [`wordStateA_span`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2Reconstruction.lean#L173)
* `AffineSl2VOA` 的 [`J_vacuum_nonneg`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VOA.lean#L391)

## AffineStep

* `AffineSl2` 的 [`current_comm`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2.lean#L319)
* `Sl2CosetConcreteSimple` 的 [`maxQuotientAffineAction`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/Sl2CosetConcreteSimple.lean#L37)、[`simpleAction_current`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/Sl2CosetConcreteSimple.lean#L96)

## Rank

* `TwoSeriesInvariantsSocle` 的 [`SocleWord`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L281)、[`SocleIndex`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L300)、[`socleDegree`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L296)
* `TwoSeriesSocleDualCore` 的 [`sing`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDualCore.lean#L46)
* `TwoSeriesKoszulGr` 的 [`aFil`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L35)、[`aFilLT`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L38)、[`grKer`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L64)、[`grRho`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L79)、[`grDeg`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L87)
* `TwoSeriesSocleDual` 的 [`TwoSeriesSocleSpectrum`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L145)、[`grDeg_finiteDimensional`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L77)

## ConjugationSource

* `AffineSl2CurrentRealization` 的 [`toVacuumCurrentRealization`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2CurrentRealization.lean#L230)
* `AffineSl2VacuumEvaluation` 的 [`eval_J`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VacuumEvaluation.lean#L165)
* `AffineSl2VermaDual` 的 [`adjointColour`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VermaDual.lean#L22)、[`adjointColour_involutive`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VermaDual.lean#L25)
* `AffineSl2VacuumChevalley` 的 [`vacuumChevalley`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VacuumChevalley.lean#L95)、[`vacuumChevalley_current`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VacuumChevalley.lean#L104)
* `AffineSl2BelowCriticalRealStructure` 的 [`compactRho`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalRealStructure.lean#L221)、[`compactRho_J`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalRealStructure.lean#L239)、[`compactRho_compactRho`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalRealStructure.lean#L257)、[`compactRho_YA`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalRealStructure.lean#L356)、[`compactRho_sugawara`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalRealStructure.lean#L393)、[`compactRealStructure`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalRealStructure.lean#L426)

## Conjugation

* `QuotientVOA` 的 [`le_maxGradedIdeal'`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/QuotientVOA.lean#L717)、[`vacuum_not_mem_maxGradedIdeal`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/QuotientVOA.lean#L567)
* `TwoSeriesAffine` 的 [`affineUniversalConj`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L48)、[`affineUniversalConj_maxIdeal_stable`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L66)、[`affineConj`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L88)、[`affineRealStructure`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L99)

## Six

* `VirasoroGram56` 的 [`basis6`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGram56.lean#L742)、[`basis6_apply`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGram56.lean#L749)、[`canGram6_eq`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGram56.lean#L594)、[`canB_L6_L6`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGram56.lean#L444)、[`canB_L4L2_L4L2`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGram56.lean#L480)、[`canB_L3L3_L3L3`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGram56.lean#L522)、[`canB_L222_L222`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroGram56.lean#L566)
* `VirasoroQuotientForm` 的 [`canB_quot_mkQ`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroQuotientForm.lean#L132)

## SixScalar

* `VirasoroLengthTwoArithmetic` 的 [`neg_boundaryMinimalCentralCharge_sub_twentyTwo_fifths_nonneg`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroLengthTwoArithmetic.lean#L310)

## Top

* `QuasiPrimaryDecomp` 的 [`L1_Lneg1_grading`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Core/QuasiPrimaryDecomp.lean#L53)

## Gordon

* `VirasoroSingularGram` 的 [`Lop_positive_eq_zero_of_one_two`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroSingularGram.lean#L25)、[`singular_mem_maxIdeal`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroSingularGram.lean#L95)
* `VirasoroBSARecursion` 的 [`bsaSource_mem_maxIdeal`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroBSARecursion.lean#L336)
* `TwoSeriesCharacterLeading` 的 [`HasJetRelations`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterLeading.lean#L270)、[`twoSeries_hasJetRelations`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterLeading.lean#L302)
* `TwoSeriesCharacterSpanning` 的 [`GordonGood`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterSpanning.lean#L103)、[`goodFil_eq_gordonSpan`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterSpanning.lean#L397)
* `TwoSeriesCharacterReduction` 的 [`goodFil_top'`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterReduction.lean#L181)、[`goodFil_eq_span_gFamily`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterReduction.lean#L127)
* `TwoSeriesCharacterEndpoint` 的 [`twoSeries_hasJetRelations_all`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterEndpoint.lean#L67)
* `TwoSeriesCharacterAGCombinatorics` 的 [`gordonGood_tail`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterAGCombinatorics.lean#L33)

## Determinant

* `VirasoroVermaNonvanishing` 的 [`highestVector_ne_zero`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroVermaNonvanishing.lean#L94)
* `VirasoroVermaBasis` 的 [`vermaLevel_finrank`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroVermaBasis.lean#L232)
* `VirasoroScreeningSingular` 的 [`integer_screening_nonzero_singular`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroScreeningSingular.lean#L111)
* `VirasoroScreeningKacRoots` 的 [`screening_nonreal_kac_singular`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroScreeningKacRoots.lean#L90)
* `VirasoroKacSingularTransfer` 的 [`verma_kac_all_of_nonreal_singular`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/VirasoroKacSingularTransfer.lean#L27)
* `VirasoroCOne` 的 [`kac_determinant_eval`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Classification/COne/VirasoroCOne.lean#L171)

## ExactCount

* `FeiginFuchsLower` 的 [`curve_identity`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Classification/COne/FeiginFuchsLower.lean#L587)、[`dc_linIndep`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Classification/COne/FeiginFuchsLower.lean#L1244)
* `LYGramRank` 的 [`pow_dvd_det_of_ker`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/LYGramRank.lean#L143)
* `TwoSeriesCharacterKacOrders` 的 [`kwpRest_eval_q`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterKacOrders.lean#L273)、[`gram_shift_det_q`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterKacOrders.lean#L284)
* `TwoSeriesCharacterKacCount` 的 [`rcq_eq_orders`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterKacCount.lean#L290)
* `TwoSeriesCharacterGramRank` 的 [`rank_boundQ`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterGramRank.lean#L79)、[`rcq_le_gramRank`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterGramRank.lean#L223)、[`rcq_le_finrank`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterGramRank.lean#L238)
* `TwoSeriesCharacterAGIdentity` 的 [`twoSeries_character`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterAGIdentity.lean#L334)、[`twoSeries_hpbw`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterAGIdentity.lean#L345)

## Count

* `TwoSeriesInvariantsSocle` 的 [`SocleWord`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L281)、[`SocleIndex`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L300)、[`socleDegree`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L296)、[`socleWordCount`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L304)、[`SocleWordGordon`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L314)
* `TwoSeriesSocleCountGordon` 的 [`wt_eq`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleCountGordon.lean#L56)、[`socleWordCount_eq`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleCountGordon.lean#L96)、[`socleWordGordon`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleCountGordon.lean#L127)
* `TwoSeriesSocleCountWords` 的 [`sum_words_eq`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleCountWords.lean#L392)
* `TwoSeriesSocleCountMultisum` 的 [`coeff_F_one`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleCountMultisum.lean#L361)
* `TwoSeriesCharacterAGIdentity` 的 [`gordon_sum_eq_rcq`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterAGIdentity.lean#L242)
* `TwoSeriesCharacterKacCount` 的 [`rcq`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterKacCount.lean#L62)
* `TwoSeriesCharacterReduction` 的 [`finrank_pieceIn_le_gordon`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterReduction.lean#L154)、[`finrank_grading_le_gordon`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterReduction.lean#L231)
* `TwoSeriesCharacterEndpoint` 的 [`twoSeries_hpbw_of_gordonLowerBound`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterEndpoint.lean#L81)

## Link

* `AffineSl2BoundarySingularFamily` 的 [`denominator`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BoundarySingularFamily.lean#L61)、[`level`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BoundarySingularFamily.lean#L64)、[`level_noncritical`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BoundarySingularFamily.lean#L77)、[`level_add_two`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BoundarySingularFamily.lean#L72)
* `TwoSeriesLevels` 的 [`CosetLevels`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesLevels.lean#L42)、[`twoSeries_charge`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesLevels.lean#L130)、[`twoSeriesLevels`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesLevels.lean#L213)、[`twoSeriesLevels_kA`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesLevels.lean#L219)、[`twoSeriesLevels_c`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesLevels.lean#L229)
* `TwoSeriesAffine` 的 [`targetRealStructure`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L164)

## Arrangement

* `TwoSeriesJetPoincareVdm` 的 [`Lid`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesJetPoincareVdm.lean#L217)、[`degree_dD`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesJetPoincareVdm.lean#L410)
* `TwoSeriesGenInclLex` 的 [`exists_blocks_of_not_win`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenInclLex.lean#L333)
* `TwoSeriesJetPoincareArr` 的 [`VanishOn`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesJetPoincareArr.lean#L47)、[`Wn`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesJetPoincareArr.lean#L50)、[`ArrangementInclusion`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesJetPoincareArr.lean#L55)
* `TwoSeriesArrangementSym` 的 [`SymArrangementInclusion`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesArrangementSym.lean#L46)
* `TwoSeriesArrangementGen` 的 [`GenInclusion`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesArrangementGen.lean#L162)、[`arrangementInclusion_of_genInclusion`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesArrangementGen.lean#L177)
* `TwoSeriesGenIncl` 的 [`genInclusion`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L235)、[`arrangementInclusion`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L265)、[`symArrangementInclusion_one`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L268)、[`symArrangementInclusion`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L282)

## Poincare

* `TwoSeriesJetRing` 的 [`jetIdealT`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesJetRing.lean#L36)、[`tn`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesJetRing.lean#L43)
* `TwoSeriesMembershipLine` 的 [`tMonW`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesMembershipLine.lean#L102)
* `TwoSeriesMembershipEndpoint` 的 [`boxW`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesMembershipEndpoint.lean#L80)
* `TwoSeriesHighJet` 的 [`JetPoincare`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHighJet.lean#L379)、[`mk_mem_boxW_of_vars`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHighJet.lean#L359)
* `TwoSeriesJetPoincareDual` 的 [`pol_expand`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesJetPoincareDual.lean#L396)
* `TwoSeriesJetPoincareArr` 的 [`dot_pol_jet_n`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesJetPoincareArr.lean#L246)、[`jetPoincare_of_arrangement`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesJetPoincareArr.lean#L353)

## Actual

* `TwoSeriesSocleDual` 的 [`twoSeries_gradedUnitary_of_socleSpectrum`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L186)

## Transfer

* `TwoSeriesLevels` 的 [`twoSeriesLevels_kA`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesLevels.lean#L219)、[`twoSeriesLevels_c`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesLevels.lean#L229)
* `TwoSeriesAffine` 的 [`targetRealStructure`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L164)
* `TwoSeriesGenIncl` 的 [`twoSeries_gradedUnitary_of_affine_final`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L301)

## Coset

* `TwoSeriesAffine` 的 [`affineForm`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L35)、[`affineFlag`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L38)、[`affineRealStructure`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L99)、[`auxiliaryGradedUnitary`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L148)、[`targetRealStructure`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L164)
* `AffineSl2ScreeningSingular` 的 [`exists_nonzero_screening_highest`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2ScreeningSingular.lean#L61)
* `AffineSl2VacuumDeterminantOrder` 的 [`vacuum_determinant_order`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VacuumDeterminantOrder.lean#L272)
* `AffineSl2BelowCriticalNoWall` 的 [`layerNondegenerate_of_lower`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalNoWall.lean#L295)
* `AffineSl2BelowCriticalAnchor` 的 [`universal_gradedUnitary_belowCritical_unconditional`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalAnchor.lean#L214)

## Transport

* `LevelOneUnitaryPositivity` 的 [`bUnitary`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/LevelOneUnitaryPositivity.lean#L308)
* `TwoSeriesHodgeGoodness` 的 [`creation_shift`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGoodness.lean#L755)
* `TwoSeriesHodgeHarmonic` 的 [`harmonicVacuumNormalized_proved`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeHarmonic.lean#L542)、[`harmonicCreationAdjoint_proved`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeHarmonic.lean#L554)、[`harmonicWordsReal_proved`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeHarmonic.lean#L566)
* `TwoSeriesHodgeInputs` 的 [`brstHodgeInputs`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeInputs.lean#L50)、[`twoSeries_gradedUnitary_of_affine_hodgeFree`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeInputs.lean#L79)
* `TwoSeriesKoszulParity` 的 [`endpoint_oddZero`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulParity.lean#L123)、[`endpoint_negZero`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulParity.lean#L137)
* `TwoSeriesKoszulSymbolMaps` 的 [`koszulResidual_endpoint`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulSymbolMaps.lean#L261)
* `TwoSeriesKoszulInvariants` 的 [`leadKoszulEmbedding`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulInvariants.lean#L69)、[`rank_leadCohom_le_affineInvariants`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulInvariants.lean#L74)、[`twoSeries_gradedUnitary_of_affine_invariants`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulInvariants.lean#L186)
* `TwoSeriesCharacterGU` 的 [`twoSeries_gradedUnitary_of_affine_invariants_gordon_final`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesCharacterGU.lean#L57)
* `TwoSeriesInvariantsSocle` 的 [`finiteDimensional_and_finrank_le_of_socle`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L207)、[`twoSeries_affineInvariants_rank_le_socleWordCount`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L426)
* `TwoSeriesSocleDual` 的 [`TwoSeriesSocleSpectrum`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L145)、[`twoSeries_gradedUnitary_of_socleSpectrum`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L186)
* `TwoSeriesKoszulGr` 的 [`grKer`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L64)、[`grRho`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L79)、[`grDeg`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L87)

## Factor

* `TwoSeriesFactors` 的 [`AVOA`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L31)、[`ASpace`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L36)、[`ASVA`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L41)、[`aAction`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L45)、[`matterAction`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L120)、[`brstComplex`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L146)、[`brstComplex_Q`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L150)、[`brstComplex_cohomology_vacuum_ne_zero`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L157)
* `Sl2CosetConcreteSimple` 的 [`simpleAction`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/Sl2CosetConcreteSimple.lean#L89)、[`simpleAction_current`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/Sl2CosetConcreteSimple.lean#L96)
* `DSMorphismSl2` 的 [`tensorGradingHyp_of_natSupported`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/DSMorphismSl2.lean#L628)、[`parityCompatible_toSuper`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/DSMorphismSl2.lean#L671)
* `AffineSl2BoundaryMaximalIdeal` 的 [`exists_positiveCurrentSingular_of_currentStable`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BoundaryMaximalIdeal.lean#L567)

## Actual

* `TwoSeriesFactors` 的 [`ASpace`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L36)、[`AVOA`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L31)、[`aAction`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesFactors.lean#L45)
* `TwoSeriesAffine` 的 [`affineForm`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L35)、[`affineRealStructure`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L99)、[`affineFlag`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesAffine.lean#L38)
* `TwoSeriesHodgeBG` 的 [`affineCompactLayerData`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeBG.lean#L548)、[`aMode_rho`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeBG.lean#L603)
* `TwoSeriesHodgeGeometry` 的 [`affineForm_normalized`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGeometry.lean#L67)
* `TwoSeriesHodgeGoodness` 的 [`aMode`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGoodness.lean#L58)、[`aMode_mkQ`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGoodness.lean#L65)、[`aMode_flag`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGoodness.lean#L79)、[`aMode_adj`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHodgeGoodness.lean#L87)
* `AffineSl2` 的 [`fabc`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2.lean#L87)、[`kappa`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2.lean#L97)
* `AffineSl2VermaDual` 的 [`adjointColour`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VermaDual.lean#L22)

## Creation

* `AffineSl2BelowCriticalFlag` 的 [`grading_le_span_creation`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BelowCriticalFlag.lean#L211)
* `AffineSl2Assembly` 的 [`gradingZA_le_hspan`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2Assembly.lean#L384)、[`wordDegA_cons`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2Assembly.lean#L301)
* `AffineSl2VOA` 的 [`wordStateA_cons`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VOA.lean#L431)、[`J_mem_gradingZA`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VOA.lean#L209)、[`vacuumA_mem_gradingZA_zero`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VOA.lean#L169)

## CorrectedSource

* `JetStrictSqueeze` 的 [`mem_of_mem_iSup_indep`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/JetStrictSqueeze.lean#L51)
* `AdamovicSymbolDescent` 的 [`weightPiece_le_wordSpanWt`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolDescent.lean#L116)、[`wordWt`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolDescent.lean#L62)、[`letterWt`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolDescent.lean#L57)、[`correctedWordState_mem_grading`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolDescent.lean#L72)
* `AdamovicSymbolWords` 的 [`letterOp`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolWords.lean#L59)、[`letterOp_current`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolWords.lean#L118)、[`letterOp_sugawara`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AdamovicSymbolWords.lean#L122)

## Corrected

* `AffineSl2GoodFiltration` 的 [`correctedAffineRFlag_modeCompatible`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GoodFiltration.lean#L758)、[`correctedWordState_mem_piece`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GoodFiltration.lean#L102)、[`conformalVector_mem_piece_one`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2GoodFiltration.lean#L187)
* `BRSTGoodnessMatter` 的 [`correctedPiece_J_nonneg`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/BRSTGoodnessMatter.lean#L276)、[`correctedWord_J_nonneg`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/BRSTGoodnessMatter.lean#L219)
* `AffineSl2Virasoro` 的 [`Lcomm_J_apply`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2Virasoro.lean#L709)

## Wakimoto

* `AffineSl2VOA` 的 [`kappaInv`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VOA.lean#L475)、[`J_gradingZA_eq_zero`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2VOA.lean#L218)
* `AffineSl2L0Cov` 的 [`hYA_L0`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2L0Cov.lean#L1090)、[`Lsug0_eq_finsum_L0sum`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2L0Cov.lean#L882)、[`L0sum_apply`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2L0Cov.lean#L859)、[`sug0TermJ_apply`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2L0Cov.lean#L77)

## Membership

* `TwoSeriesMembershipLine` 的 [`modelSocleMembership_of_below`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesMembershipLine.lean#L268)
* `TwoSeriesHighReduce` 的 [`vMem_le_box_of_jetPoincare`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHighReduce.lean#L354)
* `TwoSeriesBoxFusion` 的 [`boxCount_all`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesBoxFusion.lean#L755)
* `TwoSeriesModelSocleEndpoint` 的 [`modelSocleSpectrum_of_membership`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesModelSocleEndpoint.lean#L234)

## Spectrum

* `AffineSl2BoundaryVacuumCharacter` 的 [`coeff_character_le_product`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/AffineSl2BoundaryVacuumCharacter.lean#L77)
* `TwoSeriesStrictEndpoint` 的 [`modelCharacterBound_of`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesStrictEndpoint.lean#L287)、[`twoSeriesStrictModel`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesStrictEndpoint.lean#L318)
* `TwoSeriesArakawaUnconditional` 的 [`twoSeries_sliceArakawa`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesArakawaUnconditional.lean#L506)
* `TwoSeriesDSSlice` 的 [`twoSeriesModelDetects_of_dsSlice`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesDSSlice.lean#L362)
* `TwoSeriesSliceMap` 的 [`dsSliceMap`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSliceMap.lean#L276)
* `TwoSeriesModelCharFermionic` 的 [`fermSeries_eq_product`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesModelCharFermionic.lean#L351)
* `TwoSeriesModelCharCountG` 的 [`fermSeries_le_model`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesModelCharCountG.lean#L244)
* `TwoSeriesModelCharEndpoint` 的 [`twoSeriesModelCharacter_all`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesModelCharEndpoint.lean#L97)
* `TwoSeriesGenIncl` 的 [`symArrangementInclusion`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesGenIncl.lean#L282)
* `TwoSeriesArrangementSym` 的 [`jetPoincareCoreT0_of_symArrangement`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesArrangementSym.lean#L225)
* `TwoSeriesPoincareZero` 的 [`jetPoincareCore_of_T0`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesPoincareZero.lean#L260)
* `TwoSeriesHighDegSucc` 的 [`jetPoincareHigh2_of_core`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHighDegSucc.lean#L433)、[`jetPoincareHigh_of_two`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesHighDegSucc.lean#L439)
* `TwoSeriesStrictEndpoint` 的 [`twoSeriesSocleModel_of_strict`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesStrictEndpoint.lean#L333)
* `TwoSeriesSpectrumModel` 的 [`twoSeriesSocleSpectrum_of_models`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSpectrumModel.lean#L95)
* `TwoSeriesSocleDual` 的 [`TwoSeriesSocleSpectrum`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L145)、[`grDeg_finiteDimensional`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L77)、[`piece_le_aFil'`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDual.lean#L45)
* `TwoSeriesSocleDualCore` 的 [`sing`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesSocleDualCore.lean#L46)
* `TwoSeriesInvariantsSocle` 的 [`SocleIndex`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L300)、[`socleDegree`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L296)、[`inversions`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesInvariantsSocle.lean#L291)
* `TwoSeriesStrictSqueeze` 的 [`mem_piece_of_mem_aFilL`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesStrictSqueeze.lean#L46)
* `TwoSeriesKoszulGr` 的 [`aFil`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L35)、[`aFilLT`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L38)、[`grKer`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L64)、[`aMode_aFil`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L43)、[`grRho`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L79)、[`grRho_mk`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L82)、[`grDeg`](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/VOA/Examples/TwoSeriesKoszulGr.lean#L87)
