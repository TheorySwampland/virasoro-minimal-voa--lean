from pathlib import Path
import re
from restore import upstream
raw=upstream()
REF='https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/'
spec='''
Exhaustive VirasoroFock Lld Lld_virasoro Lld_vacuum vacuum_ne_zero
Exhaustive VirasoroNonvanishing exists_lam
Connection Core/GradedUnitarity gradedSesq signedForm layer LayerPositive LayerNondegenerate GradedUnitary isPosOn_layer_zero_vacuum
Connection Core/GoodFiltration GradedFlag pieceIn pieceLT
Connection Core/RealStructure RealStructure rho_L
Connection Core/InvariantFormRadical gradedForm gradedForm_apply
Separation Core/InvariantFormRadical mem_maxGradedIdeal_iff_grading leftRadical_eq_maxGradedIdeal isSimple_iff_leftRadical_eq_bot
Bottom Core/QuotientVOA IsGradedIdeal
Bottom Modules/ZhuPolynomialSimplicity exists_nat_weight_ne_bot_of_ideal_ne_bot
Bottom AffineSl2BoundaryMaximalIdeal singularQuotientCurrentStable_isGraded exists_positiveCurrentSingular_of_currentStable
Quasi Core/GlobalConformalTowers globalDescendantFactor_real_pos L1_pow_Lneg1_pow
Comparison Core/GradedUnitarity GradedUnitaryAt
Virasoro VirasoroGrading energyVir_cons
Virasoro VirasoroSpanning negWordVir_cons
Virasoro LeeYangRigidity virasoroVOA_L_eq_Lop
Virasoro VirasoroSimple virasoroSimple virasoroSimple_isSimple
Virasoro VirasoroQuotientForm Bsimp Bsimp_normalized Bsimp_isSymmetric Bsimp_isFullyInvariant mkQ_L
Virasoro VirasoroGoodFiltration virFil goodFil virGradedFlag
Virasoro VirasoroGradedUnitarity VirGradedUnitary
ThroughTwo VirasoroLengthTwoArithmetic boundaryMinimalCentralCharge
ThroughTwo VirasoroLengthTwoBoundary boundaryCharge
ThroughTwo VirasoroBoundaryRealStructure boundaryVirasoroRealStructure
ThroughTwo VirasoroLengthTwoLayerPositive boundary_gradedUnitaryThroughTwo
PrimarySource AffineSl2Rigidity43 weightOne_adj wordDegA_nonneg wordDegA_eq_nil_of_zero wordDegA_eq_one omega2_hspan_one L1_grading_one
PrimarySource Foundations/PBWTheorem/Induced bottom_injective
PrimarySource Foundations/AffineLie pbw vacuumVector_ne_zero
PrimarySource AffineSl2VOAInstance closed_vacuum_ne_zero
SimpleAffine Core/QuotientVOA maxGradedIdeal isSimple_maxQuotientVOA' vacuum_not_mem_maxGradedIdeal quotientVOA_mkQ_smul maxQuotientVOA
SimpleAffine Core/InvariantFormFHL2 canonicalInvariantForm canonicalInvariantForm_normalized canonicalInvariantForm_isFullyInvariant
SimpleAffine AffineSl2GoodFiltration correctedAffineRQuotientFlag correctedAffineRQuotientFlag_piece mode_piece_mem_piece_add
SimpleAffine AffineSl2VOAInstance smul_currentState_eq_J currentState_mem_grading
SimpleAffine AffineSl2GeneralWordRelations simpleCurrent simpleCurrent_mode_mkQ simple_quasiPrimary simpleForm
SimpleAffine AffineSl2Reconstruction wordStateA_span
SimpleAffine AffineSl2VOA J_vacuum_nonneg
AffineStep AffineSl2 current_comm
AffineStep Sl2CosetConcreteSimple maxQuotientAffineAction simpleAction_current
Rank TwoSeriesInvariantsSocle SocleWord SocleIndex socleDegree
Rank TwoSeriesSocleDualCore sing
Rank TwoSeriesKoszulGr aFil aFilLT grKer grRho grDeg
Rank TwoSeriesSocleDual TwoSeriesSocleSpectrum grDeg_finiteDimensional
ConjugationSource AffineSl2CurrentRealization toVacuumCurrentRealization
ConjugationSource AffineSl2VacuumEvaluation eval_J
ConjugationSource AffineSl2VermaDual adjointColour adjointColour_involutive
ConjugationSource AffineSl2VacuumChevalley vacuumChevalley vacuumChevalley_current
ConjugationSource AffineSl2BelowCriticalRealStructure compactRho compactRho_J compactRho_compactRho compactRho_YA compactRho_sugawara compactRealStructure
Conjugation Core/QuotientVOA le_maxGradedIdeal' vacuum_not_mem_maxGradedIdeal
Conjugation TwoSeriesAffine affineUniversalConj affineUniversalConj_maxIdeal_stable affineConj affineRealStructure
Six VirasoroGram56 basis6 basis6_apply canGram6_eq canB_L6_L6 canB_L4L2_L4L2 canB_L3L3_L3L3 canB_L222_L222
Six VirasoroQuotientForm canB_quot_mkQ
SixScalar VirasoroLengthTwoArithmetic neg_boundaryMinimalCentralCharge_sub_twentyTwo_fifths_nonneg
Top Core/QuasiPrimaryDecomp L1_Lneg1_grading
Gordon VirasoroSingularGram Lop_positive_eq_zero_of_one_two singular_mem_maxIdeal
Gordon VirasoroBSARecursion bsaSource_mem_maxIdeal
Gordon TwoSeriesCharacterLeading HasJetRelations twoSeries_hasJetRelations
Gordon TwoSeriesCharacterSpanning GordonGood goodFil_eq_gordonSpan
Gordon TwoSeriesCharacterReduction goodFil_top' goodFil_eq_span_gFamily
Gordon TwoSeriesCharacterEndpoint twoSeries_hasJetRelations_all
Gordon TwoSeriesCharacterAGCombinatorics gordonGood_tail
Count TwoSeriesInvariantsSocle SocleWord SocleIndex socleDegree socleWordCount SocleWordGordon
Count TwoSeriesSocleCountGordon wt_eq socleWordCount_eq socleWordGordon
Count TwoSeriesSocleCountWords sum_words_eq
Count TwoSeriesSocleCountMultisum coeff_F_one
Count TwoSeriesCharacterAGIdentity gordon_sum_eq_rcq
Count TwoSeriesCharacterKacCount rcq
Count TwoSeriesCharacterReduction finrank_pieceIn_le_gordon finrank_grading_le_gordon
Count TwoSeriesCharacterEndpoint twoSeries_hpbw_of_gordonLowerBound
Link AffineSl2BoundarySingularFamily denominator level level_noncritical level_add_two
Link TwoSeriesLevels CosetLevels twoSeries_charge twoSeriesLevels twoSeriesLevels_kA twoSeriesLevels_c
Link TwoSeriesAffine targetRealStructure
Arrangement TwoSeriesJetPoincareVdm Lid degree_dD
Arrangement TwoSeriesGenInclLex exists_blocks_of_not_win
Arrangement TwoSeriesJetPoincareArr VanishOn Wn ArrangementInclusion
Arrangement TwoSeriesArrangementSym SymArrangementInclusion
Arrangement TwoSeriesArrangementGen GenInclusion arrangementInclusion_of_genInclusion
Arrangement TwoSeriesGenIncl genInclusion arrangementInclusion symArrangementInclusion_one symArrangementInclusion
Poincare TwoSeriesJetRing jetIdealT tn
Poincare TwoSeriesMembershipLine tMonW
Poincare TwoSeriesMembershipEndpoint boxW
Poincare TwoSeriesHighJet JetPoincare mk_mem_boxW_of_vars
Poincare TwoSeriesJetPoincareDual pol_expand
Poincare TwoSeriesJetPoincareArr dot_pol_jet_n jetPoincare_of_arrangement
Actual TwoSeriesSocleDual twoSeries_gradedUnitary_of_socleSpectrum
Transfer TwoSeriesLevels twoSeriesLevels_kA twoSeriesLevels_c
Transfer TwoSeriesAffine targetRealStructure
Transfer TwoSeriesGenIncl twoSeries_gradedUnitary_of_affine_final
Actual TwoSeriesFactors ASpace AVOA aAction
Actual TwoSeriesAffine affineForm affineRealStructure affineFlag
Actual TwoSeriesHodgeBG affineCompactLayerData aMode_rho
Actual TwoSeriesHodgeGeometry affineForm_normalized
Actual TwoSeriesHodgeGoodness aMode aMode_mkQ aMode_flag aMode_adj
Actual AffineSl2 fabc kappa
Actual AffineSl2VermaDual adjointColour
Creation AffineSl2BelowCriticalFlag grading_le_span_creation
Creation AffineSl2Assembly gradingZA_le_hspan wordDegA_cons
Creation AffineSl2VOA wordStateA_cons J_mem_gradingZA vacuumA_mem_gradingZA_zero
CorrectedSource JetStrictSqueeze mem_of_mem_iSup_indep
CorrectedSource AdamovicSymbolDescent weightPiece_le_wordSpanWt wordWt letterWt correctedWordState_mem_grading
CorrectedSource AdamovicSymbolWords letterOp letterOp_current letterOp_sugawara
Corrected AffineSl2GoodFiltration correctedAffineRFlag_modeCompatible correctedWordState_mem_piece conformalVector_mem_piece_one
Corrected BRSTGoodnessMatter correctedPiece_J_nonneg correctedWord_J_nonneg
Corrected AffineSl2Virasoro Lcomm_J_apply
Wakimoto AffineSl2VOA kappaInv J_gradingZA_eq_zero
Wakimoto AffineSl2L0Cov hYA_L0 Lsug0_eq_finsum_L0sum L0sum_apply sug0TermJ_apply
Spectrum TwoSeriesArakawaUnconditional twoSeries_sliceArakawa
Spectrum TwoSeriesDSSlice twoSeriesModelDetects_of_dsSlice
Spectrum TwoSeriesSliceMap dsSliceMap
Spectrum TwoSeriesModelCharEndpoint twoSeriesModelCharacter_all
Spectrum TwoSeriesGenIncl symArrangementInclusion
Spectrum TwoSeriesArrangementSym jetPoincareCoreT0_of_symArrangement
Spectrum TwoSeriesPoincareZero jetPoincareCore_of_T0
Spectrum TwoSeriesHighDegSucc jetPoincareHigh2_of_core jetPoincareHigh_of_two
Spectrum TwoSeriesHighEndpoint modelSocleMembership_of_jetPoincare
Spectrum TwoSeriesModelSocleEndpoint modelSocleSpectrum_of_membership
Spectrum TwoSeriesStrictEndpoint twoSeriesSocleModel_of_strict
Spectrum TwoSeriesSpectrumModel twoSeriesSocleSpectrum_of_models
Spectrum TwoSeriesSocleDual TwoSeriesSocleSpectrum grDeg_finiteDimensional piece_le_aFil'
Spectrum TwoSeriesSocleDualCore sing
Spectrum TwoSeriesInvariantsSocle SocleIndex socleDegree inversions
Spectrum TwoSeriesStrictSqueeze mem_piece_of_mem_aFilL
Spectrum TwoSeriesKoszulGr aFil aFilLT grKer aMode_aFil grRho grRho_mk grDeg
'''
def find(orig,key):
    return [i for i,l in enumerate(orig.decode().splitlines(),1) if re.match(
        r"^(?:@\[.*?\]\s+)?(?:(?:noncomputable|private|protected|unsafe) )*(?:abbrev|theorem|lemma|def|instance|structure) "+re.escape(key)+r"(?![.\w'])",l)]
count=0
lines=[]
prev=None
for row in spec.strip().splitlines():
    local,stem,*names=row.split()
    file=Path('VOA')/((stem if '/' in stem else 'Examples/'+stem)+'.lean')
    hits=[]
    for key in names:
        ids=find(raw[file],key)
        if len(ids)!=1: raise ValueError((file,key,ids))
        hits.append('[`'+key+'`]('+REF+str(file)+'#L'+str(ids[0])+')')
        count+=1
    if prev!=local:
        lines.append('\n## '+local+'\n')
    prev=local
    if hits: lines.append('* `'+file.stem+'` 的 '+'、'.join(hits))
print('located',count)
p=Path('work/source.md')
head=p.read_text().split('## Exhaustive')[0].rstrip()
head=re.sub(r'共 [0-9]+ 个声明位置', '共 '+str(count)+' 个声明位置',head)
p.write_text(head+'\n'+'\n'.join(lines)+'\n')
