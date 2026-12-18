# Deterministic polynomial-time algorithms for balanced autarkies of bounded maximum deficiency

Nidhal Mghirbi and Seth Douglas

## Reading the checked proof

The shortest route through the formal proof starts at [MaximumSupport.lean](MaximumSupport.lean). Its input is a single mathematical statement.

```lean
∃ L : ℕ → ℕ, Computable L ∧ ∀ d, Hitting.DetectsAll d (L d)
```

For each deletion order, one computable rule must supply a radius that works in every dimension. The conclusion gives a correct decision predicate, a bound of (m + 1)² calls in the deletion procedure for m rows, and the existence of a quasi-maximal autarky whose support contains that of every balanced autarky. This is a conditional theorem. The predicate and existence proofs use classical choices. They are not executable polynomial-time programs.

[TheoremBBridge.lean](TheoremBBridge.lean) compares ordered lists with the increasing enumerations of finite sets, verifies the extension-field step and uses existence of a faithful center. Its equivalences identify the remaining obligation. They do not discharge it.

## How far the formal argument goes

The general hitting argument reaches Proposition 6.1. If detection fails at every radius for a fixed order, Lean constructs an infinite array with the specified rank, locality, persistence and indiscernibility properties. The paper excludes that array in the rest of Sections 6 to 8 and obtains a computable bound in Section 9. Both steps remain handwritten. The upper bound in Appendix A is also handwritten. The lower bound in that appendix is machine checked. Appendix B is a finite computation.

For Lemma 5.2 the formal statement bounds the number of rows. The paper also covers a bound on the number of columns by comparing square subminors. The code for equation (B) in this edition is `row_lift`. The older name `IdB.identity_B` refers to a separate reciprocal identity.

The randomized statement counts bad random tapes for the adaptive deletion process. It does not require the detection hypothesis. The running-time estimates, extraction of concrete algorithms from classical constructions and translation to the Handbook's conventions are mathematical arguments in the paper.

## From the paper to Lean

The links lead to declaration lines in the supplied sources. The table identifies the relevant mathematics. Individual declarations can prove a component of a paper statement or use a different formulation. The precise quantified statement and any hypotheses are in the linked file.

| Paper | Entry points |
| --- | --- |
| §2 · Hall deficiency and forests | [`maxDef_eq_card_sub_matchingNumber`](autarkies/Autarkies/Matching.lean#L67), [`lemma_2_1`](autarkies/Autarkies/ForestSelection.lean#L78), [`strict_satisfiable`](autarkies/Autarkies/Strict.lean#L338) |
| §2 · assembling blocks | [`assembly`](autarkies/Autarkies/Decomp.lean#L61), [`lemma_2_2`](autarkies/Autarkies/Merge.lean#L428) |
| §3 · a surviving coefficient and (A) | [`lemma_3_1`](autarkies/Autarkies/Block.lean#L317), [`formulaA`](autarkies/Autarkies/FormulaA.lean#L214) |
| §3 · polynomial substitution and (B) | [`row_lift`](autarkies/Autarkies/LiftAlg.lean#L31), [`Gc_eq_groupedCube`](autarkies/Autarkies/LiftMain.lean#L176), [`exists_Gc_ne_zero`](autarkies/Autarkies/Nonvanishing.lean#L53) |
| §3 · minor span (C) and list size | [`tAbsorb`](autarkies/Autarkies/Minors.lean#L156), [`Gc_mem_Vspace`](autarkies/Autarkies/LiftMain.lean#L211), [`card_testPoints`](autarkies/Autarkies/BlockTest.lean#L103) |
| §4 · decision from detection | [`block_test_faithful`](autarkies/Autarkies/TheoremA.lean#L44), [`theoremA_decision`](autarkies/Autarkies/TheoremA.lean#L81) |
| §4 · deletion and maximum support | [`deletion_correct`](autarkies/Autarkies/Deletion.lean#L243), [`deletion_calls_le`](autarkies/Autarkies/Deletion.lean#L354), [`maxSupport`](autarkies/Autarkies/Recognition.lean#L100), [`detection_to_maximum_support`](MaximumSupport.lean#L15) |
| Corollary 4.2 · rank and integral witnesses | [`exists_integer_witness`](autarkies/Autarkies/Cor42.lean#L177), [`corollary_4_2`](autarkies/Autarkies/Cor42.lean#L373) |
| Theorem 4.3 · adaptive probability bound | [`block_no_false_positive`](autarkies/Autarkies/Random.lean#L90), [`card_call_err`](autarkies/Autarkies/Theorem43.lean#L130), [`theorem_4_3_eps`](autarkies/Autarkies/Theorem43.lean#L211) |
| Lemma 4.4 and Theorem 4.5 · oracle reductions | [`lemma_4_4`](autarkies/Autarkies/Lemma44.lean#L100), [`theorem_4_5_from_qm`](autarkies/Autarkies/Recognition.lean#L160), [`theorem_4_5_from_sat`](autarkies/Autarkies/SelfReduceMain.lean#L135) |
| §5 · faithful points and failed tests | [`lemma_5_1`](hitting/Hitting/Lemma51.lean#L134), [`faithfulCenterExists`](hitting/Hitting/Lemma51.lean#L211), [`one_mem_Vspace_of_failed_test`](hitting/Hitting/Section51.lean#L151) |
| §5 · ranks and persistence | [`lemma_5_2_general`](hitting/Hitting/Lemma52.lean#L241), [`eq_1`](hitting/Hitting/Lemma52Eq1.lean#L128), [`persistence`](hitting/Hitting/Persistence.lean#L193) |
| §5 · local constraints | [`lemma_5_3`](hitting/Hitting/Lemma53Final.lean#L86), [`section5_summary`](hitting/Hitting/Section5.lean#L36) |
| Proposition 6.1 · infinite array | [`ramsey_multi`](hitting/Hitting/Ramsey.lean#L134), [`exists_model`](hitting/Hitting/Prop61.lean#L25), [`proposition_6_1_of_not_detectsAll`](hitting/Hitting/Prop61.lean#L277) |
| Appendix A · finite field and lower bound | [`mul_assoc'`](hitting/Hitting/GF16.lean#L69), [`theoremA1_necessity`](hitting/Hitting/AppendixALower.lean#L192), [`TheoremB_L_ge_four_mul`](hitting/Hitting/AppendixALower.lean#L170) |
| Theorem B · equivalences | [`theoremB_iff`](TheoremBBridge.lean#L126), [`detection_iff_theoremB`](TheoremBBridge.lean#L131) |

## Complete list of individually audited declarations

The verifier also replays the modules containing the helper lemmas and checks the dependencies of the exported targets. A declaration can depend on other targets in this list. Counts refer to named checks and do not measure independent results or coverage of the printed pages.

| No. | Fully qualified name | Source |
| ---: | --- | --- |
| 1 | `Autarkies.Rows.maxDef_eq_card_sub_matchingNumber` | [Matching.lean · 67](autarkies/Autarkies/Matching.lean#L67) |
| 2 | `Autarkies.Rows.strict_satisfiable` | [Strict.lean · 338](autarkies/Autarkies/Strict.lean#L338) |
| 3 | `Autarkies.Rows.exists_pair_refinement` | [Strict.lean · 140](autarkies/Autarkies/Strict.lean#L140) |
| 4 | `Autarkies.Rows.exists_disagreeing_pairs` | [Strict.lean · 361](autarkies/Autarkies/Strict.lean#L361) |
| 5 | `Autarkies.tree_unique` | [Strict.lean · 279](autarkies/Autarkies/Strict.lean#L279) |
| 6 | `Autarkies.Rows.MinimalUnsat.balancedLean` | [LeanFamilies.lean · 55](autarkies/Autarkies/LeanFamilies.lean#L55) |
| 7 | `Autarkies.Rows.defi_eq_maxDef_of_balancedLean` | [LeanFamilies.lean · 80](autarkies/Autarkies/LeanFamilies.lean#L80) |
| 8 | `Autarkies.deletion_correct` | [Deletion.lean · 243](autarkies/Autarkies/Deletion.lean#L243) |
| 9 | `Autarkies.deletion_quasiMaximal` | [Deletion.lean · 288](autarkies/Autarkies/Deletion.lean#L288) |
| 10 | `Autarkies.deletion_calls_le` | [Deletion.lean · 354](autarkies/Autarkies/Deletion.lean#L354) |
| 11 | `Autarkies.lemma_3_1` | [Block.lean · 317](autarkies/Autarkies/Block.lean#L317) |
| 12 | `Autarkies.totalDegree_blockPoly` | [Random.lean · 33](autarkies/Autarkies/Random.lean#L33) |
| 13 | `Autarkies.schwartz_zippel_count` | [Random.lean · 43](autarkies/Autarkies/Random.lean#L43) |
| 14 | `Autarkies.block_random_error` | [Random.lean · 81](autarkies/Autarkies/Random.lean#L81) |
| 15 | `Autarkies.block_no_false_positive` | [Random.lean · 90](autarkies/Autarkies/Random.lean#L90) |
| 16 | `Autarkies.cubeSum_eq` | [CubeSum.lean · 114](autarkies/Autarkies/CubeSum.lean#L114) |
| 17 | `Autarkies.cubeSum_pinned` | [CubeSum.lean · 88](autarkies/Autarkies/CubeSum.lean#L88) |
| 18 | `Autarkies.atom_eq_det` | [Minors.lean · 210](autarkies/Autarkies/Minors.lean#L210) |
| 19 | `Autarkies.tAbsorb` | [Minors.lean · 156](autarkies/Autarkies/Minors.lean#L156) |
| 20 | `Autarkies.grouping_mem_atomSpan` | [Grouping.lean · 193](autarkies/Autarkies/Grouping.lean#L193) |
| 21 | `Autarkies.row_lift` | [LiftAlg.lean · 31](autarkies/Autarkies/LiftAlg.lean#L31) |
| 22 | `Autarkies.Block.Gc_eq_groupedCube` | [LiftMain.lean · 176](autarkies/Autarkies/LiftMain.lean#L176) |
| 23 | `Autarkies.Block.Gc_mem_Vspace` | [LiftMain.lean · 211](autarkies/Autarkies/LiftMain.lean#L211) |
| 24 | `Autarkies.Block.exists_Gc_ne_zero` | [Nonvanishing.lean · 53](autarkies/Autarkies/Nonvanishing.lean#L53) |
| 25 | `Autarkies.block_test_exact` | [BlockTest.lean · 54](autarkies/Autarkies/BlockTest.lean#L54) |
| 26 | `Autarkies.Block.card_testPoints` | [BlockTest.lean · 103](autarkies/Autarkies/BlockTest.lean#L103) |
| 27 | `Autarkies.BlockDecomp.assembly` | [Decomp.lean · 61](autarkies/Autarkies/Decomp.lean#L61) |
| 28 | `Autarkies.lemma_2_2` | [Merge.lean · 428](autarkies/Autarkies/Merge.lean#L428) |
| 29 | `Autarkies.block_test_faithful` | [TheoremA.lean · 44](autarkies/Autarkies/TheoremA.lean#L44) |
| 30 | `Autarkies.theoremA_decision` | [TheoremA.lean · 81](autarkies/Autarkies/TheoremA.lean#L81) |
| 31 | `Autarkies.theoremA_support` | [TheoremA.lean · 113](autarkies/Autarkies/TheoremA.lean#L113) |
| 32 | `Autarkies.delLoopI_congr` | [RandomRun.lean · 91](autarkies/Autarkies/RandomRun.lean#L91) |
| 33 | `Autarkies.card_deviate_mul_le` | [RandomRun.lean · 334](autarkies/Autarkies/RandomRun.lean#L334) |
| 34 | `Autarkies.trial_sound` | [Theorem43.lean · 38](autarkies/Autarkies/Theorem43.lean#L38) |
| 35 | `Autarkies.card_trial_fail` | [Theorem43.lean · 68](autarkies/Autarkies/Theorem43.lean#L68) |
| 36 | `Autarkies.card_call_err` | [Theorem43.lean · 130](autarkies/Autarkies/Theorem43.lean#L130) |
| 37 | `Autarkies.theorem_4_3` | [Theorem43.lean · 178](autarkies/Autarkies/Theorem43.lean#L178) |
| 38 | `Autarkies.theorem_4_3_eps` | [Theorem43.lean · 211](autarkies/Autarkies/Theorem43.lean#L211) |
| 39 | `Autarkies.formulaA` | [FormulaA.lean · 214](autarkies/Autarkies/FormulaA.lean#L214) |
| 40 | `Autarkies.Block.hweightAt_eq_scaled` | [PaperWeights.lean · 32](autarkies/Autarkies/PaperWeights.lean#L32) |
| 41 | `Autarkies.lemma_2_1` | [ForestSelection.lean · 78](autarkies/Autarkies/ForestSelection.lean#L78) |
| 42 | `Autarkies.corollary_4_2` | [Cor42.lean · 373](autarkies/Autarkies/Cor42.lean#L373) |
| 43 | `Autarkies.Rows.lemma_4_4` | [Lemma44.lean · 100](autarkies/Autarkies/Lemma44.lean#L100) |
| 44 | `Autarkies.Rows.extend_model` | [Lemma44.lean · 28](autarkies/Autarkies/Lemma44.lean#L28) |
| 45 | `Autarkies.Rows.IsQuasiMaximal.satisfiable_iff` | [Recognition.lean · 66](autarkies/Autarkies/Recognition.lean#L66) |
| 46 | `Autarkies.Rows.IsQuasiMaximal.balancedLean_iff` | [Recognition.lean · 82](autarkies/Autarkies/Recognition.lean#L82) |
| 47 | `Autarkies.Rows.IsQuasiMaximal.maxSupport` | [Recognition.lean · 100](autarkies/Autarkies/Recognition.lean#L100) |
| 48 | `Autarkies.Rows.theorem_4_5_from_qm` | [Recognition.lean · 160](autarkies/Autarkies/Recognition.lean#L160) |
| 49 | `Autarkies.Rows.satVia_correct` | [Reverse.lean · 131](autarkies/Autarkies/Reverse.lean#L131) |
| 50 | `Autarkies.Rows.satVia_correct_minimalUnsat` | [Reverse.lean · 171](autarkies/Autarkies/Reverse.lean#L171) |
| 51 | `Autarkies.Rows.satVia_correct_balancedLean` | [Reverse.lean · 179](autarkies/Autarkies/Reverse.lean#L179) |
| 52 | `Autarkies.Rows.IsMinMaximizer.maxDef_erase_lt` | [Reverse.lean · 81](autarkies/Autarkies/Reverse.lean#L81) |
| 53 | `Autarkies.Rows.trial_maxDef_le` | [SelfReduceMain.lean · 64](autarkies/Autarkies/SelfReduceMain.lean#L64) |
| 54 | `Autarkies.Rows.shorten_correct` | [SelfReduceMain.lean · 114](autarkies/Autarkies/SelfReduceMain.lean#L114) |
| 55 | `Autarkies.Rows.theorem_4_5_from_sat` | [SelfReduceMain.lean · 135](autarkies/Autarkies/SelfReduceMain.lean#L135) |
| 56 | `Autarkies.Rows.exists_quasiMaximal` | [Theorem45.lean · 37](autarkies/Autarkies/Theorem45.lean#L37) |
| 57 | `Autarkies.IdB.jacobi_charTwo` | [IdentityB.lean · 71](autarkies/Autarkies/IdentityB.lean#L71) |
| 58 | `Autarkies.IdB.identity_B` | [IdentityB.lean · 102](autarkies/Autarkies/IdentityB.lean#L102) |
| 59 | `Autarkies.not_lMatrix_iff` | [Cor42.lean · 297](autarkies/Autarkies/Cor42.lean#L297) |
| 60 | `Autarkies.exists_integer_witness` | [Cor42.lean · 177](autarkies/Autarkies/Cor42.lean#L177) |
| 61 | `Autarkies.kernel_of_no_matching` | [Cor42.lean · 328](autarkies/Autarkies/Cor42.lean#L328) |
| 62 | `Autarkies.signFamily_maxDef` | [Cor42.lean · 63](autarkies/Autarkies/Cor42.lean#L63) |
| 63 | `Hitting.jacobi` | [Minors.lean · 106](hitting/Hitting/Minors.lean#L106) |
| 64 | `Hitting.minor_add_diagonal` | [Minors.lean · 264](hitting/Hitting/Minors.lean#L264) |
| 65 | `Hitting.minor_shiftedInv_eq` | [Defs.lean · 152](hitting/Hitting/Defs.lean#L152) |
| 66 | `Hitting.minor_inv_at_eq` | [Defs.lean · 164](hitting/Hitting/Defs.lean#L164) |
| 67 | `Hitting.lemma_5_1` | [Lemma51.lean · 134](hitting/Hitting/Lemma51.lean#L134) |
| 68 | `Hitting.exists_faithful_in_extension` | [Lemma51.lean · 191](hitting/Hitting/Lemma51.lean#L191) |
| 69 | `Hitting.faithfulCenterExists` | [Lemma51.lean · 211](hitting/Hitting/Lemma51.lean#L211) |
| 70 | `Hitting.det_bordered_mem_Vspace` | [Laplace.lean · 134](hitting/Hitting/Laplace.lean#L134) |
| 71 | `Hitting.local_change` | [LocalCoords.lean · 44](hitting/Hitting/LocalCoords.lean#L44) |
| 72 | `Hitting.taylor_coeff` | [Multiaffine.lean · 187](hitting/Hitting/Multiaffine.lean#L187) |
| 73 | `Hitting.failed_test_support` | [Section51.lean · 38](hitting/Hitting/Section51.lean#L38) |
| 74 | `Hitting.one_mem_Vspace_of_failed_test` | [Section51.lean · 151](hitting/Hitting/Section51.lean#L151) |
| 75 | `Hitting.top_monomial_mem_Vspace` | [Section51.lean · 250](hitting/Hitting/Section51.lean#L250) |
| 76 | `Hitting.faithful_minor_zero` | [Lemma52.lean · 67](hitting/Hitting/Lemma52.lean#L67) |
| 77 | `Hitting.minor_shifted_inv_eq_zero_iff` | [Lemma52.lean · 125](hitting/Hitting/Lemma52.lean#L125) |
| 78 | `Hitting.lemma_5_2_general` | [Lemma52.lean · 241](hitting/Hitting/Lemma52.lean#L241) |
| 79 | `Hitting.lemma_5_2` | [Lemma52Eq1.lean · 77](hitting/Hitting/Lemma52Eq1.lean#L77) |
| 80 | `Hitting.lemma_5_2_restrict` | [Lemma52Eq1.lean · 90](hitting/Hitting/Lemma52Eq1.lean#L90) |
| 81 | `Hitting.eq_1` | [Lemma52Eq1.lean · 128](hitting/Hitting/Lemma52Eq1.lean#L128) |
| 82 | `Hitting.diag_update` | [Persistence.lean · 36](hitting/Hitting/Persistence.lean#L36) |
| 83 | `Hitting.single_update` | [Persistence.lean · 98](hitting/Hitting/Persistence.lean#L98) |
| 84 | `Hitting.persistence` | [Persistence.lean · 193](hitting/Hitting/Persistence.lean#L193) |
| 85 | `Hitting.persistence_ne` | [Persistence.lean · 201](hitting/Hitting/Persistence.lean#L201) |
| 86 | `Hitting.walk_expansion` | [Walk.lean · 97](hitting/Hitting/Walk.lean#L97) |
| 87 | `Hitting.walkSum_pair` | [Walk.lean · 42](hitting/Hitting/Walk.lean#L42) |
| 88 | `Hitting.faithful_zero_of_minors_ne_zero` | [Examples.lean · 28](hitting/Hitting/Examples.lean#L28) |
| 89 | `Hitting.t1t2_mem_Vspace` | [Examples.lean · 83](hitting/Hitting/Examples.lean#L83) |
| 90 | `Hitting.not_detectsAll_one_one` | [Examples.lean · 120](hitting/Hitting/Examples.lean#L120) |
| 91 | `Hitting.TheoremB_L_one_ge_two` | [Examples.lean · 145](hitting/Hitting/Examples.lean#L145) |
| 92 | `Hitting.not_faithful_example` | [Examples.lean · 152](hitting/Hitting/Examples.lean#L152) |
| 93 | `Hitting.gen_dual` | [Lemma53.lean · 57](hitting/Hitting/Lemma53.lean#L57) |
| 94 | `Hitting.gen_shift` | [Lemma53.lean · 75](hitting/Hitting/Lemma53.lean#L75) |
| 95 | `Hitting.gen_scale_row` | [Lemma53.lean · 112](hitting/Hitting/Lemma53.lean#L112) |
| 96 | `Hitting.gen_scale_col` | [Lemma53.lean · 151](hitting/Hitting/Lemma53.lean#L151) |
| 97 | `Hitting.tau_Zw` | [Lemma53Tau.lean · 66](hitting/Hitting/Lemma53Tau.lean#L66) |
| 98 | `Hitting.deriv_step` | [Lemma53Main.lean · 150](hitting/Hitting/Lemma53Main.lean#L150) |
| 99 | `Hitting.exists_not_mem_dirs` | [Lemma53Final.lean · 54](hitting/Hitting/Lemma53Final.lean#L54) |
| 100 | `Hitting.lemma_5_3` | [Lemma53Final.lean · 86](hitting/Hitting/Lemma53Final.lean#L86) |
| 101 | `Hitting.lemma_5_3_of_one_mem` | [Section5.lean · 26](hitting/Hitting/Section5.lean#L26) |
| 102 | `Hitting.section5_summary` | [Section5.lean · 36](hitting/Hitting/Section5.lean#L36) |
| 103 | `Hitting.ramsey` | [Ramsey.lean · 127](hitting/Hitting/Ramsey.lean#L127) |
| 104 | `Hitting.ramsey_multi` | [Ramsey.lean · 134](hitting/Hitting/Ramsey.lean#L134) |
| 105 | `Hitting.eventually_rank_eq` | [Ultra.lean · 150](hitting/Hitting/Ultra.lean#L150) |
| 106 | `Hitting.eval₂_upi_eq_zero_iff` | [Ultra.lean · 126](hitting/Hitting/Ultra.lean#L126) |
| 107 | `Hitting.aeval_updMat_eq_zero_iff` | [UpdateCoeff.lean · 173](hitting/Hitting/UpdateCoeff.lean#L173) |
| 108 | `Hitting.diag_update_emb` | [FinitePersist.lean · 33](hitting/Hitting/FinitePersist.lean#L33) |
| 109 | `Hitting.persistence_sub` | [FinitePersist.lean · 209](hitting/Hitting/FinitePersist.lean#L209) |
| 110 | `Hitting.model_of_homog` | [Prop61Model.lean · 165](hitting/Hitting/Prop61Model.lean#L165) |
| 111 | `Hitting.exists_model` | [Prop61.lean · 25](hitting/Hitting/Prop61.lean#L25) |
| 112 | `Hitting.proposition_6_1` | [Prop61.lean · 104](hitting/Hitting/Prop61.lean#L104) |
| 113 | `Hitting.testFails_of_not_detectsAll` | [Prop61.lean · 262](hitting/Hitting/Prop61.lean#L262) |
| 114 | `Hitting.proposition_6_1_of_not_detectsAll` | [Prop61.lean · 277](hitting/Hitting/Prop61.lean#L277) |
| 115 | `Hitting.GF16.mul_assoc'` | [GF16.lean · 69](hitting/Hitting/GF16.lean#L69) |
| 116 | `Hitting.minor_insert` | [LapMinor.lean · 21](hitting/Hitting/LapMinor.lean#L21) |
| 117 | `Hitting.minor_fin_eq_lapMinor` | [LapMinor.lean · 111](hitting/Hitting/LapMinor.lean#L111) |
| 118 | `Hitting.minors_DA_ne_zero` | [AppendixA.lean · 60](hitting/Hitting/AppendixA.lean#L60) |
| 119 | `Hitting.fA_mem` | [AppendixA.lean · 72](hitting/Hitting/AppendixA.lean#L72) |
| 120 | `Hitting.fAval_small` | [AppendixA.lean · 107](hitting/Hitting/AppendixA.lean#L107) |
| 121 | `Hitting.not_detectsAll_one_three` | [AppendixA.lean · 119](hitting/Hitting/AppendixA.lean#L119) |
| 122 | `Hitting.TheoremB_L_one_ge_four` | [AppendixA.lean · 133](hitting/Hitting/AppendixA.lean#L133) |
| 123 | `Hitting.minor_two_blocks` | [BlockMinor.lean · 72](hitting/Hitting/BlockMinor.lean#L72) |
| 124 | `Hitting.minor_eq_zero_of_filter_card_ne` | [BlockMinor.lean · 32](hitting/Hitting/BlockMinor.lean#L32) |
| 125 | `Hitting.minor_blocks` | [BlockMinor.lean · 143](hitting/Hitting/BlockMinor.lean#L143) |
| 126 | `Hitting.faithful_Dd` | [AppendixADirect.lean · 166](hitting/Hitting/AppendixADirect.lean#L166) |
| 127 | `Hitting.Fd_mem` | [AppendixALower.lean · 113](hitting/Hitting/AppendixALower.lean#L113) |
| 128 | `Hitting.Fd_vanishes` | [AppendixALower.lean · 134](hitting/Hitting/AppendixALower.lean#L134) |
| 129 | `Hitting.not_detectsAll_four_mul` | [AppendixALower.lean · 161](hitting/Hitting/AppendixALower.lean#L161) |
| 130 | `Hitting.TheoremB_L_ge_four_mul` | [AppendixALower.lean · 170](hitting/Hitting/AppendixALower.lean#L170) |
| 131 | `Hitting.theoremA1_necessity` | [AppendixALower.lean · 192](hitting/Hitting/AppendixALower.lean#L192) |
| 132 | `LeanCoresBridge.theoremB_iff` | [TheoremBBridge.lean · 126](TheoremBBridge.lean#L126) |
| 133 | `LeanCoresBridge.detection_iff_theoremB` | [TheoremBBridge.lean · 131](TheoremBBridge.lean#L131) |
| 134 | `LeanCoresBridge.detection_to_maximum_support` | [MaximumSupport.lean · 15](MaximumSupport.lean#L15) |
