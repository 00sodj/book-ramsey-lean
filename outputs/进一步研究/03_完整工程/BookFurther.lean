import BookRamsey
import BookTwins
import BookRanges
import BookTiles
import BookOrdinary
import BookGS
import BookBipartite
import BookMarked
import BookComplementary
import BookObstruction
import BookMore
import BookSaturation
import BookAdjacent
import BookGolay
import BookPropagation
import BookDoubling
import BookSymmetry
import BookHigher
import BookKiyasu
import BookFactorFive
import BookExtendedTiles
import BookDoubleField
import BookNine
import BookTenTiles
import BookNinePlus
import BookPrimeCycles
import BookTransitive
import BookRigidity
import BookBipOdd
import BookTileSeeds
import BookSmallRanges
import BookGraph405
import BookKiyasuSquares
import BookTernary
import BookEightResults
import BookAutomorphisms
import BookOrbitBounds
import BookPlaneSigns
import BookPlaneOrder
import BookTwistedLayers
import BookCentralizer
import BookNormal
import BookSeven
import BookQuartet
import BookSplitNorm
import BookSixth
import BookQuadruple
import BookPerfect
import BookQuasi
import BookPrimeCounting
import BookWalsh427
import BookShortOrbit
import BookPeriods
import BookVariance
import BookOffset
import BookTransitive261
import BookRows58
import BookAdjacentInterval
import BookCorner
import BookPolarity
import BookBip298
import BookPageParity
import BookFourPrime
import BookCutTrace
import BookDeleted
import BookTileDouble
import BookDoubleKiyasu
import BookRows78
import BookCyclicDouble
import BookRows94
import BookPageAction
import BookPageSolvable
import BookCyclic134
import BookRows134
import BookPageNormal
import BookPaleyRange
import BookPreserveBlue
import BookTripleLabels
import BookEvenBeyond
import BookQuarticPair
import BookPacked306
import BookPageMix
import BookPageCentre
import BookPageQuasi
import BookBipRange333
import BookOdd5545
import BookBipBorder
import BookPageSimple
import BookBipRange335
import BookBipRange377
import BookIncidences
import BookConferenceEdits
import BookConferenceCosts
import BookBipParity
import BookTrim
import BookCharDegree
import BookTrimMore
import BookWave71
import BookWaveLower
import BookBip302Data
import BookBip302Gram
import BookBip302
import BookDegree
import BookDistance
import BookWaveControl
import BookWaveSplit
import BookBipQuartic
import BookBipThirteen
import BookBipLabel
import BookBip386
import BookWaveRoots
import BookWaveMoments
import BookWaveSpecial
import BookBipSeventeen
import BookWaveFibre
import BookWaveProjection
import BookSymmetric652
import BookOrdinaryPairs
import BookWaveCases
import BookWaveHeavy
import BookWaveCut
import BookTransitive284
import BookBipGrid
import BookBip446
import BookBip452
import BookOrders
import BookBip472
import BookCommon
import BookGapRows78
import BookGapGrid78
import BookOrderSeeds
import BookPacketBoard
import BookBip490Data
import BookBip490
import BookBalanceWalk
import BookBalance
import BookPaired
import BookPairedField
import BookPairedOrders
import BookOrderRange
import BookBalanceTrace
import BookBalanceLimit
import BookMotion
import BookMotion254
import BookMotion284
import BookMotionOrders
import BookMotionSharp
import BookOpposite
import BookAdjacent64
import BookGap72

/-!
# Further results on books and complete bipartite targets

This supplement imports the original BookRamsey source. Compile the
modules in the supplied order using the pinned version of Lean and Mathlib. Each numeric
certificate is checked by the Lean kernel. No search procedure is trusted.

See the end of this file for the principal statements and their axioms.
The adjacent book cases have page gap one. The other off-diagonal
book cases have page gap two.
-/

/-! ## Theorem signatures and axioms -/

#check Book.triple_64
#check Book.value_62_64
#check Book.value_66_68
#check Book.value_68_70
#check Book.value_72_74
#check Book.value_74_76
#check Book.value_78_80
#check Book.value_90_92
#check Book.value_92_94
#check Book.gap_two_through_71
#check Book.gap_two_cases_81
#check Book.gap_two_odd_through_321
#check Book.simultaneous_81
#check Book.TwinQuartic.prime_powers
#check Book.TwinQuartic.both_orders
#check Book.TwinQuartic.from_amicable
#check Book.value_285_287
#check Book.value_389_391
#check Book.value_1565_1567
#check Book.tile_six_exact
#check Book.tile_six_joint_powers
#check Book.triple_76
#check Book.triple_377
#check Book.triple_816
#check Book.triple_3708
#check Book.triple_10116
#check Book.triple_34503
#check Book.KTwo.powers_thirty_one
#check Book.KTwo.value_57
#check Book.KTwo.value_64
#check Book.KTwo.value_114
#check Book.KTwo.lower_62
#check Book.PS.design
#check Book.KLift.ps_conference
#check Book.KTwo.endpoints_through_81
#check Book.KTwo.classified36
#check Book.KTwo.classified81
#check Book.KTwo.unresolved81
#check Book.Bip.golay_family
#check Book.Bip.odd_quarter
#check Book.Bip.skew_square
#check Book.Bip.value_162
#check Book.Bip.value_188
#check Book.Bip.value_196
#check Book.Bip.value_202
#check Book.Bip.value_204
#check Book.Bip.value_218
#check Book.Bip.value_226
#check Book.Bip.through_237
#check Book.Bip.odd_through_473
#check Book.PackedPair.exact_value
#check Book.value_110_112
#check Book.MarkedHadamard.exact_pair
#check Book.MarkedHadamard.exact_signed
#check Book.MarkedHadamard.from_square
#check Book.MarkedHadamard.paley_square
#check Book.MarkedHadamard.gram_exact
#check Book.MarkedHadamard.tile_iff
#check Book.value_573_575
#check Book.value_2045_2047
#check Book.value_3197_3199
#check Book.Complementary.rigidity
#check Book.Complementary.pair_bound
#check Book.Complementary.PairBounds.at64
#check Book.Complementary.PairBounds.at65
#check Book.Complementary.PairBounds.up_to_70
#check Book.SkewPair.restriction
#check Book.Bip.rectangle_bound
#check Book.Bip.nearly_constant
#check Book.SkewPair.impossible
#check Book.SkewPair.normal_form
#check Book.SkewPair.no_invariant
#check Book.SkewPair.no_218
#check Book.SkewPair.no_238
#check Book.MarkedHadamard.char_two
#check Book.MarkedHadamard.full_paley
#check Book.MarkedHadamard.FullOrder.hadamard_square
#check Book.MarkedHadamard.FullOrder.mul
#check Book.MarkedHadamard.FullOrder.pow
#check Book.MarkedHadamard.dyadic_paley
#check Book.value_413_415
#check Book.value_637_639
#check Book.value_669_671
#check Book.value_893_895
#check Book.value_1917_1919
#check Book.PackedPair.gap_value
#check Book.MarkedHadamard.FullOrder.four_only
#check Book.MarkedHadamard.not_full_324
#check Book.MarkedHadamard.no_tile_six
#check Book.MarkedHadamard.trace_square
#check Book.MarkedHadamard.trace_zero
#check Book.Saturation.of_tile
#check Book.Saturation.of_marked
#check Book.Saturation.cover_iff_marked
#check Book.Saturation.Cover.even_impossible
#check Book.Saturation.Cover.loose_count
#check Book.Saturation.Cover.unique
#check Book.MarkedHadamard.Case323.checked
#check Book.MarkedHadamard.tile_322
#check Book.MarkedHadamard.FullPropus.tiles
#check Book.MarkedHadamard.FullPropus.simultaneous
#check Book.value_80_81
#check Book.value_321_323
#check Book.both_81_323
#check Book.value_80_82
#check Book.value_116_118
#check Book.Bip.golay_hadamard
#check Book.Bip.golay_paley
#check Book.Bip.golay_plus_two
#check Book.Bip.golay_sequence
#check Book.Bip.value_604
#check Book.Bip.value_1504
#check Book.Bip.value_2886
#check Book.MarkedHadamard.Case483.checked
#check Book.MarkedHadamard.tile_482
#check Book.value_481_483
#check Book.MarkedHadamard.paley_tile
#check Book.MarkedHadamard.tile_498
#check Book.MarkedHadamard.conference_tile
#check Book.MarkedHadamard.conference_gap
#check Book.MarkedHadamard.free_square_full
#check Book.MarkedHadamard.free_square_paley
#check Book.MarkedHadamard.ConferenceOrder.iterate
#check Book.MarkedHadamard.ConferenceOrder.simultaneous
#check Book.MarkedHadamard.dyadic_odd_square
#check Book.simultaneous_113_451
#check Book.value_673_675
#check Book.value_897_899
#check Book.value_1153_1155
#check Book.Bip.double_conference
#check Book.Bip.double_conference_prime_power
#check Book.Bip.skew_powers
#check Book.Bip.twice_power_plus_two
#check Book.Bip.value_248
#check Book.Bip.value_276
#check Book.gap_two_odd_through_405
#check Book.MarkedHadamard.nonpower_family
#check Book.Bifold.window
#check Book.Bifold.refined
#check Book.Bifold.abelian
#check Book.Bifold.excluded
#check Book.Bifold.gap
#check Book.Bifold.interval
#check Book.Bifold.at_64
#check Book.Bifold.at_65
#check Book.BipGS.value
#check Book.Bip.value_260
#check Book.Bip.value_292
#check Book.Bip.through_297_except_238
#check Book.Bip.odd_through_593_except_475
#check Book.Kiyasu.hadamard
#check Book.Kiyasu.simultaneous
#check Book.Kiyasu.field_split
#check Book.Kiyasu.prime_power
#check Book.value_150_151
#check Book.value_601_603
#check Book.simultaneous_151_603
#check Book.BipMultiplier.lift
#check Book.Bip.five_core
#check Book.Bip.five_skew_paley
#check Book.Bip.value_356
#check Book.Bip.value_836
#check Book.Bip.value_996
#check Book.Bip.five_sequence
#check Book.Tile.four_joint
#check Book.joint124
#check Book.value_122_124
#check Book.larger_plane_prime_power
#check Book.tile_nine_joint_powers
#check Book.value_112954_112956
#check Book.Bip.value_112956
#check Book.KTwo.value_112956
#check Book.value_107282_107284
#check Book.Bip.value_107284
#check Book.value_322822_322824
#check Book.Bip.value_322824
#check Book.Kiyasu.Symmetric.prime_power
#check Book.Kiyasu.Symmetric.two_powers
#check Book.simultaneous_235_939
#check Book.simultaneous_243_971
#check Book.simultaneous_295_1179
#check Book.simultaneous_391_1563
#check Book.simultaneous_459_1835
#check Book.simultaneous_579_2315
#check Book.LatinNine.Data.lift
#check Book.LatinNine.checked
#check Book.LatinNine.skew
#check Book.KLift.nine
#check Book.Bip.nine_prime_power
#check Book.KTwo.nine_prime_power
#check Book.tile_weight16_residue
#check Book.tile_weight16_exact
#check Book.tile_weight16_prime_power
#check Book.tile_ten_joint_powers
#check Book.triple_438324
#check Book.value_438322_438324
#check Book.LatinNine.powers
#check Book.nine_powers_139
#check Book.LatinNine.sequence
#check Book.nine_9172
#check Book.nine_604
#check Book.nine_1252
#check Book.nine_1504
#check Book.nine_1900
#check Book.nine_2008
#check Book.nine_2044
#check Book.nine_2260
#check Book.nine_2440
#check Book.PrimeCycle.cancel
#check Book.PrimeCycle.mixed_equal
#check Book.VertexTransitive
#check Book.PrimeCycle.support_free
#check Book.PrimeCycle.coordinates
#check Book.PrimeCycle.internal_equal
#check Book.transitive_window
#check Book.transitive_254
#check Book.Puncture.boundary
#check Book.Puncture.rigidity
#check Book.Puncture.avoid_iff
#check Book.Puncture.even_switch
#check Book.Puncture.at_64
#check Book.BipCoupled.skew
#check Book.BipCoupled.symm
#check Book.BipCoupled.skew_conference
#check Book.Bip.doubled_hadamard
#check Book.Bip.doubled_paley
#check Book.Bip.six_prime_power
#check Book.Bip.value_475
#check Book.Bip.odd_through_593
#check Book.tile_improved_exact
#check Book.value_8992_8994
#check Book.value_13796_13798
#check Book.value_19624_19626
#check Book.value_14602_14604
#check Book.value_43006_43008
#check Book.triple_8994
#check Book.triple_19626
#check Book.triple_14604
#check Book.triple_43008
#check Book.Ridge405.conference
#check Book.Ridge405.order
#check Book.adjacent_of_conference
#check Book.Ridge405.order_exists
#check Book.value_202_203
#check Book.value_809_811
#check Book.value_405_406
#check Book.value_405_407
#check Book.KTwo.value_102
#check Book.Bip.value_102
#check Book.Bip.value_406
#check Book.Bip.value_812
#check Book.gap_two_odd_through_411
#check Book.Kiyasu.Symmetric.of_order
#check Book.Kiyasu.Symmetric.from_skew_square
#check Book.simultaneous_171_683
#check Book.simultaneous_451_1803
#check Book.simultaneous_3043_12171
#check Book.Kiyasu.Ternary.hadamard
#check Book.Kiyasu.Ternary.simultaneous
#check Book.Kiyasu.Ternary.Case73.checked
#check Book.simultaneous_73_291
#check Book.value_72_73
#check Book.value_289_291
#check Book.MarkedHadamard.ConferenceOrder.all_eight
#check Book.MarkedHadamard.ConferenceOrder.joint
#check Book.joint_811
#check Book.KTwo.value_811
#check Book.Bip.value_811
#check Book.simultaneous_811_3243
#check Book.value_810_811
#check Book.value_3241_3243
#check Book.ConfPrime.fixed_bound
#check Book.ConfPrime.free
#check Book.ConfPrime.power_square
#check Book.ConfPrime.order_square
#check Book.ConfPrime.excludes
#check Book.ConfPrime.intransitive
#check Book.KTwo.realizing
#check Book.KTwo.forced_of_asymmetry
#check Book.ConfPrime.cert145
#check Book.ConfPrime.cert205
#check Book.ConfPrime.cert221
#check Book.ConfPrime.cert265
#check Book.ConfPrime.cert305
#check Book.ConfPrime.cert949
#check Book.KTwo.transitive_37
#check Book.KTwo.transitive_52
#check Book.KTwo.transitive_56
#check Book.KTwo.transitive_67
#check Book.KTwo.transitive_77
#check Book.KTwo.transitive_238
#check Book.ConfPrime.periodic_fixed
#check Book.ConfPrime.free_motion
#check Book.ConfPrime.power_intransitive
#check Book.ConfPrime.order245
#check Book.KTwo.transitive_62
#check Book.ConfPrime.order261
#check Book.ConfPrime.stabilizer261
#check Book.KTwo.group_66
#check Book.KTwo.group_seven
#check Book.conference_five_fourth
#check Book.five_fourth_values
#check Book.joint_five_fourth
#check Book.Kiyasu.Pair.simultaneous
#check Book.Kiyasu.Ternary.Twisted.simultaneous
#check Book.Kiyasu.Ternary.Case65.checked
#check Book.simultaneous_65_259
#check Book.value_64_65
#check Book.value_257_259
#check Book.Kiyasu.Ternary.Case89.checked
#check Book.simultaneous_89_355
#check Book.value_88_89
#check Book.value_353_355
#check Book.ConfPrime.rectangle
#check Book.ConfPrime.fixed_strict
#check Book.ConfPrime.normalizer_pair
#check Book.ConfPrime.centralizer261
#check Book.ConfPrime.no_commuting_3_29
#check Book.ConfPrime.normalizer261
#check Book.OrbitLimit.same
#check Book.OrbitLimit.degree
#check Book.OrbitLimit.average
#check Book.OrbitLimit.distinguish
#check Book.ConfPrime.Acts.once
#check Book.ConfPrime.no_abelian_normal
#check Book.ConfPrime.not_solvable
#check Book.KTwo.solvable_66
#check Book.ConfPrime.Partition.square
#check Book.ConfPrime.Partition.energy
#check Book.ConfPrime.Seven.fixed
#check Book.ConfPrime.Seven.energy_obstruction
#check Book.ConfPrime.no_seven
#check Book.ConfPrime.normalizer_primes261
#check Book.Quartet.Data.orth
#check Book.Quartet.Data.frame
#check Book.Quartet.Data.exact_value
#check Book.Quartet.Case413.checked
#check Book.value_411_413
#check Book.gap_two_odd_through_425
#check Book.SplitNorm.project
#check Book.SplitNorm.Pair.complete
#check Book.SplitNorm.Pair.two_squares
#check Book.SplitNorm.two_squares
#check Book.Saturation.Regular.split
#check Book.Saturation.Regular.deficit
#check Book.Complementary.split_deviation
#check Book.Complementary.Opposite.two_squares
#check Book.Complementary.no_pair_64
#check Book.Kiyasu.Ternary.Case163.checked
#check Book.simultaneous_163_651
#check Book.value_162_163
#check Book.value_649_651
#check Book.Quartet.Data.goethals
#check Book.Quartet.Case413.square_values
#check Book.Propus.Case412.symmetric
#check Book.Bip.powers_412
#check Book.Bip.five_412
#check Book.KTwo.value_412
#check Book.KTwo.lower_413
#check Book.Bip.value_412
#check Book.Bip.value_413
#check Book.quartet_values
#check Book.Quartet.Case413.kiyasu
#check Book.simultaneous_823_3291
#check Book.Reflected.Kit.deficit
#check Book.Reflected.Kit.card_le
#check Book.Reflected.Kit.rigid
#check Book.PerfectSmall.not_two
#check Book.PerfectSmall.trivial_six
#check Book.PerfectSmall.no_pairs
#check Book.PerfectSmall.triples
#check Book.PerfectSmall.signs
#check Book.ConfPrime.Partition.cyclic
#check Book.ConfPrime.orbit_chart
#check Book.ConfPrime.LayerAction.partition
#check Book.ConfPrime.no_perfect_nine
#check Book.ConfPrime.normal_orbit_large
#check Book.ConfPrime.normal_layers
#check Book.ConfPrime.LayerAction.homogeneous
#check Book.ConfPrime.weighted_root
#check Book.ConfPrime.quotient261
#check Book.ConfPrime.quasiprimitive261
#check Book.KTwo.normal_66
#check Book.RootPos.nonneg
#check Book.FrequencyCount.B_add
#check Book.FrequencyCount.bound
#check Book.PrimePack.packing
#check Book.CentralShift.tau
#check Book.ConfPrime.normalize261
#check Book.value_425_427
#check Book.KTwo.value_427
#check Book.Bip.value_427
#check Book.joint_427
#check Book.joint_429
#check Book.value_427_429
#check Book.KTwo.value_429
#check Book.Bip.value_429
#check Book.gap_two_odd_through_469
#check Book.ShortOrbit.small
#check Book.ShortOrbit.shares
#check Book.ShortOrbit.eigen_ext
#check Book.ShortOrbit.two_rays
#check Book.ShortOrbit.two_image
#check Book.ShortOrbit.plane_commute
#check Book.ShortOrbit.quadratic_commute
#check Book.ShortOrbit.scalar_normal
#check Book.ShortOrbit.abelian_normal
#check Book.PrimeCycle.shift_coeff
#check Book.Period.spec_trace
#check Book.Period.char_turn
#check Book.Period.char_nonneg
#check Book.Period.difference
#check Book.Period.outside_nonneg
#check Book.Period.Simple.norm
#check Book.Period.Slice.mult_add
#check Book.Period.parseval
#check Book.Period.wave_distance
#check Book.Period.reduce29
#check Book.Period.Rotation.summed
#check Book.Period.Rotation.distance
#check Book.Period.Simple.variance
#check Book.Period.inverse_sum
#check Book.Period.NoPair.exclude
#check Book.Period.frequency_bound
#check Book.Double.Offset.realize
#check Book.Double.Offset.excess
#check Book.Double.Offset.necessary
#check Book.Double.cross_one
#check Book.value_59_60
#check Book.value_71_72
#check Book.value_85_86
#check Book.ConfPrime.simple261
#check Book.ConfPrime.plane_slice
#check Book.ConfPrime.numerator_square
#check Book.Frequency261.cannot_cycle
#check Book.Frequency261.Profile.four
#check Book.Frequency261.Profile.twice
#check Book.Frequency261.Profile.cost
#check Book.Frequency261.of_trace
#check Book.Frequency261.Profile.no_conjugate
#check Book.ConfPrime.plane_profile
#check Book.ConfPrime.exclude_simple261
#check Book.ConfPrime.intransitive261
#check Book.KTwo.transitive_66
#check Book.KTwo.transitive_seven
#check Book.Direct.verify
#check Book.Rows58.exact
#check Book.PackedPair.consecutive
#check Book.SmallAdjacent.at_1
#check Book.SmallAdjacent.at_2
#check Book.SmallAdjacent.at_4
#check Book.SmallAdjacent.at_56
#check Book.SmallAdjacent.at_61
#check Book.SmallAdjacent.at_62
#check Book.SmallAdjacent.at_63
#check Book.adjacent_through_63
#check Book.RowDefect.of_avoid
#check Book.RowDefect.regular
#check Book.Corner.SymmetricConference.involution
#check Book.Corner.SymmetricConference.norm
#check Book.Corner.energy
#check Book.Corner.trace_entry
#check Book.Corner.triangle
#check Book.Corner.shape
#check Book.Corner.cell_count
#check Book.Corner.no_four
#check Book.Corner.delete_four
#check Book.Corner.delete_three
#check Book.Corner.at_64
#check Book.Corner.graph_257
#check Book.EvenPolarity.force_sum
#check Book.EvenPolarity.matching
#check Book.EvenPolarity.polarity
#check Book.EvenPolarity.square
#check Book.EvenPolarity.Layers.necessary
#check Book.EvenPolarity.Layers.interval
#check Book.EvenPolarity.Layers.at_64
#check Book.EvenPolarity.Layers.no_avoid
#check Book.EvenPolarity.cut_balanced
#check Book.EvenPolarity.cut_layers
#check Book.EvenPolarity.regular_cut
#check Book.EvenPolarity.regular_cut_64
#check Book.BipPackets.count
#check Book.BipPackets.lift
#check Book.BipPackets.Eleven.count_src
#check Book.BipPackets.Eleven.count_dst
#check Book.BipPackets.Eleven.forward
#check Book.BipPackets.Eleven.reverse
#check Book.BipPackets.Eleven.hadamard
#check Book.Bip.eleven_power
#check Book.Bip.value_298
#check Book.Bip.through_301_except_238
#check Book.Bip.odd_through_603
#check Book.PageParity.bound
#check Book.PageParity.forces
#check Book.PageParity.paired
#check Book.PageParity.free_exchange
#check Book.PageParity.abelian
#check Book.PageParity.index_two
#check Book.PageParity.cyclic_half
#check Book.PageParity.four_prime
#check Book.PageParity.group_284
#check Book.EvenPolarity.cubic_obstruction
#check Book.EvenPolarity.impossible_matching
#check Book.EvenPolarity.Layers.no_bounds
#check Book.EvenPolarity.every_regular_cut
#check Book.Corner.gram_spread
#check Book.Corner.norm_floor
#check Book.Corner.distance_floor
#check Book.Corner.gram_row
#check Book.Corner.constraints
#check Book.Corner.separated
#check Book.Corner.size_divides
#check Book.Corner.impossible
#check Book.Corner.Threshold.cubic
#check Book.Corner.Threshold.k4
#check Book.Corner.Threshold.k8
#check Book.Corner.Threshold.k12
#check Book.Corner.Threshold.k16
#check Book.Corner.Threshold.k20
#check Book.Corner.Threshold.k24
#check Book.Corner.Range.threshold
#check Book.Corner.delete_matrix
#check Book.Corner.delete_graph
#check Book.Corner.cubic_graph
#check Book.Corner.matrices_64
#check Book.Corner.graphs_64
#check Book.EvenTileDouble.regular
#check Book.adjacent_double_of_tile
#check Book.Kiyasu.prime_power_double
#check Book.Kiyasu.amicable_double
#check Book.value_77_78
#check Book.value_129_130
#check Book.value_145_146
#check Book.value_161_162
#check Book.value_177_178
#check Book.value_301_302
#check Book.value_325_326
#check Book.Kiyasu.Symmetric.prime_power_double
#check Book.Kiyasu.Symmetric.doubled_order
#check Book.Kiyasu.Symmetric.doubled_fields
#check Book.Quartet.Case413.kiyasu_double
#check Book.value_341_342
#check Book.value_469_470
#check Book.value_485_486
#check Book.value_589_590
#check Book.value_781_782
#check Book.value_901_902
#check Book.value_917_918
#check Book.value_1157_1158
#check Book.value_1645_1646
#check Book.value_6085_6086
#check Book.Rows78.exact
#check Book.Kiyasu.Ternary.Cyc47.checked
#check Book.cyclic_seed_47
#check Book.value_93_94
#check Book.Rows94.exact
#check Book.PageParity.Four.regular_four
#check Book.PageParity.normal_prime_284
#check Book.PageParity.repeated_rectangle
#check Book.PageParity.sylow_size
#check Book.PageParity.even_sylows
#check Book.PageParity.necessary_284
#check Book.PageParity.Small.sixteen
#check Book.PageParity.Small.commutes
#check Book.PageParity.derived_284
#check Book.PageParity.solvable_284
#check Book.Kiyasu.Ternary.Cyc67.checked
#check Book.cyclic_seed_67
#check Book.value_133_134
#check Book.Rows134.exact
#check Book.PageParity.Halves.independent
#check Book.PageParity.Small.orbit_sizes
#check Book.PageParity.normal_size_284
#check Book.EvenTilePaley.triple
#check Book.EvenTilePaley.prime_power
#check Book.EvenTilePaley.odd_powers
#check Book.EvenTilePaley.unbounded
#check Book.EvenTilePaley.at_66
#check Book.EvenTilePaley.at_70
#check Book.EvenTilePaley.at_82
#check Book.EvenTilePaley.at_90
#check Book.EvenTilePaley.at_106
#check Book.EvenTilePaley.at_114
#check Book.EvenTilePaley.at_122
#check Book.EvenTilePaley.at_126
#check Book.EvenTilePaley.at_142
#check Book.EvenTilePaley.at_154
#check Book.EvenTilePaley.at_166
#check Book.EvenTilePaley.at_174
#check Book.EvenTilePaley.at_190
#check Book.EvenTileRange.through_198
#check Book.EvenTileRange.fifty
#check Book.EvenConference.Data.forced
#check Book.EvenConference.Data.residue
#check Book.EvenConference.preserve_blue
#check Book.EvenConference.preserve_paley
#check Book.EvenConference.at_68
#check Book.EvenConference.at_80
#check Book.BipPackets.Ternary.hadamard
#check Book.BipPackets.Ternary.paley_second
#check Book.BipPackets.Ternary.joint
#check Book.BipPackets.Ternary.value_34318
#check Book.Bip.LayerBound.Admissible.square_obstruction
#check Book.Bip.LayerBound.Admissible.at_238
#check Book.Bip.LayerBound.Admissible.at_302
#check Book.EvenTilePaley.restricted_family
#check Book.EvenTilePaley.restricted_unbounded
#check Book.EvenTileRange.at_206
#check Book.EvenTileRange.at_226
#check Book.EvenTileRange.at_254
#check Book.EvenTileRange.at_366
#check Book.EvenTileRange.through_414
#check Book.EvenTileRange.count
#check Book.EvenTileRange.all_covered
#check Book.Bip.FiveQuartic.paired
#check Book.Bip.FiveQuartic.exact
#check Book.Bip.five_quartic
#check Book.Bip.quartic_306
#check Book.Bip.value_306
#check Book.PageParity.Mix.projection_arithmetic
#check Book.PageParity.Mix.not_two_squares
#check Book.PageParity.Mix.concentration
#check Book.PageParity.Mix.no_mix
#check Book.PageParity.Small.mix_half
#check Book.PageParity.Mix.chart
#check Book.PageParity.normal_trivial_284
#check Book.PageParity.Mix.linear_bound
#check Book.PageParity.Mix.eig_square
#check Book.PageParity.Mix.half_impossible
#check Book.PageParity.Half.half_size
#check Book.PageParity.Half.panel
#check Book.PageParity.quasiprimitive_284
#check Book.Bip.through_333_except_238_302
#check Book.Bip.OddFactors.cyclic
#check Book.Bip.OddFactors.h92
#check Book.Bip.OddFactors.h156
#check Book.Bip.OddFactors.h172
#check Book.Bip.OddFactors.through
#check Book.Bip.odd_through_5545
#check Book.BipBorder.Seed.balanced
#check Book.BipBorder.Seed.witness
#check Book.BipBorder.field
#check Book.BipBorder.prime_power
#check Book.BipBorder.witness_238
#check Book.Bip.border_prime_power
#check Book.Bip.value_238
#check Book.KTwo.lower_238
#check Book.PageParity.contains_sylow_284
#check Book.PageParity.almost_simple_284
#check Book.Bip.through_301
#check Book.Bip.value_334
#check Book.Bip.through_333_except_302
#check Book.Bip.through_335_except_302
#check Book.Bip.border_366
#check Book.Bip.through_377_except_302
#check Book.BookPair.hand
#check Book.BookPair.sector_bound
#check Book.BookPair.degree_upper
#check Book.BookPair.degree_lower
#check Book.BookPair.sector_positive
#check Book.BookPair.two_agree
#check Book.BookPair.profile
#check Book.BookPair.gap
#check Book.BookPair.no_two_blocks
#check Book.BookPair.no_two_orbits
#check Book.EvenEdits.Avoid.quiet_clique
#check Book.EvenEdits.clique_sq
#check Book.EvenEdits.Avoid.quiet_bound
#check Book.EvenEdits.Avoid.basic
#check Book.EvenEdits.Budget.clear
#check Book.EvenEdits.edit_lower
#check Book.EvenEdits.Avoid.regular
#check Book.EvenEdits.at_68
#check Book.EvenEdits.at_80
#check Book.EvenEdits.lower_48
#check Book.EvenEdits.lower_52
#check Book.EvenEdits.lower_60
#check Book.EvenEdits.lower_64
#check Book.EvenEdits.lower_68
#check Book.EvenEdits.lower_76
#check Book.EvenEdits.lower_80
#check Book.EvenEdits.lower_84
#check Book.EvenEdits.lower_96
#check Book.EvenEdits.lower_100
#check Book.EvenEdits.lower_104
#check Book.EvenEdits.lower_116
#check Book.EvenEdits.lower_120
#check Book.EvenEdits.lower_144
#check Book.BipMultiplier.Parity.obstruction
#check Book.BipMultiplier.Parity.coupled
#check Book.BipMultiplier.Parity.multiplier
#check Book.BipMultiplier.Parity.at_238
#check Book.BipMultiplier.Parity.at_302
#check Book.FourDeleted.total
#check Book.FourDeleted.total_weighted
#check Book.FourDeleted.positive_energy
#check Book.FourDeleted.energy
#check Book.FourDeleted.some_hit
#check Book.FourDeleted.scarce
#check Book.FourDeleted.cut_upper
#check Book.FourDeleted.cut_lower
#check Book.FourDeleted.needed
#check Book.FourDeleted.large_loss
#check Book.FourDeleted.loss_obstruction
#check Book.FourDeleted.close
#check Book.FourDeleted.covered
#check Book.FourDeleted.no_tile
#check Book.FourDeleted.at_64
#check Book.FourDeleted.regular_64
#check Book.PageParity.Char.orthogonality
#check Book.PageParity.Char.phase
#check Book.PageParity.Char.integral
#check Book.PageParity.Char.generator_positive
#check Book.PageParity.Char.cyclic_bound
#check Book.PageParity.Char.degree
#check Book.PageParity.Char.gap
#check Book.FourDeleted.boundary_sq
#check Book.FourDeleted.outside_sq
#check Book.FourDeleted.outside_budget
#check Book.FourDeleted.general_lower
#check Book.FourDeleted.general
#check Book.FourDeleted.one_colour
#check Book.FourDeleted.labelled
#check Book.FourDeleted.impossible
#check Book.FourDeleted.cut_covered
#check Book.FourDeleted.cut_tile
#check Book.FourDeleted.trim_258
#check Book.FourDeleted.five_64
#check Book.PageParity.Char.power_substitution
#check Book.PageParity.Wave.twist
#check Book.PageParity.Wave.invert
#check Book.PageParity.Wave.product
#check Book.PageParity.Wave.few_values
#check Book.PageParity.Wave.short_unique
#check Book.PageParity.Wave.paired_sparse
#check Book.PageParity.Wave.unique
#check Book.PageParity.Wave.part_mem
#check Book.PageParity.Wave.eigen_of_unique
#check Book.PageParity.Wave.no_sparse
#check Book.PageParity.Wave.minimal
#check Book.PageParity.Wave.multiplier
#check Book.PageParity.Wave.spectrum_size
#check Book.PageParity.Wave.dimension
#check Book.Bip302.label_range
#check Book.Bip302.swapped
#check Book.Bip302.gramK
#check Book.Bip302.gramD
#check Book.Bip302.gramU
#check Book.Bip302.gramV
#check Book.Bip302.gramKD
#check Book.Bip302.gramUV
#check Book.Bip302.balK
#check Book.Bip302.balD
#check Book.Bip302.balU
#check Book.Bip302.balV
#check Book.Bip302.count
#check Book.Bip302.score
#check Book.Bip302.measured
#check Book.Bip302.small_bound
#check Book.Bip302.large_bound
#check Book.Bip302.reverse
#check Book.Bip302.full
#check Book.Bip302.balanced
#check Book.Bip302.good
#check Book.Bip.value_302
#check Book.Bip.through_377
#check Book.Degree.of_avoid
#check Book.Degree.diagonal
#check Book.Degree.upper_shift
#check Book.Degree.mass
#check Book.Degree.at_point
#check Book.Degree.lower
#check Book.Degree.longest
#check Book.Degree.shortest
#check Book.Degree.cubic_bound
#check Book.Degree.above
#check Book.Degree.below
#check Book.Degree.band
#check Book.Degree.degrees
#check Book.Degree.bounds_254
#check Book.Degree.bounds_284
#check Book.Degree.bounds_308
#check Book.Degree.abs_254
#check Book.Degree.abs_284
#check Book.Degree.abs_308
#check Book.Degree.directed
#check Book.Degree.distinguish
#check Book.Degree.moved
#check Book.Degree.sector_254
#check Book.Degree.motion_254
#check Book.Degree.sector_284
#check Book.Degree.motion_284
#check Book.Degree.sector_308
#check Book.Degree.motion_308
#check Book.PageParity.Wave.wheel
#check Book.PageParity.Wave.frame
#check Book.PageParity.Wave.control
#check Book.PageParity.Wave.even_turn
#check Book.PageParity.Wave.affine
#check Book.PageParity.Wave.leaf
#check Book.PageParity.Wave.central_size
#check Book.PageParity.Wave.normal_size
#check Book.PageParity.Wave.inversion
#check Book.PageParity.Wave.rotation
#check Book.PageParity.Wave.normal_options
#check Book.PageParity.Wave.reframe
#check Book.PageParity.Wave.dichotomy
#check Book.BipQuarticMultiplier.full
#check Book.BipQuarticMultiplier.paired
#check Book.BipQuarticMultiplier.balanced
#check Book.BipQuarticMultiplier.good
#check Book.BipQuarticMultiplier.lift
#check Book.BipQuarticMultiplier.prime_power
#check Book.BipQuarticMultiplier.Packed.gram
#check Book.BipQuarticMultiplier.Packed.check
#check Book.BipQuarticMultiplier.Thirteen.left
#check Book.BipQuarticMultiplier.Thirteen.right
#check Book.Bip.thirteen_quartic
#check Book.Bip.thirteen_skew
#check Book.Bip.thirteen_skew_paley
#check Book.Bip.thirteen_odd
#check Book.Bip.value_378
#check Book.Bip.value_382
#check Book.Bip.through_385
#check Book.BipLabel8.compare_labels
#check Book.BipLabel8.good
#check Book.BipLabel8.lift
#check Book.Bip386.mask
#check Book.Bip386.frame
#check Book.Bip386.exact
#check Book.Bip.value_386
#check Book.Bip.through_391
#check Book.PageParity.Wave.eigen_count
#check Book.PageParity.Wave.fixed_twist
#check Book.PageParity.Wave.expand_root
#check Book.PageParity.Wave.reaches_all
#check Book.PageParity.Wave.cut
#check Book.PageParity.Wave.second_moment
#check Book.PageParity.Wave.repeated
#check Book.PageParity.Wave.limits
#check Book.PageParity.Wave.data
#check Book.PageParity.Wave.flat_diagonal
#check Book.PageParity.Wave.entry_bound
#check Book.PageParity.Wave.force_one
#check Book.PageParity.Wave.trace_gram
#check Book.PageParity.Wave.full_root
#check Book.PageParity.Wave.special
#check Book.BipQuarticMultiplier.Seventeen.left
#check Book.BipQuarticMultiplier.Seventeen.columnData
#check Book.BipQuarticMultiplier.Seventeen.right
#check Book.Bip.seventeen_quartic
#check Book.Bip.seventeen_skew
#check Book.Bip.seventeen_skew_paley
#check Book.Bip.seventeen_odd
#check Book.Bip.value_392
#check Book.Bip.through_445
#check Book.PageParity.Wave.edge_equal
#check Book.PageParity.Wave.four_bound
#check Book.PageParity.Wave.size_cases
#check Book.PageParity.Wave.no_match
#check Book.PageParity.Wave.single_frequency
#check Book.PageParity.Wave.fibre_sum
#check Book.PageParity.Wave.Q_commutes
#check Book.PageParity.Wave.projection
#check Book.PageParity.Wave.uniform
#check Book.PageParity.Wave.special_weight
#check Book.PageParity.Wave.no_large
#check Book.Symmetric.change_index
#check Book.Symmetric.to_matrix
#check Book.Symmetric.construction652
#check Book.Symmetric.size652
#check Book.Symmetric.order_652
#check Book.KTwo.Offset.parity
#check Book.KTwo.Offset.saturation
#check Book.KTwo.Offset.impossible
#check Book.KTwo.Offset.odd_upper
#check Book.KTwo.Offset.adjacent_upper
#check Book.KTwo.Offset.witness
#check Book.KTwo.Offset.of_core
#check Book.KTwo.Offset.of_hadamard
#check Book.KTwo.Offset.value_163_164
#check Book.KTwo.Offset.joint_652
#check Book.PageParity.Wave.Check.checked
#check Book.PageParity.Wave.row_legal
#check Book.PageParity.Wave.no_seven
#check Book.PageParity.Wave.shapes
#check Book.PageParity.Wave.two_cases
#check Book.PageParity.Wave.ten_unique
#check Book.PageParity.Wave.Ten.half
#check Book.PageParity.Wave.heavy_bound
#check Book.PageParity.Wave.heavy_inside
#check Book.PageParity.Wave.together_iff
#check Book.PageParity.Wave.no_thin
#check Book.PageParity.Wave.no_minus_one
#check Book.PageParity.Wave.aggregate_proper
#check Book.PageParity.Wave.Ten.separate
#check Book.PageParity.multiplier_284
#check Book.PageParity.Wave.Ten.perm_support
#check Book.PageParity.Wave.column_perm
#check Book.PageParity.Wave.Ten.affine
#check Book.PageParity.Wave.no_five
#check Book.PageParity.vertex_transitive_284
#check Book.PageParity.transitive_284
#check Book.BipGrid.count
#check Book.BipGrid.block_products
#check Book.BipGrid.Checks.off
#check Book.BipGrid.Checks.witnessGrid
#check Book.BipGrid.Checks.book
#check Book.Bip446.verify
#check Book.Bip446.witness
#check Book.Bip446.books
#check Book.Bip.value_446
#check Book.KTwo.lower_446
#check Book.Bip452.verify
#check Book.Bip452.witness
#check Book.Bip452.books
#check Book.Bip.value_452
#check Book.KTwo.lower_452
#check Book.Bip.through_471
#check Book.KTwo.Offset.Order.of_matrix
#check Book.KTwo.Offset.Order.standard
#check Book.KTwo.Offset.Order.adjacent
#check Book.KTwo.Offset.Order.double
#check Book.KTwo.Offset.Order.pow_two
#check Book.KTwo.Offset.Order.family
#check Book.KTwo.Offset.Order.of_tile
#check Book.KTwo.Offset.Order.paley_first
#check Book.KTwo.Offset.Order.paley_second
#check Book.KTwo.Offset.Order.of_conference
#check Book.KTwo.Offset.Order.from_652
#check Book.BipSkew.fks
#check Book.Bip.fks_powers
#check Book.Bip.value_472
#check Book.Bip.through_489
#check Book.Common.Seed.hosts
#check Book.Common.Seed.books
#check Book.Common.Seed.joint
#check Book.Common.Seed.scale
#check Book.Common.Seed.square
#check Book.Common.Seed.four
#check Book.Common.Seed.four_pow
#check Book.Common.by_rows
#check Book.GapRows78.seed
#check Book.GapRows78.exact
#check Book.GapRows78.joint
#check Book.GapRows78.power
#check Book.GapRows78.gap_family
#check Book.gap_two_cases_83
#check Book.gap_two_73_83
#check Book.GapGrid.Checks.off
#check Book.GapGrid.Checks.witnessGrid
#check Book.GapGrid.Checks.book
#check Book.GapGrid78.verify
#check Book.GapGrid78.witness
#check Book.GapGrid78.books
#check Book.KTwo.Offset.Order.of_skew
#check Book.KTwo.Offset.Order.skew_paley
#check Book.KTwo.Offset.Order.seed_23
#check Book.KTwo.Offset.Order.seed_29
#check Book.KTwo.Offset.Order.seed_39
#check Book.KTwo.Offset.Order.seed_43
#check Book.KTwo.Offset.Order.seed_47
#check Book.KTwo.Offset.Order.seed_59
#check Book.KTwo.Offset.Order.seed_65
#check Book.KTwo.Offset.Order.seed_67
#check Book.KTwo.Offset.Order.seed_73
#check Book.KTwo.Offset.Order.seed_81
#check Book.KTwo.Offset.Order.seed_89
#check Book.KTwo.Offset.Order.seed_93
#check Book.KTwo.Offset.Order.seed_103
#check Book.KTwo.Offset.Order.seed_163
#check Book.BipPacketForm.formula
#check Book.BipPacketForm.products
#check Book.BipPacketForm.Table.Verified.balanced
#check Book.BipPacketForm.Table.Verified.gram
#check Book.BipPacketForm.Table.Verified.off
#check Book.BipPacketForm.Table.Verified.witnessGrid
#check Book.Bip490.masks
#check Book.Bip490.legal
#check Book.Bip490.entries
#check Book.Bip490.balance
#check Book.Bip490.joins
#check Book.Bip490.size
#check Book.Bip490.orthogonal
#check Book.Bip490.multiplicities
#check Book.Bip490.matched
#check Book.Bip490.bounds
#check Book.Bip490.verify
#check Book.Bip490.witness
#check Book.Bip.value_490
#check Book.KTwo.value_490
#check Book.Bip.through_537
#check Book.EvenBalance.Graph.square
#check Book.EvenBalance.Graph.third
#check Book.EvenBalance.Graph.fourth
#check Book.EvenBalance.trace_gap
#check Book.EvenBalance.small_trace
#check Book.EvenBalance.odd_denominator
#check Book.EvenBalance.tiny_kernel
#check Book.EvenBalance.kernel_bound
#check Book.EvenBalance.kernel_bound_matrix
#check Book.EvenBalance.Balanced.intertwine
#check Book.EvenBalance.Balanced.nullity
#check Book.EvenBalance.Balanced.rank_bounds
#check Book.EvenBalance.Balanced.rank_64
#check Book.Paired.Weight.blocks
#check Book.Paired.Weight.products
#check Book.Paired.Weight.lift
#check Book.Paired.Compatible.weight
#check Book.Paired.assembly_weight
#check Book.Paired.assembly_sign
#check Book.Paired.symmetric
#check Book.Paired.order
#check Book.Paired.Packed.outer
#check Book.Paired.Packed.compatible
#check Book.Paired.pairs
#check Book.Paired.conjugate
#check Book.Paired.moving
#check Book.Paired.stationary
#check Book.Paired.over_field
#check Book.Paired.prime_power
#check Book.Paired.Golay.Pair.orth
#check Book.Paired.Golay.Pair.input
#check Book.Paired.Golay.cyclic
#check Book.Paired.Case101.verified
#check Book.Paired.Case101.symmetric_order
#check Book.Paired.Case101.ordinary
#check Book.Paired.Case149.verified
#check Book.Paired.Case149.symmetric_order
#check Book.Paired.Case149.ordinary
#check Book.Paired.Case389.verified
#check Book.Paired.Case389.symmetric_order
#check Book.Paired.Case389.ordinary
#check Book.KTwo.Offset.Order.through_100
#check Book.KTwo.Offset.Order.from_102
#check Book.KTwo.Offset.Order.through_106
#check Book.KTwo.Offset.symmetric_106
#check Book.KTwo.Offset.through_100
#check Book.KTwo.Offset.dyadic_100
#check Book.KTwo.Offset.through_106
#check Book.KTwo.Offset.dyadic_106
#check Book.EvenBalance.Graph.odd_trace
#check Book.EvenBalance.Graph.paired_trace
#check Book.EvenBalance.char_parts
#check Book.EvenBalance.Factors.split_gap
#check Book.EvenBalance.Factors.lift_factor
#check Book.EvenBalance.Factors.quartic_moment
#check Book.EvenBalance.Factors.extract
#check Book.EvenBalance.Factors.restrict_residues
#check Book.EvenBalance.Factors.nullity_two
#check Book.EvenBalance.Factors.odd_determinant
#check Book.EvenBalance.Balanced.actual
#check Book.EvenBalance.Balanced.strict
#check Book.EvenBalance.Balanced.equality_factors
#check Book.EvenBalance.Balanced.rank_of_odd_det
#check Book.EvenBalance.Balanced.rank_64_of_odd_det
#check Book.Motion.divides
#check Book.Motion.blue_moves
#check Book.Motion.repeated
#check Book.Motion.budget
#check Book.Motion.orbit_cost
#check Book.Motion.pointwise
#check Book.Motion.overall
#check Book.Motion.plotkin
#check Book.Motion.code_dvd
#check Book.Motion.constraints
#check Book.Motion.no_eight_41
#check Book.Motion.half_lower
#check Book.Motion.possibilities_254
#check Book.Motion.possibilities_284
#check Book.Motion.count_bound
#check Book.Motion.short
#check Book.Motion.prime_size
#check Book.Motion.group_254
#check Book.Motion.group_284
#check Book.Motion.exclude_17_on_254
#check Book.Motion.exclude_19_on_284
#check Book.Motion.fixed_254
#check Book.Motion.fixed_284
#check Book.Endpoints.adjacent_bounds
#check Book.Endpoints.gap_bounds
#check Book.Endpoints.adjacent_cases
#check Book.Endpoints.gap_cases
#check Book.Endpoints.adjacent_iff
#check Book.Endpoints.gap_iff
#check Book.Opposite.fixed
#check Book.Opposite.saturated
#check Book.Opposite.commute
#check Book.Opposite.bound
#check Book.Opposite.choices_254
#check Book.value_63_64
#check Book.adjacent_through_67
#check Book.value_70_72
#check Book.gap_two_through_83

#print axioms Book.triple_64
#print axioms Book.value_62_64
#print axioms Book.value_66_68
#print axioms Book.value_68_70
#print axioms Book.value_72_74
#print axioms Book.value_74_76
#print axioms Book.value_78_80
#print axioms Book.value_90_92
#print axioms Book.value_92_94
#print axioms Book.gap_two_through_71
#print axioms Book.gap_two_cases_81
#print axioms Book.gap_two_odd_through_321
#print axioms Book.simultaneous_81
#print axioms Book.TwinQuartic.prime_powers
#print axioms Book.TwinQuartic.both_orders
#print axioms Book.TwinQuartic.from_amicable
#print axioms Book.value_285_287
#print axioms Book.value_389_391
#print axioms Book.value_1565_1567
#print axioms Book.tile_six_exact
#print axioms Book.tile_six_joint_powers
#print axioms Book.triple_76
#print axioms Book.triple_377
#print axioms Book.triple_816
#print axioms Book.triple_3708
#print axioms Book.triple_10116
#print axioms Book.triple_34503
#print axioms Book.KTwo.powers_thirty_one
#print axioms Book.KTwo.value_57
#print axioms Book.KTwo.value_64
#print axioms Book.KTwo.value_114
#print axioms Book.KTwo.lower_62
#print axioms Book.PS.design
#print axioms Book.KLift.ps_conference
#print axioms Book.KTwo.endpoints_through_81
#print axioms Book.KTwo.classified36
#print axioms Book.KTwo.classified81
#print axioms Book.KTwo.unresolved81
#print axioms Book.Bip.golay_family
#print axioms Book.Bip.odd_quarter
#print axioms Book.Bip.skew_square
#print axioms Book.Bip.value_162
#print axioms Book.Bip.value_188
#print axioms Book.Bip.value_196
#print axioms Book.Bip.value_202
#print axioms Book.Bip.value_204
#print axioms Book.Bip.value_218
#print axioms Book.Bip.value_226
#print axioms Book.Bip.through_237
#print axioms Book.Bip.odd_through_473
#print axioms Book.PackedPair.exact_value
#print axioms Book.value_110_112
#print axioms Book.MarkedHadamard.exact_pair
#print axioms Book.MarkedHadamard.exact_signed
#print axioms Book.MarkedHadamard.from_square
#print axioms Book.MarkedHadamard.paley_square
#print axioms Book.MarkedHadamard.gram_exact
#print axioms Book.MarkedHadamard.tile_iff
#print axioms Book.value_573_575
#print axioms Book.value_2045_2047
#print axioms Book.value_3197_3199
#print axioms Book.Complementary.rigidity
#print axioms Book.Complementary.pair_bound
#print axioms Book.Complementary.PairBounds.at64
#print axioms Book.Complementary.PairBounds.at65
#print axioms Book.Complementary.PairBounds.up_to_70
#print axioms Book.SkewPair.restriction
#print axioms Book.Bip.rectangle_bound
#print axioms Book.Bip.nearly_constant
#print axioms Book.SkewPair.impossible
#print axioms Book.SkewPair.normal_form
#print axioms Book.SkewPair.no_invariant
#print axioms Book.SkewPair.no_218
#print axioms Book.SkewPair.no_238
#print axioms Book.MarkedHadamard.char_two
#print axioms Book.MarkedHadamard.full_paley
#print axioms Book.MarkedHadamard.FullOrder.hadamard_square
#print axioms Book.MarkedHadamard.FullOrder.mul
#print axioms Book.MarkedHadamard.FullOrder.pow
#print axioms Book.MarkedHadamard.dyadic_paley
#print axioms Book.value_413_415
#print axioms Book.value_637_639
#print axioms Book.value_669_671
#print axioms Book.value_893_895
#print axioms Book.value_1917_1919
#print axioms Book.PackedPair.gap_value
#print axioms Book.MarkedHadamard.FullOrder.four_only
#print axioms Book.MarkedHadamard.not_full_324
#print axioms Book.MarkedHadamard.no_tile_six
#print axioms Book.MarkedHadamard.trace_square
#print axioms Book.MarkedHadamard.trace_zero
#print axioms Book.Saturation.of_tile
#print axioms Book.Saturation.of_marked
#print axioms Book.Saturation.cover_iff_marked
#print axioms Book.Saturation.Cover.even_impossible
#print axioms Book.Saturation.Cover.loose_count
#print axioms Book.Saturation.Cover.unique
#print axioms Book.MarkedHadamard.Case323.checked
#print axioms Book.MarkedHadamard.tile_322
#print axioms Book.MarkedHadamard.FullPropus.tiles
#print axioms Book.MarkedHadamard.FullPropus.simultaneous
#print axioms Book.value_80_81
#print axioms Book.value_321_323
#print axioms Book.both_81_323
#print axioms Book.value_80_82
#print axioms Book.value_116_118
#print axioms Book.Bip.golay_hadamard
#print axioms Book.Bip.golay_paley
#print axioms Book.Bip.golay_plus_two
#print axioms Book.Bip.golay_sequence
#print axioms Book.Bip.value_604
#print axioms Book.Bip.value_1504
#print axioms Book.Bip.value_2886
#print axioms Book.MarkedHadamard.Case483.checked
#print axioms Book.MarkedHadamard.tile_482
#print axioms Book.value_481_483
#print axioms Book.MarkedHadamard.paley_tile
#print axioms Book.MarkedHadamard.tile_498
#print axioms Book.MarkedHadamard.conference_tile
#print axioms Book.MarkedHadamard.conference_gap
#print axioms Book.MarkedHadamard.free_square_full
#print axioms Book.MarkedHadamard.free_square_paley
#print axioms Book.MarkedHadamard.ConferenceOrder.iterate
#print axioms Book.MarkedHadamard.ConferenceOrder.simultaneous
#print axioms Book.MarkedHadamard.dyadic_odd_square
#print axioms Book.simultaneous_113_451
#print axioms Book.value_673_675
#print axioms Book.value_897_899
#print axioms Book.value_1153_1155
#print axioms Book.Bip.double_conference
#print axioms Book.Bip.double_conference_prime_power
#print axioms Book.Bip.skew_powers
#print axioms Book.Bip.twice_power_plus_two
#print axioms Book.Bip.value_248
#print axioms Book.Bip.value_276
#print axioms Book.gap_two_odd_through_405
#print axioms Book.MarkedHadamard.nonpower_family
#print axioms Book.Bifold.window
#print axioms Book.Bifold.refined
#print axioms Book.Bifold.abelian
#print axioms Book.Bifold.excluded
#print axioms Book.Bifold.gap
#print axioms Book.Bifold.interval
#print axioms Book.Bifold.at_64
#print axioms Book.Bifold.at_65
#print axioms Book.BipGS.value
#print axioms Book.Bip.value_260
#print axioms Book.Bip.value_292
#print axioms Book.Bip.through_297_except_238
#print axioms Book.Bip.odd_through_593_except_475
#print axioms Book.Kiyasu.hadamard
#print axioms Book.Kiyasu.simultaneous
#print axioms Book.Kiyasu.field_split
#print axioms Book.Kiyasu.prime_power
#print axioms Book.value_150_151
#print axioms Book.value_601_603
#print axioms Book.simultaneous_151_603
#print axioms Book.BipMultiplier.lift
#print axioms Book.Bip.five_core
#print axioms Book.Bip.five_skew_paley
#print axioms Book.Bip.value_356
#print axioms Book.Bip.value_836
#print axioms Book.Bip.value_996
#print axioms Book.Bip.five_sequence
#print axioms Book.Tile.four_joint
#print axioms Book.joint124
#print axioms Book.value_122_124
#print axioms Book.larger_plane_prime_power
#print axioms Book.tile_nine_joint_powers
#print axioms Book.value_112954_112956
#print axioms Book.Bip.value_112956
#print axioms Book.KTwo.value_112956
#print axioms Book.value_107282_107284
#print axioms Book.Bip.value_107284
#print axioms Book.value_322822_322824
#print axioms Book.Bip.value_322824
#print axioms Book.Kiyasu.Symmetric.prime_power
#print axioms Book.Kiyasu.Symmetric.two_powers
#print axioms Book.simultaneous_235_939
#print axioms Book.simultaneous_243_971
#print axioms Book.simultaneous_295_1179
#print axioms Book.simultaneous_391_1563
#print axioms Book.simultaneous_459_1835
#print axioms Book.simultaneous_579_2315
#print axioms Book.LatinNine.Data.lift
#print axioms Book.LatinNine.checked
#print axioms Book.LatinNine.skew
#print axioms Book.KLift.nine
#print axioms Book.Bip.nine_prime_power
#print axioms Book.KTwo.nine_prime_power
#print axioms Book.tile_weight16_residue
#print axioms Book.tile_weight16_exact
#print axioms Book.tile_weight16_prime_power
#print axioms Book.tile_ten_joint_powers
#print axioms Book.triple_438324
#print axioms Book.value_438322_438324
#print axioms Book.LatinNine.powers
#print axioms Book.nine_powers_139
#print axioms Book.LatinNine.sequence
#print axioms Book.nine_9172
#print axioms Book.nine_604
#print axioms Book.nine_1252
#print axioms Book.nine_1504
#print axioms Book.nine_1900
#print axioms Book.nine_2008
#print axioms Book.nine_2044
#print axioms Book.nine_2260
#print axioms Book.nine_2440
#print axioms Book.PrimeCycle.cancel
#print axioms Book.PrimeCycle.mixed_equal
#print axioms Book.VertexTransitive
#print axioms Book.PrimeCycle.support_free
#print axioms Book.PrimeCycle.coordinates
#print axioms Book.PrimeCycle.internal_equal
#print axioms Book.transitive_window
#print axioms Book.transitive_254
#print axioms Book.Puncture.boundary
#print axioms Book.Puncture.rigidity
#print axioms Book.Puncture.avoid_iff
#print axioms Book.Puncture.even_switch
#print axioms Book.Puncture.at_64
#print axioms Book.BipCoupled.skew
#print axioms Book.BipCoupled.symm
#print axioms Book.BipCoupled.skew_conference
#print axioms Book.Bip.doubled_hadamard
#print axioms Book.Bip.doubled_paley
#print axioms Book.Bip.six_prime_power
#print axioms Book.Bip.value_475
#print axioms Book.Bip.odd_through_593
#print axioms Book.tile_improved_exact
#print axioms Book.value_8992_8994
#print axioms Book.value_13796_13798
#print axioms Book.value_19624_19626
#print axioms Book.value_14602_14604
#print axioms Book.value_43006_43008
#print axioms Book.triple_8994
#print axioms Book.triple_19626
#print axioms Book.triple_14604
#print axioms Book.triple_43008
#print axioms Book.Ridge405.conference
#print axioms Book.Ridge405.order
#print axioms Book.adjacent_of_conference
#print axioms Book.Ridge405.order_exists
#print axioms Book.value_202_203
#print axioms Book.value_809_811
#print axioms Book.value_405_406
#print axioms Book.value_405_407
#print axioms Book.KTwo.value_102
#print axioms Book.Bip.value_102
#print axioms Book.Bip.value_406
#print axioms Book.Bip.value_812
#print axioms Book.gap_two_odd_through_411
#print axioms Book.Kiyasu.Symmetric.of_order
#print axioms Book.Kiyasu.Symmetric.from_skew_square
#print axioms Book.simultaneous_171_683
#print axioms Book.simultaneous_451_1803
#print axioms Book.simultaneous_3043_12171
#print axioms Book.Kiyasu.Ternary.hadamard
#print axioms Book.Kiyasu.Ternary.simultaneous
#print axioms Book.Kiyasu.Ternary.Case73.checked
#print axioms Book.simultaneous_73_291
#print axioms Book.value_72_73
#print axioms Book.value_289_291
#print axioms Book.MarkedHadamard.ConferenceOrder.all_eight
#print axioms Book.MarkedHadamard.ConferenceOrder.joint
#print axioms Book.joint_811
#print axioms Book.KTwo.value_811
#print axioms Book.Bip.value_811
#print axioms Book.simultaneous_811_3243
#print axioms Book.value_810_811
#print axioms Book.value_3241_3243
#print axioms Book.ConfPrime.fixed_bound
#print axioms Book.ConfPrime.free
#print axioms Book.ConfPrime.power_square
#print axioms Book.ConfPrime.order_square
#print axioms Book.ConfPrime.excludes
#print axioms Book.ConfPrime.intransitive
#print axioms Book.KTwo.realizing
#print axioms Book.KTwo.forced_of_asymmetry
#print axioms Book.ConfPrime.cert145
#print axioms Book.ConfPrime.cert205
#print axioms Book.ConfPrime.cert221
#print axioms Book.ConfPrime.cert265
#print axioms Book.ConfPrime.cert305
#print axioms Book.ConfPrime.cert949
#print axioms Book.KTwo.transitive_37
#print axioms Book.KTwo.transitive_52
#print axioms Book.KTwo.transitive_56
#print axioms Book.KTwo.transitive_67
#print axioms Book.KTwo.transitive_77
#print axioms Book.KTwo.transitive_238
#print axioms Book.ConfPrime.periodic_fixed
#print axioms Book.ConfPrime.free_motion
#print axioms Book.ConfPrime.power_intransitive
#print axioms Book.ConfPrime.order245
#print axioms Book.KTwo.transitive_62
#print axioms Book.ConfPrime.order261
#print axioms Book.ConfPrime.stabilizer261
#print axioms Book.KTwo.group_66
#print axioms Book.KTwo.group_seven
#print axioms Book.conference_five_fourth
#print axioms Book.five_fourth_values
#print axioms Book.joint_five_fourth
#print axioms Book.Kiyasu.Pair.simultaneous
#print axioms Book.Kiyasu.Ternary.Twisted.simultaneous
#print axioms Book.Kiyasu.Ternary.Case65.checked
#print axioms Book.simultaneous_65_259
#print axioms Book.value_64_65
#print axioms Book.value_257_259
#print axioms Book.Kiyasu.Ternary.Case89.checked
#print axioms Book.simultaneous_89_355
#print axioms Book.value_88_89
#print axioms Book.value_353_355
#print axioms Book.ConfPrime.rectangle
#print axioms Book.ConfPrime.fixed_strict
#print axioms Book.ConfPrime.normalizer_pair
#print axioms Book.ConfPrime.centralizer261
#print axioms Book.ConfPrime.no_commuting_3_29
#print axioms Book.ConfPrime.normalizer261
#print axioms Book.OrbitLimit.same
#print axioms Book.OrbitLimit.degree
#print axioms Book.OrbitLimit.average
#print axioms Book.OrbitLimit.distinguish
#print axioms Book.ConfPrime.Acts.once
#print axioms Book.ConfPrime.no_abelian_normal
#print axioms Book.ConfPrime.not_solvable
#print axioms Book.KTwo.solvable_66
#print axioms Book.ConfPrime.Partition.square
#print axioms Book.ConfPrime.Partition.energy
#print axioms Book.ConfPrime.Seven.fixed
#print axioms Book.ConfPrime.Seven.energy_obstruction
#print axioms Book.ConfPrime.no_seven
#print axioms Book.ConfPrime.normalizer_primes261
#print axioms Book.Quartet.Data.orth
#print axioms Book.Quartet.Data.frame
#print axioms Book.Quartet.Data.exact_value
#print axioms Book.Quartet.Case413.checked
#print axioms Book.value_411_413
#print axioms Book.gap_two_odd_through_425
#print axioms Book.SplitNorm.project
#print axioms Book.SplitNorm.Pair.complete
#print axioms Book.SplitNorm.Pair.two_squares
#print axioms Book.SplitNorm.two_squares
#print axioms Book.Saturation.Regular.split
#print axioms Book.Saturation.Regular.deficit
#print axioms Book.Complementary.split_deviation
#print axioms Book.Complementary.Opposite.two_squares
#print axioms Book.Complementary.no_pair_64
#print axioms Book.Kiyasu.Ternary.Case163.checked
#print axioms Book.simultaneous_163_651
#print axioms Book.value_162_163
#print axioms Book.value_649_651
#print axioms Book.Quartet.Data.goethals
#print axioms Book.Quartet.Case413.square_values
#print axioms Book.Propus.Case412.symmetric
#print axioms Book.Bip.powers_412
#print axioms Book.Bip.five_412
#print axioms Book.KTwo.value_412
#print axioms Book.KTwo.lower_413
#print axioms Book.Bip.value_412
#print axioms Book.Bip.value_413
#print axioms Book.quartet_values
#print axioms Book.Quartet.Case413.kiyasu
#print axioms Book.simultaneous_823_3291
#print axioms Book.Reflected.Kit.deficit
#print axioms Book.Reflected.Kit.card_le
#print axioms Book.Reflected.Kit.rigid
#print axioms Book.PerfectSmall.not_two
#print axioms Book.PerfectSmall.trivial_six
#print axioms Book.PerfectSmall.no_pairs
#print axioms Book.PerfectSmall.triples
#print axioms Book.PerfectSmall.signs
#print axioms Book.ConfPrime.Partition.cyclic
#print axioms Book.ConfPrime.orbit_chart
#print axioms Book.ConfPrime.LayerAction.partition
#print axioms Book.ConfPrime.no_perfect_nine
#print axioms Book.ConfPrime.normal_orbit_large
#print axioms Book.ConfPrime.normal_layers
#print axioms Book.ConfPrime.LayerAction.homogeneous
#print axioms Book.ConfPrime.weighted_root
#print axioms Book.ConfPrime.quotient261
#print axioms Book.ConfPrime.quasiprimitive261
#print axioms Book.KTwo.normal_66
#print axioms Book.RootPos.nonneg
#print axioms Book.FrequencyCount.B_add
#print axioms Book.FrequencyCount.bound
#print axioms Book.PrimePack.packing
#print axioms Book.CentralShift.tau
#print axioms Book.ConfPrime.normalize261
#print axioms Book.value_425_427
#print axioms Book.KTwo.value_427
#print axioms Book.Bip.value_427
#print axioms Book.joint_427
#print axioms Book.joint_429
#print axioms Book.value_427_429
#print axioms Book.KTwo.value_429
#print axioms Book.Bip.value_429
#print axioms Book.gap_two_odd_through_469
#print axioms Book.ShortOrbit.small
#print axioms Book.ShortOrbit.shares
#print axioms Book.ShortOrbit.eigen_ext
#print axioms Book.ShortOrbit.two_rays
#print axioms Book.ShortOrbit.two_image
#print axioms Book.ShortOrbit.plane_commute
#print axioms Book.ShortOrbit.quadratic_commute
#print axioms Book.ShortOrbit.scalar_normal
#print axioms Book.ShortOrbit.abelian_normal
#print axioms Book.PrimeCycle.shift_coeff
#print axioms Book.Period.spec_trace
#print axioms Book.Period.char_turn
#print axioms Book.Period.char_nonneg
#print axioms Book.Period.difference
#print axioms Book.Period.outside_nonneg
#print axioms Book.Period.Simple.norm
#print axioms Book.Period.Slice.mult_add
#print axioms Book.Period.parseval
#print axioms Book.Period.wave_distance
#print axioms Book.Period.reduce29
#print axioms Book.Period.Rotation.summed
#print axioms Book.Period.Rotation.distance
#print axioms Book.Period.Simple.variance
#print axioms Book.Period.inverse_sum
#print axioms Book.Period.NoPair.exclude
#print axioms Book.Period.frequency_bound
#print axioms Book.Double.Offset.realize
#print axioms Book.Double.Offset.excess
#print axioms Book.Double.Offset.necessary
#print axioms Book.Double.cross_one
#print axioms Book.value_59_60
#print axioms Book.value_71_72
#print axioms Book.value_85_86
#print axioms Book.ConfPrime.simple261
#print axioms Book.ConfPrime.plane_slice
#print axioms Book.ConfPrime.numerator_square
#print axioms Book.Frequency261.cannot_cycle
#print axioms Book.Frequency261.Profile.four
#print axioms Book.Frequency261.Profile.twice
#print axioms Book.Frequency261.Profile.cost
#print axioms Book.Frequency261.of_trace
#print axioms Book.Frequency261.Profile.no_conjugate
#print axioms Book.ConfPrime.plane_profile
#print axioms Book.ConfPrime.exclude_simple261
#print axioms Book.ConfPrime.intransitive261
#print axioms Book.KTwo.transitive_66
#print axioms Book.KTwo.transitive_seven
#print axioms Book.Direct.verify
#print axioms Book.Rows58.exact
#print axioms Book.PackedPair.consecutive
#print axioms Book.SmallAdjacent.at_1
#print axioms Book.SmallAdjacent.at_2
#print axioms Book.SmallAdjacent.at_4
#print axioms Book.SmallAdjacent.at_56
#print axioms Book.SmallAdjacent.at_61
#print axioms Book.SmallAdjacent.at_62
#print axioms Book.SmallAdjacent.at_63
#print axioms Book.adjacent_through_63
#print axioms Book.RowDefect.of_avoid
#print axioms Book.RowDefect.regular
#print axioms Book.Corner.SymmetricConference.involution
#print axioms Book.Corner.SymmetricConference.norm
#print axioms Book.Corner.energy
#print axioms Book.Corner.trace_entry
#print axioms Book.Corner.triangle
#print axioms Book.Corner.shape
#print axioms Book.Corner.cell_count
#print axioms Book.Corner.no_four
#print axioms Book.Corner.delete_four
#print axioms Book.Corner.delete_three
#print axioms Book.Corner.at_64
#print axioms Book.Corner.graph_257
#print axioms Book.EvenPolarity.force_sum
#print axioms Book.EvenPolarity.matching
#print axioms Book.EvenPolarity.polarity
#print axioms Book.EvenPolarity.square
#print axioms Book.EvenPolarity.Layers.necessary
#print axioms Book.EvenPolarity.Layers.interval
#print axioms Book.EvenPolarity.Layers.at_64
#print axioms Book.EvenPolarity.Layers.no_avoid
#print axioms Book.EvenPolarity.cut_balanced
#print axioms Book.EvenPolarity.cut_layers
#print axioms Book.EvenPolarity.regular_cut
#print axioms Book.EvenPolarity.regular_cut_64
#print axioms Book.BipPackets.count
#print axioms Book.BipPackets.lift
#print axioms Book.BipPackets.Eleven.count_src
#print axioms Book.BipPackets.Eleven.count_dst
#print axioms Book.BipPackets.Eleven.forward
#print axioms Book.BipPackets.Eleven.reverse
#print axioms Book.BipPackets.Eleven.hadamard
#print axioms Book.Bip.eleven_power
#print axioms Book.Bip.value_298
#print axioms Book.Bip.through_301_except_238
#print axioms Book.Bip.odd_through_603
#print axioms Book.PageParity.bound
#print axioms Book.PageParity.forces
#print axioms Book.PageParity.paired
#print axioms Book.PageParity.free_exchange
#print axioms Book.PageParity.abelian
#print axioms Book.PageParity.index_two
#print axioms Book.PageParity.cyclic_half
#print axioms Book.PageParity.four_prime
#print axioms Book.PageParity.group_284
#print axioms Book.EvenPolarity.cubic_obstruction
#print axioms Book.EvenPolarity.impossible_matching
#print axioms Book.EvenPolarity.Layers.no_bounds
#print axioms Book.EvenPolarity.every_regular_cut
#print axioms Book.Corner.gram_spread
#print axioms Book.Corner.norm_floor
#print axioms Book.Corner.distance_floor
#print axioms Book.Corner.gram_row
#print axioms Book.Corner.constraints
#print axioms Book.Corner.separated
#print axioms Book.Corner.size_divides
#print axioms Book.Corner.impossible
#print axioms Book.Corner.Threshold.cubic
#print axioms Book.Corner.Threshold.k4
#print axioms Book.Corner.Threshold.k8
#print axioms Book.Corner.Threshold.k12
#print axioms Book.Corner.Threshold.k16
#print axioms Book.Corner.Threshold.k20
#print axioms Book.Corner.Threshold.k24
#print axioms Book.Corner.Range.threshold
#print axioms Book.Corner.delete_matrix
#print axioms Book.Corner.delete_graph
#print axioms Book.Corner.cubic_graph
#print axioms Book.Corner.matrices_64
#print axioms Book.Corner.graphs_64
#print axioms Book.EvenTileDouble.regular
#print axioms Book.adjacent_double_of_tile
#print axioms Book.Kiyasu.prime_power_double
#print axioms Book.Kiyasu.amicable_double
#print axioms Book.value_77_78
#print axioms Book.value_129_130
#print axioms Book.value_145_146
#print axioms Book.value_161_162
#print axioms Book.value_177_178
#print axioms Book.value_301_302
#print axioms Book.value_325_326
#print axioms Book.Kiyasu.Symmetric.prime_power_double
#print axioms Book.Kiyasu.Symmetric.doubled_order
#print axioms Book.Kiyasu.Symmetric.doubled_fields
#print axioms Book.Quartet.Case413.kiyasu_double
#print axioms Book.value_341_342
#print axioms Book.value_469_470
#print axioms Book.value_485_486
#print axioms Book.value_589_590
#print axioms Book.value_781_782
#print axioms Book.value_901_902
#print axioms Book.value_917_918
#print axioms Book.value_1157_1158
#print axioms Book.value_1645_1646
#print axioms Book.value_6085_6086
#print axioms Book.Rows78.exact
#print axioms Book.Kiyasu.Ternary.Cyc47.checked
#print axioms Book.cyclic_seed_47
#print axioms Book.value_93_94
#print axioms Book.Rows94.exact
#print axioms Book.PageParity.Four.regular_four
#print axioms Book.PageParity.normal_prime_284
#print axioms Book.PageParity.repeated_rectangle
#print axioms Book.PageParity.sylow_size
#print axioms Book.PageParity.even_sylows
#print axioms Book.PageParity.necessary_284
#print axioms Book.PageParity.Small.sixteen
#print axioms Book.PageParity.Small.commutes
#print axioms Book.PageParity.derived_284
#print axioms Book.PageParity.solvable_284
#print axioms Book.Kiyasu.Ternary.Cyc67.checked
#print axioms Book.cyclic_seed_67
#print axioms Book.value_133_134
#print axioms Book.Rows134.exact
#print axioms Book.PageParity.Halves.independent
#print axioms Book.PageParity.Small.orbit_sizes
#print axioms Book.PageParity.normal_size_284
#print axioms Book.EvenTilePaley.triple
#print axioms Book.EvenTilePaley.prime_power
#print axioms Book.EvenTilePaley.odd_powers
#print axioms Book.EvenTilePaley.unbounded
#print axioms Book.EvenTilePaley.at_66
#print axioms Book.EvenTilePaley.at_70
#print axioms Book.EvenTilePaley.at_82
#print axioms Book.EvenTilePaley.at_90
#print axioms Book.EvenTilePaley.at_106
#print axioms Book.EvenTilePaley.at_114
#print axioms Book.EvenTilePaley.at_122
#print axioms Book.EvenTilePaley.at_126
#print axioms Book.EvenTilePaley.at_142
#print axioms Book.EvenTilePaley.at_154
#print axioms Book.EvenTilePaley.at_166
#print axioms Book.EvenTilePaley.at_174
#print axioms Book.EvenTilePaley.at_190
#print axioms Book.EvenTileRange.through_198
#print axioms Book.EvenTileRange.fifty
#print axioms Book.EvenConference.Data.forced
#print axioms Book.EvenConference.Data.residue
#print axioms Book.EvenConference.preserve_blue
#print axioms Book.EvenConference.preserve_paley
#print axioms Book.EvenConference.at_68
#print axioms Book.EvenConference.at_80
#print axioms Book.BipPackets.Ternary.hadamard
#print axioms Book.BipPackets.Ternary.paley_second
#print axioms Book.BipPackets.Ternary.joint
#print axioms Book.BipPackets.Ternary.value_34318
#print axioms Book.Bip.LayerBound.Admissible.square_obstruction
#print axioms Book.Bip.LayerBound.Admissible.at_238
#print axioms Book.Bip.LayerBound.Admissible.at_302
#print axioms Book.EvenTilePaley.restricted_family
#print axioms Book.EvenTilePaley.restricted_unbounded
#print axioms Book.EvenTileRange.at_206
#print axioms Book.EvenTileRange.at_226
#print axioms Book.EvenTileRange.at_254
#print axioms Book.EvenTileRange.at_366
#print axioms Book.EvenTileRange.through_414
#print axioms Book.EvenTileRange.count
#print axioms Book.EvenTileRange.all_covered
#print axioms Book.Bip.FiveQuartic.paired
#print axioms Book.Bip.FiveQuartic.exact
#print axioms Book.Bip.five_quartic
#print axioms Book.Bip.quartic_306
#print axioms Book.Bip.value_306
#print axioms Book.PageParity.Mix.projection_arithmetic
#print axioms Book.PageParity.Mix.not_two_squares
#print axioms Book.PageParity.Mix.concentration
#print axioms Book.PageParity.Mix.no_mix
#print axioms Book.PageParity.Small.mix_half
#print axioms Book.PageParity.Mix.chart
#print axioms Book.PageParity.normal_trivial_284
#print axioms Book.PageParity.Mix.linear_bound
#print axioms Book.PageParity.Mix.eig_square
#print axioms Book.PageParity.Mix.half_impossible
#print axioms Book.PageParity.Half.half_size
#print axioms Book.PageParity.Half.panel
#print axioms Book.PageParity.quasiprimitive_284
#print axioms Book.Bip.through_333_except_238_302
#print axioms Book.Bip.OddFactors.cyclic
#print axioms Book.Bip.OddFactors.h92
#print axioms Book.Bip.OddFactors.h156
#print axioms Book.Bip.OddFactors.h172
#print axioms Book.Bip.OddFactors.through
#print axioms Book.Bip.odd_through_5545
#print axioms Book.BipBorder.Seed.balanced
#print axioms Book.BipBorder.Seed.witness
#print axioms Book.BipBorder.field
#print axioms Book.BipBorder.prime_power
#print axioms Book.BipBorder.witness_238
#print axioms Book.Bip.border_prime_power
#print axioms Book.Bip.value_238
#print axioms Book.KTwo.lower_238
#print axioms Book.PageParity.contains_sylow_284
#print axioms Book.PageParity.almost_simple_284
#print axioms Book.Bip.through_301
#print axioms Book.Bip.value_334
#print axioms Book.Bip.through_333_except_302
#print axioms Book.Bip.through_335_except_302
#print axioms Book.Bip.border_366
#print axioms Book.Bip.through_377_except_302
#print axioms Book.BookPair.hand
#print axioms Book.BookPair.sector_bound
#print axioms Book.BookPair.degree_upper
#print axioms Book.BookPair.degree_lower
#print axioms Book.BookPair.sector_positive
#print axioms Book.BookPair.two_agree
#print axioms Book.BookPair.profile
#print axioms Book.BookPair.gap
#print axioms Book.BookPair.no_two_blocks
#print axioms Book.BookPair.no_two_orbits
#print axioms Book.EvenEdits.Avoid.quiet_clique
#print axioms Book.EvenEdits.clique_sq
#print axioms Book.EvenEdits.Avoid.quiet_bound
#print axioms Book.EvenEdits.Avoid.basic
#print axioms Book.EvenEdits.Budget.clear
#print axioms Book.EvenEdits.edit_lower
#print axioms Book.EvenEdits.Avoid.regular
#print axioms Book.EvenEdits.at_68
#print axioms Book.EvenEdits.at_80
#print axioms Book.EvenEdits.lower_48
#print axioms Book.EvenEdits.lower_52
#print axioms Book.EvenEdits.lower_60
#print axioms Book.EvenEdits.lower_64
#print axioms Book.EvenEdits.lower_68
#print axioms Book.EvenEdits.lower_76
#print axioms Book.EvenEdits.lower_80
#print axioms Book.EvenEdits.lower_84
#print axioms Book.EvenEdits.lower_96
#print axioms Book.EvenEdits.lower_100
#print axioms Book.EvenEdits.lower_104
#print axioms Book.EvenEdits.lower_116
#print axioms Book.EvenEdits.lower_120
#print axioms Book.EvenEdits.lower_144
#print axioms Book.BipMultiplier.Parity.obstruction
#print axioms Book.BipMultiplier.Parity.coupled
#print axioms Book.BipMultiplier.Parity.multiplier
#print axioms Book.BipMultiplier.Parity.at_238
#print axioms Book.BipMultiplier.Parity.at_302
#print axioms Book.FourDeleted.total
#print axioms Book.FourDeleted.total_weighted
#print axioms Book.FourDeleted.positive_energy
#print axioms Book.FourDeleted.energy
#print axioms Book.FourDeleted.some_hit
#print axioms Book.FourDeleted.scarce
#print axioms Book.FourDeleted.cut_upper
#print axioms Book.FourDeleted.cut_lower
#print axioms Book.FourDeleted.needed
#print axioms Book.FourDeleted.large_loss
#print axioms Book.FourDeleted.loss_obstruction
#print axioms Book.FourDeleted.close
#print axioms Book.FourDeleted.covered
#print axioms Book.FourDeleted.no_tile
#print axioms Book.FourDeleted.at_64
#print axioms Book.FourDeleted.regular_64
#print axioms Book.PageParity.Char.orthogonality
#print axioms Book.PageParity.Char.phase
#print axioms Book.PageParity.Char.integral
#print axioms Book.PageParity.Char.generator_positive
#print axioms Book.PageParity.Char.cyclic_bound
#print axioms Book.PageParity.Char.degree
#print axioms Book.PageParity.Char.gap
#print axioms Book.FourDeleted.boundary_sq
#print axioms Book.FourDeleted.outside_sq
#print axioms Book.FourDeleted.outside_budget
#print axioms Book.FourDeleted.general_lower
#print axioms Book.FourDeleted.general
#print axioms Book.FourDeleted.one_colour
#print axioms Book.FourDeleted.labelled
#print axioms Book.FourDeleted.impossible
#print axioms Book.FourDeleted.cut_covered
#print axioms Book.FourDeleted.cut_tile
#print axioms Book.FourDeleted.trim_258
#print axioms Book.FourDeleted.five_64
#print axioms Book.PageParity.Char.power_substitution
#print axioms Book.PageParity.Wave.twist
#print axioms Book.PageParity.Wave.invert
#print axioms Book.PageParity.Wave.product
#print axioms Book.PageParity.Wave.few_values
#print axioms Book.PageParity.Wave.short_unique
#print axioms Book.PageParity.Wave.paired_sparse
#print axioms Book.PageParity.Wave.unique
#print axioms Book.PageParity.Wave.part_mem
#print axioms Book.PageParity.Wave.eigen_of_unique
#print axioms Book.PageParity.Wave.no_sparse
#print axioms Book.PageParity.Wave.minimal
#print axioms Book.PageParity.Wave.multiplier
#print axioms Book.PageParity.Wave.spectrum_size
#print axioms Book.PageParity.Wave.dimension
#print axioms Book.Bip302.label_range
#print axioms Book.Bip302.swapped
#print axioms Book.Bip302.gramK
#print axioms Book.Bip302.gramD
#print axioms Book.Bip302.gramU
#print axioms Book.Bip302.gramV
#print axioms Book.Bip302.gramKD
#print axioms Book.Bip302.gramUV
#print axioms Book.Bip302.balK
#print axioms Book.Bip302.balD
#print axioms Book.Bip302.balU
#print axioms Book.Bip302.balV
#print axioms Book.Bip302.count
#print axioms Book.Bip302.score
#print axioms Book.Bip302.measured
#print axioms Book.Bip302.small_bound
#print axioms Book.Bip302.large_bound
#print axioms Book.Bip302.reverse
#print axioms Book.Bip302.full
#print axioms Book.Bip302.balanced
#print axioms Book.Bip302.good
#print axioms Book.Bip.value_302
#print axioms Book.Bip.through_377
#print axioms Book.Degree.of_avoid
#print axioms Book.Degree.diagonal
#print axioms Book.Degree.upper_shift
#print axioms Book.Degree.mass
#print axioms Book.Degree.at_point
#print axioms Book.Degree.lower
#print axioms Book.Degree.longest
#print axioms Book.Degree.shortest
#print axioms Book.Degree.cubic_bound
#print axioms Book.Degree.above
#print axioms Book.Degree.below
#print axioms Book.Degree.band
#print axioms Book.Degree.degrees
#print axioms Book.Degree.bounds_254
#print axioms Book.Degree.bounds_284
#print axioms Book.Degree.bounds_308
#print axioms Book.Degree.abs_254
#print axioms Book.Degree.abs_284
#print axioms Book.Degree.abs_308
#print axioms Book.Degree.directed
#print axioms Book.Degree.distinguish
#print axioms Book.Degree.moved
#print axioms Book.Degree.sector_254
#print axioms Book.Degree.motion_254
#print axioms Book.Degree.sector_284
#print axioms Book.Degree.motion_284
#print axioms Book.Degree.sector_308
#print axioms Book.Degree.motion_308
#print axioms Book.PageParity.Wave.wheel
#print axioms Book.PageParity.Wave.frame
#print axioms Book.PageParity.Wave.control
#print axioms Book.PageParity.Wave.even_turn
#print axioms Book.PageParity.Wave.affine
#print axioms Book.PageParity.Wave.leaf
#print axioms Book.PageParity.Wave.central_size
#print axioms Book.PageParity.Wave.normal_size
#print axioms Book.PageParity.Wave.inversion
#print axioms Book.PageParity.Wave.rotation
#print axioms Book.PageParity.Wave.normal_options
#print axioms Book.PageParity.Wave.reframe
#print axioms Book.PageParity.Wave.dichotomy
#print axioms Book.BipQuarticMultiplier.full
#print axioms Book.BipQuarticMultiplier.paired
#print axioms Book.BipQuarticMultiplier.balanced
#print axioms Book.BipQuarticMultiplier.good
#print axioms Book.BipQuarticMultiplier.lift
#print axioms Book.BipQuarticMultiplier.prime_power
#print axioms Book.BipQuarticMultiplier.Packed.gram
#print axioms Book.BipQuarticMultiplier.Packed.check
#print axioms Book.BipQuarticMultiplier.Thirteen.left
#print axioms Book.BipQuarticMultiplier.Thirteen.right
#print axioms Book.Bip.thirteen_quartic
#print axioms Book.Bip.thirteen_skew
#print axioms Book.Bip.thirteen_skew_paley
#print axioms Book.Bip.thirteen_odd
#print axioms Book.Bip.value_378
#print axioms Book.Bip.value_382
#print axioms Book.Bip.through_385
#print axioms Book.BipLabel8.compare_labels
#print axioms Book.BipLabel8.good
#print axioms Book.BipLabel8.lift
#print axioms Book.Bip386.mask
#print axioms Book.Bip386.frame
#print axioms Book.Bip386.exact
#print axioms Book.Bip.value_386
#print axioms Book.Bip.through_391
#print axioms Book.PageParity.Wave.eigen_count
#print axioms Book.PageParity.Wave.fixed_twist
#print axioms Book.PageParity.Wave.expand_root
#print axioms Book.PageParity.Wave.reaches_all
#print axioms Book.PageParity.Wave.cut
#print axioms Book.PageParity.Wave.second_moment
#print axioms Book.PageParity.Wave.repeated
#print axioms Book.PageParity.Wave.limits
#print axioms Book.PageParity.Wave.data
#print axioms Book.PageParity.Wave.flat_diagonal
#print axioms Book.PageParity.Wave.entry_bound
#print axioms Book.PageParity.Wave.force_one
#print axioms Book.PageParity.Wave.trace_gram
#print axioms Book.PageParity.Wave.full_root
#print axioms Book.PageParity.Wave.special
#print axioms Book.BipQuarticMultiplier.Seventeen.left
#print axioms Book.BipQuarticMultiplier.Seventeen.columnData
#print axioms Book.BipQuarticMultiplier.Seventeen.right
#print axioms Book.Bip.seventeen_quartic
#print axioms Book.Bip.seventeen_skew
#print axioms Book.Bip.seventeen_skew_paley
#print axioms Book.Bip.seventeen_odd
#print axioms Book.Bip.value_392
#print axioms Book.Bip.through_445
#print axioms Book.PageParity.Wave.edge_equal
#print axioms Book.PageParity.Wave.four_bound
#print axioms Book.PageParity.Wave.size_cases
#print axioms Book.PageParity.Wave.no_match
#print axioms Book.PageParity.Wave.single_frequency
#print axioms Book.PageParity.Wave.fibre_sum
#print axioms Book.PageParity.Wave.Q_commutes
#print axioms Book.PageParity.Wave.projection
#print axioms Book.PageParity.Wave.uniform
#print axioms Book.PageParity.Wave.special_weight
#print axioms Book.PageParity.Wave.no_large
#print axioms Book.Symmetric.change_index
#print axioms Book.Symmetric.to_matrix
#print axioms Book.Symmetric.construction652
#print axioms Book.Symmetric.size652
#print axioms Book.Symmetric.order_652
#print axioms Book.KTwo.Offset.parity
#print axioms Book.KTwo.Offset.saturation
#print axioms Book.KTwo.Offset.impossible
#print axioms Book.KTwo.Offset.odd_upper
#print axioms Book.KTwo.Offset.adjacent_upper
#print axioms Book.KTwo.Offset.witness
#print axioms Book.KTwo.Offset.of_core
#print axioms Book.KTwo.Offset.of_hadamard
#print axioms Book.KTwo.Offset.value_163_164
#print axioms Book.KTwo.Offset.joint_652
#print axioms Book.PageParity.Wave.Check.checked
#print axioms Book.PageParity.Wave.row_legal
#print axioms Book.PageParity.Wave.no_seven
#print axioms Book.PageParity.Wave.shapes
#print axioms Book.PageParity.Wave.two_cases
#print axioms Book.PageParity.Wave.ten_unique
#print axioms Book.PageParity.Wave.Ten.half
#print axioms Book.PageParity.Wave.heavy_bound
#print axioms Book.PageParity.Wave.heavy_inside
#print axioms Book.PageParity.Wave.together_iff
#print axioms Book.PageParity.Wave.no_thin
#print axioms Book.PageParity.Wave.no_minus_one
#print axioms Book.PageParity.Wave.aggregate_proper
#print axioms Book.PageParity.Wave.Ten.separate
#print axioms Book.PageParity.multiplier_284
#print axioms Book.PageParity.Wave.Ten.perm_support
#print axioms Book.PageParity.Wave.column_perm
#print axioms Book.PageParity.Wave.Ten.affine
#print axioms Book.PageParity.Wave.no_five
#print axioms Book.PageParity.vertex_transitive_284
#print axioms Book.PageParity.transitive_284
#print axioms Book.BipGrid.count
#print axioms Book.BipGrid.block_products
#print axioms Book.BipGrid.Checks.off
#print axioms Book.BipGrid.Checks.witnessGrid
#print axioms Book.BipGrid.Checks.book
#print axioms Book.Bip446.verify
#print axioms Book.Bip446.witness
#print axioms Book.Bip446.books
#print axioms Book.Bip.value_446
#print axioms Book.KTwo.lower_446
#print axioms Book.Bip452.verify
#print axioms Book.Bip452.witness
#print axioms Book.Bip452.books
#print axioms Book.Bip.value_452
#print axioms Book.KTwo.lower_452
#print axioms Book.Bip.through_471
#print axioms Book.KTwo.Offset.Order.of_matrix
#print axioms Book.KTwo.Offset.Order.standard
#print axioms Book.KTwo.Offset.Order.adjacent
#print axioms Book.KTwo.Offset.Order.double
#print axioms Book.KTwo.Offset.Order.pow_two
#print axioms Book.KTwo.Offset.Order.family
#print axioms Book.KTwo.Offset.Order.of_tile
#print axioms Book.KTwo.Offset.Order.paley_first
#print axioms Book.KTwo.Offset.Order.paley_second
#print axioms Book.KTwo.Offset.Order.of_conference
#print axioms Book.KTwo.Offset.Order.from_652
#print axioms Book.BipSkew.fks
#print axioms Book.Bip.fks_powers
#print axioms Book.Bip.value_472
#print axioms Book.Bip.through_489
#print axioms Book.Common.Seed.hosts
#print axioms Book.Common.Seed.books
#print axioms Book.Common.Seed.joint
#print axioms Book.Common.Seed.scale
#print axioms Book.Common.Seed.square
#print axioms Book.Common.Seed.four
#print axioms Book.Common.Seed.four_pow
#print axioms Book.Common.by_rows
#print axioms Book.GapRows78.seed
#print axioms Book.GapRows78.exact
#print axioms Book.GapRows78.joint
#print axioms Book.GapRows78.power
#print axioms Book.GapRows78.gap_family
#print axioms Book.gap_two_cases_83
#print axioms Book.gap_two_73_83
#print axioms Book.GapGrid.Checks.off
#print axioms Book.GapGrid.Checks.witnessGrid
#print axioms Book.GapGrid.Checks.book
#print axioms Book.GapGrid78.verify
#print axioms Book.GapGrid78.witness
#print axioms Book.GapGrid78.books
#print axioms Book.KTwo.Offset.Order.of_skew
#print axioms Book.KTwo.Offset.Order.skew_paley
#print axioms Book.KTwo.Offset.Order.seed_23
#print axioms Book.KTwo.Offset.Order.seed_29
#print axioms Book.KTwo.Offset.Order.seed_39
#print axioms Book.KTwo.Offset.Order.seed_43
#print axioms Book.KTwo.Offset.Order.seed_47
#print axioms Book.KTwo.Offset.Order.seed_59
#print axioms Book.KTwo.Offset.Order.seed_65
#print axioms Book.KTwo.Offset.Order.seed_67
#print axioms Book.KTwo.Offset.Order.seed_73
#print axioms Book.KTwo.Offset.Order.seed_81
#print axioms Book.KTwo.Offset.Order.seed_89
#print axioms Book.KTwo.Offset.Order.seed_93
#print axioms Book.KTwo.Offset.Order.seed_103
#print axioms Book.KTwo.Offset.Order.seed_163
#print axioms Book.BipPacketForm.formula
#print axioms Book.BipPacketForm.products
#print axioms Book.BipPacketForm.Table.Verified.balanced
#print axioms Book.BipPacketForm.Table.Verified.gram
#print axioms Book.BipPacketForm.Table.Verified.off
#print axioms Book.BipPacketForm.Table.Verified.witnessGrid
#print axioms Book.Bip490.masks
#print axioms Book.Bip490.legal
#print axioms Book.Bip490.entries
#print axioms Book.Bip490.balance
#print axioms Book.Bip490.joins
#print axioms Book.Bip490.size
#print axioms Book.Bip490.orthogonal
#print axioms Book.Bip490.multiplicities
#print axioms Book.Bip490.matched
#print axioms Book.Bip490.bounds
#print axioms Book.Bip490.verify
#print axioms Book.Bip490.witness
#print axioms Book.Bip.value_490
#print axioms Book.KTwo.value_490
#print axioms Book.Bip.through_537
#print axioms Book.EvenBalance.Graph.square
#print axioms Book.EvenBalance.Graph.third
#print axioms Book.EvenBalance.Graph.fourth
#print axioms Book.EvenBalance.trace_gap
#print axioms Book.EvenBalance.small_trace
#print axioms Book.EvenBalance.odd_denominator
#print axioms Book.EvenBalance.tiny_kernel
#print axioms Book.EvenBalance.kernel_bound
#print axioms Book.EvenBalance.kernel_bound_matrix
#print axioms Book.EvenBalance.Balanced.intertwine
#print axioms Book.EvenBalance.Balanced.nullity
#print axioms Book.EvenBalance.Balanced.rank_bounds
#print axioms Book.EvenBalance.Balanced.rank_64
#print axioms Book.Paired.Weight.blocks
#print axioms Book.Paired.Weight.products
#print axioms Book.Paired.Weight.lift
#print axioms Book.Paired.Compatible.weight
#print axioms Book.Paired.assembly_weight
#print axioms Book.Paired.assembly_sign
#print axioms Book.Paired.symmetric
#print axioms Book.Paired.order
#print axioms Book.Paired.Packed.outer
#print axioms Book.Paired.Packed.compatible
#print axioms Book.Paired.pairs
#print axioms Book.Paired.conjugate
#print axioms Book.Paired.moving
#print axioms Book.Paired.stationary
#print axioms Book.Paired.over_field
#print axioms Book.Paired.prime_power
#print axioms Book.Paired.Golay.Pair.orth
#print axioms Book.Paired.Golay.Pair.input
#print axioms Book.Paired.Golay.cyclic
#print axioms Book.Paired.Case101.verified
#print axioms Book.Paired.Case101.symmetric_order
#print axioms Book.Paired.Case101.ordinary
#print axioms Book.Paired.Case149.verified
#print axioms Book.Paired.Case149.symmetric_order
#print axioms Book.Paired.Case149.ordinary
#print axioms Book.Paired.Case389.verified
#print axioms Book.Paired.Case389.symmetric_order
#print axioms Book.Paired.Case389.ordinary
#print axioms Book.KTwo.Offset.Order.through_100
#print axioms Book.KTwo.Offset.Order.from_102
#print axioms Book.KTwo.Offset.Order.through_106
#print axioms Book.KTwo.Offset.symmetric_106
#print axioms Book.KTwo.Offset.through_100
#print axioms Book.KTwo.Offset.dyadic_100
#print axioms Book.KTwo.Offset.through_106
#print axioms Book.KTwo.Offset.dyadic_106
#print axioms Book.EvenBalance.Graph.odd_trace
#print axioms Book.EvenBalance.Graph.paired_trace
#print axioms Book.EvenBalance.char_parts
#print axioms Book.EvenBalance.Factors.split_gap
#print axioms Book.EvenBalance.Factors.lift_factor
#print axioms Book.EvenBalance.Factors.quartic_moment
#print axioms Book.EvenBalance.Factors.extract
#print axioms Book.EvenBalance.Factors.restrict_residues
#print axioms Book.EvenBalance.Factors.nullity_two
#print axioms Book.EvenBalance.Factors.odd_determinant
#print axioms Book.EvenBalance.Balanced.actual
#print axioms Book.EvenBalance.Balanced.strict
#print axioms Book.EvenBalance.Balanced.equality_factors
#print axioms Book.EvenBalance.Balanced.rank_of_odd_det
#print axioms Book.EvenBalance.Balanced.rank_64_of_odd_det
#print axioms Book.Motion.divides
#print axioms Book.Motion.blue_moves
#print axioms Book.Motion.repeated
#print axioms Book.Motion.budget
#print axioms Book.Motion.orbit_cost
#print axioms Book.Motion.pointwise
#print axioms Book.Motion.overall
#print axioms Book.Motion.plotkin
#print axioms Book.Motion.code_dvd
#print axioms Book.Motion.constraints
#print axioms Book.Motion.no_eight_41
#print axioms Book.Motion.half_lower
#print axioms Book.Motion.possibilities_254
#print axioms Book.Motion.possibilities_284
#print axioms Book.Motion.count_bound
#print axioms Book.Motion.short
#print axioms Book.Motion.prime_size
#print axioms Book.Motion.group_254
#print axioms Book.Motion.group_284
#print axioms Book.Motion.exclude_17_on_254
#print axioms Book.Motion.exclude_19_on_284
#print axioms Book.Motion.fixed_254
#print axioms Book.Motion.fixed_284
#print axioms Book.Endpoints.adjacent_bounds
#print axioms Book.Endpoints.gap_bounds
#print axioms Book.Endpoints.adjacent_cases
#print axioms Book.Endpoints.gap_cases
#print axioms Book.Endpoints.adjacent_iff
#print axioms Book.Endpoints.gap_iff
#print axioms Book.Opposite.fixed
#print axioms Book.Opposite.saturated
#print axioms Book.Opposite.commute
#print axioms Book.Opposite.bound
#print axioms Book.Opposite.choices_254
#print axioms Book.value_63_64
#print axioms Book.adjacent_through_67
#print axioms Book.value_70_72
#print axioms Book.gap_two_through_83
