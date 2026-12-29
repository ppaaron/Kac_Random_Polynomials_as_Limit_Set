import KacChapterSeven

set_option autoImplicit false

open KacChapterSeven

/- The four closed chapter targets. -/
example : ExampleOne := example_one_verified
example : ExampleTwo := example_two_verified
example : ExampleThree := example_three_verified
example : Theorem14 := theorem_1_4_verified

#check KacChapterSeven.theorem_1_4_verified
#check KacChapterSeven.example_two_verified
#check KacChapterSeven.local_test_verified
#check KacChapterSeven.error_estimates

example : KacSecondMomentLimitSet.PaperTheorem11 :=
  KacSecondMomentLimitSet.paper_theorem_1_1_verified

example : ThreeConstructions := three_constructions

#check KacChapterSeven.outward_no_exterior
#check KacChapterSeven.outward_exterior_liminf
#check KacChapterSeven.no_gaussian_coupling
#check KacChapterSeven.uniform_block_comparison
#check KacChapterSeven.uniform_stage_gaussian_coupling
#check KacChapterSeven.uniform_edge_tail
#check KacChapterSeven.example_three_of_regions
#check KacChapterSeven.example_three_of_central
#check KacChapterSeven.uniform_central_reverse
#check KacChapterSeven.stage_forward_core_comparison
#check KacChapterSeven.example_three_verified
#check KacChapterSeven.inward_stable_sections
#check KacChapterSeven.oscillation_from_values
#check KacChapterSeven.prefix_crossing_bound
#check KacChapterSeven.outward_selections
#check KacChapterSeven.outward_near_root
#check KacChapterSeven.outward_positive_exterior
#check KacChapterSeven.example_one_of_negative_and_upper
#check KacChapterSeven.pairWitness_mean
#check KacChapterSeven.ordinary_layer_lower
#check KacChapterSeven.lower_of_sign_gap
#check KacChapterSeven.positionGood_prob
#check KacChapterSeven.witness_lower
#check KacChapterSeven.cluster_concentration
#check KacChapterSeven.ordinary_outside_gaps
#check KacChapterSeven.variable_coupling
#check KacChapterSeven.open_transfer
#check KacChapterSeven.mesh_transfer
#check KacChapterSeven.array_flips
#check KacChapterSeven.gap_array_ready
#check KacChapterSeven.gapTally_mean
#check KacChapterSeven.gap_average
#check KacChapterSeven.inward_strict_lower
#check KacChapterSeven.fixed_interval_coupling
#check KacChapterSeven.signed_triangular_control
#check KacChapterSeven.negative_of_tapered
#check KacChapterSeven.tapered_zone_of_gaussian
#check KacChapterSeven.gaussian_taper_ball
#check KacChapterSeven.last_zone
#check KacChapterSeven.finite_jet_compare
#check KacChapterSeven.outward_liminf
#check KacChapterSeven.trial_below_bound
#check KacChapterSeven.supercritical_gaussian_miss
#check KacChapterSeven.row_lower
#check KacChapterSeven.selected_degree_exists
#check KacChapterSeven.select_background
#check KacChapterSeven.selected_degree_with_recovery
#check KacChapterSeven.race_moment
#check KacChapterSeven.strong_winner_bound
#check KacChapterSeven.switch_estimate
#check KacChapterSeven.flip_probability
#check KacChapterSeven.match_eval
#check KacChapterSeven.restored_flip
#check KacChapterSeven.ample_score
#check KacChapterSeven.simultaneous_marks
#check KacChapterSeven.simulated_window
#check KacChapterSeven.shared_simulation
#check KacChapterSeven.example_one_verified
#check KacChapterSeven.theorem_1_4_of_joint
#check KacChapterSeven.advance_bound
#check KacChapterSeven.gap_outlier_tail
#check KacChapterSeven.row_deviation
#check KacChapterSeven.amplitude_after
#check KacChapterSeven.local_tail
#check KacChapterSeven.fresh_jet_rate
#check KacChapterSeven.layer_joint_rate
#check KacChapterSeven.LayerRow.prefix
#check KacChapterSeven.LayerRow.witness
#check KacChapterSeven.grid_tail
#check KacChapterSeven.short_set_tail
#check KacChapterSeven.short_annuli_tail
#check KacChapterSeven.translated_tail
#check KacChapterSeven.end_regions_tail
#check KacChapterSeven.GapEnvironment.shifted
#check KacChapterSeven.gap_jet
#check KacChapterSeven.gap_window_comparison
#check KacChapterSeven.gap_comparison
#check KacChapterSeven.theorem_1_4_of_ordinary
#check KacChapterSeven.MarkTest.sharp_upper
#check KacChapterSeven.weighted_window
#check KacChapterSeven.PeakMesh.witnesses
#check KacChapterSeven.LargeTest.small_values
#check KacChapterSeven.PrefixPicks.probability
#check KacChapterSeven.LargeTest.exception
#check KacChapterSeven.joint_threshold_cost
#check KacChapterSeven.group_estimate_of_families
#check KacChapterSeven.removal_group_cost
#check KacChapterSeven.theorem_1_4_of_tests
#check KacChapterSeven.theorem_1_4_of_local
#check KacChapterSeven.spacing_and_number
#check KacChapterSeven.mesh_hit
#check KacChapterSeven.GroupScale.wide_price
#check KacChapterSeven.narrow_test
#check KacChapterSeven.theorem_1_4_of_error
#check KacChapterSeven.ErrorSetup.mask_far
#check KacChapterSeven.ErrorSetup.approx
#check KacChapterSeven.ErrorSetup.prefix_bound
#check KacChapterSeven.inward_count_increment
#check KacChapterSeven.outward_drift

example : LowerWindowEstimate → UpperWindowEstimate → ExampleOne :=
  example_one_of_windows

example : InwardEstimates → ExampleTwo := example_two_of_estimates

example : InwardTwoEstimates → ExampleTwo := example_two_of_two_estimates

example : InwardAnalyticEstimates → ExampleTwo := example_two_of_sign_gap

example : GapAndChernoff → ExampleTwo := example_two_of_gap_and_chernoff

example : NegativeHalfEstimate → UpperWindowEstimate → GapAndChernoff → Theorem14 :=
  fun hn hu hi => ⟨example_one_of_negative_and_upper hn hu, example_two_of_gap_and_chernoff hi,
    example_three_verified⟩

example : NegativeHalfEstimate → UpperWindowEstimate → ExampleOne :=
  example_one_of_negative_and_upper

example : NegativeHalfEstimate → UpperWindowEstimate → InwardTwoEstimates → Theorem14 :=
  fun hn hu hi => ⟨example_one_of_negative_and_upper hn hu, example_two_of_two_estimates hi,
    example_three_verified⟩

example : LowerWindowEstimate → UpperWindowEstimate → InwardTwoEstimates → Theorem14 :=
  fun hl hu hi => theorem_1_4_of_estimates hl hu (inward_estimates_from_two hi) uniform_next_layer

example : UniformNextLayer → ExampleThree := example_three_of_C2

example : ExampleThree := example_three_verified

example : LowerWindowEstimate → UpperWindowEstimate → InwardEstimates → Theorem14 :=
  fun hl hu hi => theorem_1_4_of_estimates hl hu hi uniform_next_layer

example : LowerWindowEstimate → UpperWindowEstimate →
    InwardEstimates → UniformNextLayer → Theorem14 :=
  theorem_1_4_of_estimates
