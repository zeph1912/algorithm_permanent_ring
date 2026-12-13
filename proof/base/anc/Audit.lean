import Permanent

#print axioms Permanent.ABP.paths_stable
#print axioms Permanent.ABP.paths_map
#print axioms Permanent.correct_in_every_ring
#print axioms Permanent.reachable_prefix
#print axioms Permanent.reachable_card
#print axioms Permanent.safe_pruning
#print axioms Permanent.measured_invariants
#print axioms Permanent.measured_pruned
#print axioms Permanent.requirement_update
#print axioms Permanent.terminal_test
#print axioms Permanent.subset_generating
#print axioms Permanent.small_subsets_bound
#print axioms Permanent.binet_minc

-- The final proof is audited below, together with its numerical certificate.
#check Permanent.MainABPStatement

#print axioms Permanent.prefix_constrained_bound
#print axioms Permanent.endpoint_sum_bound
#print axioms Permanent.early_covered_sets_bound
#print axioms Permanent.residual_covered_sets_bound
#print axioms Permanent.early_state_bound
#print axioms Permanent.residual_state_bound

#print axioms Permanent.ABP.output_eq_of_recurrence
#print axioms Permanent.ABP.recurrence_unique
#print axioms Permanent.cutoffMass_bound
#print axioms Permanent.weighted_requirement_drop_bound

#print axioms Permanent.ClassData.reachable_history
#print axioms Permanent.ClassData.reachable_requirements
#print axioms Permanent.ClassData.reachable_measured
#print axioms Permanent.ClassData.states_early_bound
#print axioms Permanent.ClassData.states_residual_bound
#print axioms Permanent.WeightedDAG.forward_backward
#print axioms Permanent.ClassData.graph_increasing
#print axioms Permanent.ClassData.graph_output_completed
#print axioms Permanent.ClassData.graph_size_le
#print axioms Permanent.completion_coefficient_L1
#print axioms Permanent.completion_abs_le_factorial
#print axioms Permanent.valid_completion_support
#print axioms Permanent.completion_residual_cap
#print axioms Permanent.completed_graph_output

#print axioms Permanent.ClassData.graph_output_zero_of_source_failed
#print axioms Permanent.large_completion_product
#print axioms Permanent.completion_coefficient_interval
#print axioms Permanent.empty_permanent_abp
#print axioms Permanent.completion_zero_of_support
#print axioms Permanent.ClassData.states_empty_of_source_failed

#print axioms Permanent.permanent_class_decomposition

#print axioms Permanent.partitionLabelEquiv
#print axioms Permanent.terminalPartitionSum_eq_completion
#print axioms Permanent.partitionAtLeafEquiv
#print axioms Permanent.partition_sum_split
#print axioms Permanent.partitionRefinementEquiv
#print axioms Permanent.refinement_partition_sum
#print axioms Permanent.binet_coefficient_erase
#print axioms Permanent.binet_coefficient_bind
#print axioms Permanent.ClassData.support_pruning_safe
#print axioms Permanent.ClassData.residual_forest_pruning_safe
#print axioms Permanent.marked_assignment_step
#print axioms Permanent.marked_assignment_empty
#print axioms Permanent.marked_assignment_full
#print axioms Permanent.marked_class_source
#print axioms Permanent.marked_class_large_branch

#print axioms Permanent.finiteMarkedAssignmentSum_univ
#print axioms Permanent.smallBlockAssignmentEquiv
#print axioms Permanent.finite_marked_assignment_small
#print axioms Permanent.class_valid_erase_small
#print axioms Permanent.finite_marked_class_small_branch
#print axioms Permanent.finite_marked_class_recurrence
#print axioms Permanent.finite_marked_class_terminal
#print axioms Permanent.finite_marked_class_pin_congr

#print axioms Permanent.finite_marked_class_entry_congr

#print axioms Permanent.finite_marked_class_relabel
#print axioms Permanent.MarkedRealization.exists_of_total_le
#print axioms Permanent.MarkedRealization.exists_matching_perm
#print axioms Permanent.MarkedRealization.continuation_eq
#print axioms Permanent.reachable_state_realization
#print axioms Permanent.stateContinuation_eq_realization
#print axioms Permanent.stateContinuation_source
#print axioms Permanent.stateContinuation_terminal
#print axioms Permanent.stateContinuation_small
#print axioms Permanent.stateContinuation_mark

#print axioms Permanent.stateContinuation_terminal_cast
#print axioms Permanent.subset_partition_card_bound
#print axioms Permanent.directCompletion_abs_two_pow
#print axioms Permanent.stateContinuation_choice_recurrence
#print axioms Permanent.stateContinuation_zero_of_support
#print axioms Permanent.stateContinuation_zero_of_mass
#print axioms Permanent.ClassData.graph_correct_of_continuation
#print axioms Permanent.ClassData.early_class_graph_correct
#print axioms Permanent.ClassData.residual_class_graph_correct
#print axioms Permanent.scheduled_residual_graph_correct

#print axioms Permanent.permanent_eq_class_graph_outputs

#print axioms Permanent.ElementaryDAG.toABP_output
#print axioms Permanent.binaryConstant_output
#print axioms Permanent.integer_abp
#print axioms Permanent.WeightedDAG.expandEdges_output
#print axioms Permanent.realizable_weighted_output_sum
#print axioms Permanent.ClassData.directGraph_realizable
#print axioms Permanent.multiscale_abp
#print axioms Permanent.generating_function_rate
#print axioms Permanent.log_interval_of_scaled_bounds
#print axioms Permanent.ClassData.states_early_rate
#print axioms Permanent.ClassData.states_residual_rate

#print axioms Permanent.selected_early_rate
#print axioms Permanent.selected_residual_rate
#print axioms Permanent.selected_early_root
#print axioms Permanent.selected_residual_root
#print axioms Permanent.selected_early_state_bound
#print axioms Permanent.selected_residual_state_bound
#print axioms Permanent.main_abp

-- The integer-matrix statement quoted in the accompanying paper.
#check Permanent.PaperQuote.main_abp
