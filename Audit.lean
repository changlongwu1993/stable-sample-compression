import Alignment

-- Inspect the central statements and all axioms on which they depend.
#check @Stable.grid_lower
#check @Stable.grid_no_scheme
#check @Stable.shatters_iff
#check @Stable.separation

#print axioms Stable.grid_lower
#print axioms Stable.grid_no_scheme
#print axioms Stable.scheme_good
#print axioms Stable.good_scheme
#print axioms Stable.sep_iff
#print axioms Stable.shatters_iff
#print axioms Stable.exact_dimension
#print axioms Stable.stable_exponential
#print axioms Stable.one_with_bits
#print axioms Stable.pure_lower
#print axioms Stable.pure_upper
#print axioms Stable.teaching_one
#print axioms Stable.Proper.lower
#print axioms Stable.Proper.upper
#print axioms Stable.separation

#check @Paper.Scheme
#check @Paper.realizable_iff
#check @Paper.supports_iff
#check @Paper.messages_iff
#check @Paper.grid
#check @Paper.shattering
#check @Paper.labeled
#check @Paper.unlabeled
#check @Paper.teaching
#check @Paper.proper
#check @Paper.separation
#print axioms Paper.realizable_iff
#print axioms Paper.supports_iff
#print axioms Paper.messages_iff
#print axioms Paper.grid
#print axioms Paper.shattering
#print axioms Paper.labeled
#print axioms Paper.unlabeled
#print axioms Paper.teaching
#print axioms Paper.proper
#print axioms Paper.separation

-- Additional declarations cited in the manuscript and its correspondence table.
#check @Stable.shatter_injective
#check @Stable.empty_band
#check @Stable.flexible
#check @Stable.Fixed.translate
#check @Stable.Fixed.step
#check @Stable.Fixed.flip
#check @Stable.final_eq
#check @Stable.integer_lower
#check @Stable.grid_uniform
#check @Stable.middle_est
#check @Stable.Coding.coordinate_table

-- Additional correspondences for the revised manuscript.
#check @Stable.feature_bound
#check @Stable.change_query
#check @Stable.slide_lt
#check @Stable.Coding.window
#check @Stable.Coding.packet
#check @Stable.Coding.read_frame
#check @Stable.works_pull
#check @Stable.proper_one
#check @Stable.middle_lt
#check @Stable.Fixed.middle
#check @Alignment.cross
#check @Alignment.proper_iff
#check @Alignment.few_immovable
#check @Alignment.rows_alone
#check @Alignment.middle_step
#check @Alignment.middle_next
#check @Alignment.between
#check @Alignment.middle_size
#print axioms Alignment.cross
#print axioms Alignment.proper_iff
#print axioms Alignment.few_immovable
#print axioms Alignment.rows_alone
#print axioms Alignment.middle_step
#print axioms Alignment.middle_next
#print axioms Alignment.between
#print axioms Alignment.middle_size

-- The finite reduction, exact cutoffs, and parameter/location distinction.
#check @Stable.Ramsey.finite
#check @Stable.Ramsey.number_le
#check @Stable.FiniteOrder.product_ramsey
#check @Stable.FiniteOrder.count_tables
#check @Stable.FiniteOrder.reduction
#check @Stable.FiniteOrder.canonical
#check @Stable.FiniteOrder.works_rows
#check @Stable.mem_encoded_sample
#check @Stable.paired_distinct
#check @Stable.sep_rows
#check @Stable.overlap
#check @Stable.local_lower
#check @Stable.grid_lower_at
#check @Stable.lastBad_spec
#check @Paper.grid_at
#check @Paper.separation_at
#check @Alignment.raw_pair_conflict
#check @Alignment.recover_lab
#check @Alignment.membership
#print axioms Stable.Ramsey.finite
#print axioms Stable.Ramsey.number_le
#print axioms Stable.FiniteOrder.product_ramsey
#print axioms Stable.FiniteOrder.count_tables
#print axioms Stable.FiniteOrder.reduction
#print axioms Stable.FiniteOrder.canonical
#print axioms Stable.FiniteOrder.works_rows
#print axioms Stable.mem_encoded_sample
#print axioms Stable.paired_distinct
#print axioms Stable.sep_rows
#print axioms Stable.overlap
#print axioms Stable.local_lower
#print axioms Stable.grid_lower_at
#print axioms Stable.lastBad_spec
#print axioms Paper.grid_at
#print axioms Paper.separation_at
#print axioms Alignment.raw_pair_conflict
#print axioms Alignment.recover_lab
#print axioms Alignment.membership

#print Stable.gridCutoff
#print Stable.commonCutoff
#print Stable.FiniteOrder.cutoff
#print Stable.FiniteOrder.colors
#print Stable.FiniteOrder.Coherent
#print Stable.side
#print Stable.budget
#print Stable.rows
#print Stable.data
#print Stable.lab
#print Stable.loc
#print Stable.entry

-- Direct statements for the printed inequalities and maps.
#print Paper.OrderInvariant
#print Paper.explicitSide
#check @Stable.Ramsey.number_spec
#check @Stable.FiniteOrder.represent
#check @Stable.FiniteOrder.sync_inc
#check @Stable.FiniteOrder.sync_at
#check @Stable.FiniteOrder.local_works
#check @Stable.FiniteOrder.extend_eq
#check @Stable.FiniteOrder.compare_slot
#check @Stable.FiniteOrder.subblocks
#check @Stable.FiniteOrder.blocks_inc
#check @Stable.grid_uniform_at
#check @Stable.stable_exponential_at
#check @Stable.separation_at
#check @Paper.order_reduction
#check @Paper.gridCutoff_formula
#check @Paper.gridCutoff_le_explicitSide
#check @Paper.grid_explicit
#check @Alignment.tied_iff
#check @Alignment.separate_at
#check @Alignment.encoded_overlap
#check @Alignment.slide_encoding
#check @Alignment.data_card

-- Check all of the additional lemmas displayed above.
#print axioms Stable.shatter_injective
#print axioms Stable.empty_band
#print axioms Stable.flexible
#print axioms Stable.Fixed.translate
#print axioms Stable.Fixed.step
#print axioms Stable.Fixed.flip
#print axioms Stable.final_eq
#print axioms Stable.integer_lower
#print axioms Stable.grid_uniform
#print axioms Stable.middle_est
#print axioms Stable.Coding.coordinate_table
#print axioms Stable.feature_bound
#print axioms Stable.change_query
#print axioms Stable.slide_lt
#print axioms Stable.Coding.window
#print axioms Stable.Coding.packet
#print axioms Stable.Coding.read_frame
#print axioms Stable.works_pull
#print axioms Stable.proper_one
#print axioms Stable.middle_lt
#print axioms Stable.Fixed.middle
#print axioms Stable.Ramsey.number_spec
#print axioms Stable.FiniteOrder.represent
#print axioms Stable.FiniteOrder.sync_inc
#print axioms Stable.FiniteOrder.sync_at
#print axioms Stable.FiniteOrder.local_works
#print axioms Stable.FiniteOrder.extend_eq
#print axioms Stable.FiniteOrder.compare_slot
#print axioms Stable.FiniteOrder.subblocks
#print axioms Stable.FiniteOrder.blocks_inc
#print axioms Stable.grid_uniform_at
#print axioms Stable.stable_exponential_at
#print axioms Stable.separation_at
#print axioms Paper.order_reduction
#print axioms Paper.gridCutoff_formula
#print axioms Paper.gridCutoff_le_explicitSide
#print axioms Paper.grid_explicit
#print axioms Alignment.tied_iff
#print axioms Alignment.separate_at
#print axioms Alignment.encoded_overlap
#print axioms Alignment.slide_encoding
#print axioms Alignment.data_card
