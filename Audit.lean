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
#check @Stable.nat_rule
#check @Stable.canon_good
#check @Stable.canon_canonical
#check @Stable.overlap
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
#check @Stable.works_limit
#check @Stable.Indisc.invariant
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
