import TripleSums

#print Sumsets.Orders
#print Sumsets.W
#print Sumsets.RationalOrders
#print Sumsets.Exact
#print Sumsets.Agreement
#print Sumsets.Low
#print Sumsets.High
#print Sumsets.Scales
#print Sumsets.Avoids
#print Sumsets.Matching
#print Sumsets.AllScales
#print Sumsets.D
#print Sumsets.Witness
#print Sumsets.Family
#print Sumsets.Spectrum
#print Sumsets.Lower
#print Sumsets.Bounds
#print Sumsets.FiniteConjecture
#print Sumsets.Blocks
#print Sumsets.Obstruction
#print Sumsets.ObstructionInf
#print Sumsets.Membership
#print Sumsets.Classification
#print Sumsets.ExponentClass
#print Sumsets.UniversalSums
#print Sumsets.CommonSumset
#print Sumsets.ThreeSummands

#check Sumsets.order_of_infinite
#check Sumsets.infinite_of_order
#check Sumsets.finite_agreement
#check Sumsets.infinite_agreement
#check Sumsets.unbounded_orders
#check Sumsets.agreement
#check Sumsets.transfer
#check Sumsets.matching
#check Sumsets.primitive_count
#check Sumsets.Node.complete
#check Sumsets.Node.jump_injective
#check Sumsets.Window.existence
#check Sumsets.Window.grow
#check Sumsets.Window.cap
#check Sumsets.Window.nested
#check Sumsets.Window.count
#check Sumsets.Window.allowance
#check Sumsets.Window.separate
#check Sumsets.Window.compact_body
#check Sumsets.Window.at_scale
#check Sumsets.Window.scales
#check Sumsets.Window.persists
#check Sumsets.Window.split
#check Sumsets.Window.decode_bound
#check Sumsets.Window.mass_lower
#check Sumsets.Window.weight_growth
#check Sumsets.Window.mass
#check Sumsets.Cover.packing
#check Sumsets.Cover.cover
#check Sumsets.Cover.Budget.bin_bound
#check Sumsets.Cover.Budget.cost
#check Sumsets.Cover.Budget.bounded
#check Sumsets.Cover.upper
#check Sumsets.delay
#check Sumsets.slow
#check Sumsets.floor_error
#check Sumsets.endpoint_exact
#check Sumsets.Window.irrational
#check Sumsets.Window.dimension
#check Sumsets.Window.witness
#check Sumsets.family
#check Sumsets.scale_upper
#check Sumsets.spectrum
#check Sumsets.finite_window
#check Sumsets.first_bound
#check Sumsets.limiting_window
#check Sumsets.second_bound
#check Sumsets.infinite_bound
#check Sumsets.bounds
#check Sumsets.finite_bound
#check Sumsets.positive_range
#check Sumsets.pair_seven
#check Sumsets.pair_thirty
#check Sumsets.liouville_pair
#check Sumsets.order_four
#check Sumsets.order_seven
#check Sumsets.finite_conjecture_false
#check Sumsets.answer
#check Sumsets.Back.parent
#check Sumsets.Back.band_bound
#check Sumsets.Back.band_dim
#check Sumsets.Back.start_le
#check Sumsets.Back.maximum
#check Sumsets.Back.linked_dim
#check Sumsets.block_transfer
#check Sumsets.blocks_mixed
#check Sumsets.blocks_mixed_inf
#check Sumsets.obstruction_link
#check Sumsets.obstruction_equal
#check Sumsets.obstruction_low
#check Sumsets.obstruction_dim
#check Sumsets.Back.attain
#check Sumsets.Back.strict
#check Sumsets.Back.measure_zero
#check Sumsets.Back.measure_zero_inf
#check Sumsets.Back.obstruction_dim_inf
#check Sumsets.Sieve.prime_avoid
#check Sumsets.Sieve.prime_divisors
#check Sumsets.Sieve.fibre_count
#check Sumsets.Sieve.small_count
#check Sumsets.Sieve.reset
#check Sumsets.Sieve.hit_large
#check Sumsets.Sieve.bad_count
#check Sumsets.Sieve.clean_of_miss
#check Sumsets.Sieve.budget
#check Sumsets.Sieve.choose_grid
#check Sumsets.Sieve.Box.next
#check Sumsets.Sieve.paired_step
#check Sumsets.Sieve.tracks
#check Sumsets.Sieve.Track.finite
#check Sumsets.Sieve.Track.infinite
#check Sumsets.Sieve.represent
#check Sumsets.Sieve.represent_inf
#check Sumsets.membership
#check Sumsets.classification
#check Sumsets.seven_exact
#check Sumsets.thirty_exact
#check Sumsets.solution
#check Sumsets.two_infinite
#check Sumsets.smallest_pair
#check Sumsets.universal_eq
#check Sumsets.common_sumset
#check Sumsets.least_order
#check Sumsets.ordered_three
#check Sumsets.three_summands
#check Sumsets.complete_result

#print axioms Sumsets.order_of_infinite
#print axioms Sumsets.infinite_of_order
#print axioms Sumsets.finite_agreement
#print axioms Sumsets.infinite_agreement
#print axioms Sumsets.unbounded_orders
#print axioms Sumsets.agreement
#print axioms Sumsets.transfer
#print axioms Sumsets.matching
#print axioms Sumsets.primitive_count
#print axioms Sumsets.Node.complete
#print axioms Sumsets.Node.jump_injective
#print axioms Sumsets.Window.existence
#print axioms Sumsets.Window.grow
#print axioms Sumsets.Window.cap
#print axioms Sumsets.Window.nested
#print axioms Sumsets.Window.count
#print axioms Sumsets.Window.allowance
#print axioms Sumsets.Window.separate
#print axioms Sumsets.Window.compact_body
#print axioms Sumsets.Window.at_scale
#print axioms Sumsets.Window.scales
#print axioms Sumsets.Window.persists
#print axioms Sumsets.Window.split
#print axioms Sumsets.Window.decode_bound
#print axioms Sumsets.Window.mass_lower
#print axioms Sumsets.Window.weight_growth
#print axioms Sumsets.Window.mass
#print axioms Sumsets.Cover.packing
#print axioms Sumsets.Cover.cover
#print axioms Sumsets.Cover.Budget.bin_bound
#print axioms Sumsets.Cover.Budget.cost
#print axioms Sumsets.Cover.Budget.bounded
#print axioms Sumsets.Cover.upper
#print axioms Sumsets.delay
#print axioms Sumsets.slow
#print axioms Sumsets.floor_error
#print axioms Sumsets.endpoint_exact
#print axioms Sumsets.Window.irrational
#print axioms Sumsets.Window.dimension
#print axioms Sumsets.Window.witness
#print axioms Sumsets.family
#print axioms Sumsets.scale_upper
#print axioms Sumsets.spectrum
#print axioms Sumsets.finite_window
#print axioms Sumsets.first_bound
#print axioms Sumsets.limiting_window
#print axioms Sumsets.second_bound
#print axioms Sumsets.infinite_bound
#print axioms Sumsets.bounds
#print axioms Sumsets.finite_bound
#print axioms Sumsets.positive_range
#print axioms Sumsets.pair_seven
#print axioms Sumsets.pair_thirty
#print axioms Sumsets.liouville_pair
#print axioms Sumsets.order_four
#print axioms Sumsets.order_seven
#print axioms Sumsets.finite_conjecture_false
#print axioms Sumsets.answer
#print axioms Sumsets.Back.parent
#print axioms Sumsets.Back.band_bound
#print axioms Sumsets.Back.band_dim
#print axioms Sumsets.Back.start_le
#print axioms Sumsets.Back.maximum
#print axioms Sumsets.Back.linked_dim
#print axioms Sumsets.block_transfer
#print axioms Sumsets.blocks_mixed
#print axioms Sumsets.blocks_mixed_inf
#print axioms Sumsets.obstruction_link
#print axioms Sumsets.obstruction_equal
#print axioms Sumsets.obstruction_low
#print axioms Sumsets.obstruction_dim
#print axioms Sumsets.Back.attain
#print axioms Sumsets.Back.strict
#print axioms Sumsets.Back.measure_zero
#print axioms Sumsets.Back.measure_zero_inf
#print axioms Sumsets.Back.obstruction_dim_inf
#print axioms Sumsets.Sieve.prime_avoid
#print axioms Sumsets.Sieve.prime_divisors
#print axioms Sumsets.Sieve.fibre_count
#print axioms Sumsets.Sieve.small_count
#print axioms Sumsets.Sieve.reset
#print axioms Sumsets.Sieve.hit_large
#print axioms Sumsets.Sieve.bad_count
#print axioms Sumsets.Sieve.clean_of_miss
#print axioms Sumsets.Sieve.budget
#print axioms Sumsets.Sieve.choose_grid
#print axioms Sumsets.Sieve.Box.next
#print axioms Sumsets.Sieve.paired_step
#print axioms Sumsets.Sieve.tracks
#print axioms Sumsets.Sieve.Track.finite
#print axioms Sumsets.Sieve.Track.infinite
#print axioms Sumsets.Sieve.represent
#print axioms Sumsets.Sieve.represent_inf
#print axioms Sumsets.membership
#print axioms Sumsets.classification
#print axioms Sumsets.seven_exact
#print axioms Sumsets.thirty_exact
#print axioms Sumsets.solution
#print axioms Sumsets.two_infinite
#print axioms Sumsets.smallest_pair
#print axioms Sumsets.universal_eq
#print axioms Sumsets.common_sumset
#print axioms Sumsets.least_order
#print axioms Sumsets.ordered_three
#print axioms Sumsets.three_summands
#print axioms Sumsets.complete_result
