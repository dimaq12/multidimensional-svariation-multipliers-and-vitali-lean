import MultidimSVariation

-- BoxDifference (10 declarations)
#print axioms MultidimSVariation.faceDiff
#print axioms MultidimSVariation.boxDiff
#print axioms MultidimSVariation.boxDiff_unique
#print axioms MultidimSVariation.boxDiff_eq_sum
#print axioms MultidimSVariation.boxDiff_expand
#print axioms MultidimSVariation.boxDiff_eq_zero
#print axioms MultidimSVariation.norm_boxDiff_minmax
#print axioms MultidimSVariation.Grounded
#print axioms MultidimSVariation.Grounded.boxDiff_bot
#print axioms MultidimSVariation.Grounded.boxDiff_update

-- GridVariation (6 declarations)
#print axioms MultidimSVariation.vitaliVar
#print axioms MultidimSVariation.GridBound
#print axioms MultidimSVariation.gridBound_iff
#print axioms MultidimSVariation.exists_grid
#print axioms MultidimSVariation.GridBound.sum_blocks
#print axioms MultidimSVariation.GridBound.norm_boxDiff_le

-- Packing (5 declarations)
#print axioms MultidimSVariation.dyadic_pieces
#print axioms MultidimSVariation.exists_enumeration
#print axioms MultidimSVariation.lp_sum_le
#print axioms MultidimSVariation.IsPacking
#print axioms MultidimSVariation.packing_log_bound

-- Controlled (4 declarations)
#print axioms MultidimSVariation.log_absorb
#print axioms MultidimSVariation.sum_rpow_le_of_subsets
#print axioms MultidimSVariation.controlled_variation
#print axioms MultidimSVariation.exists_reparam

-- Decomposition (21 declarations)
#print axioms MultidimSVariation.IsGridAtom
#print axioms MultidimSVariation.cell
#print axioms MultidimSVariation.rep
#print axioms MultidimSVariation.parentRep
#print axioms MultidimSVariation.stepCoeff
#print axioms MultidimSVariation.cell_mono
#print axioms MultidimSVariation.cell_lt
#print axioms MultidimSVariation.cell_succ_div
#print axioms MultidimSVariation.abs_sub_le_of_cell
#print axioms MultidimSVariation.rep_spec
#print axioms MultidimSVariation.cell_parentRep
#print axioms MultidimSVariation.abs_step_le
#print axioms MultidimSVariation.sum_step
#print axioms MultidimSVariation.sum_stepCoeff_le
#print axioms MultidimSVariation.norm_boxDiff_rpow_le
#print axioms MultidimSVariation.norm_stepCoeff_rpow_le
#print axioms MultidimSVariation.sum_stepCoeff_eq
#print axioms MultidimSVariation.norm_sub_rpow_le
#print axioms MultidimSVariation.geometric_multi
#print axioms MultidimSVariation.isGridAtom_zero
#print axioms MultidimSVariation.grounded_decomposition

-- HardyKrause (14 declarations)
#print axioms MultidimSVariation.faceVar
#print axioms MultidimSVariation.hkNorm
#print axioms MultidimSVariation.enorm_le_hkNorm
#print axioms MultidimSVariation.groundExt
#print axioms MultidimSVariation.groundExt_coe
#print axioms MultidimSVariation.groundExt_grounded
#print axioms MultidimSVariation.sum_rpow_le_rpow_sum
#print axioms MultidimSVariation.vitaliVar_groundExt_le
#print axioms MultidimSVariation.gridAtomNorm
#print axioms MultidimSVariation.hardyKrause_embedding
#print axioms MultidimSVariation.faceDiff_eq_zero
#print axioms MultidimSVariation.IsGridAtom.grid_sum_le
#print axioms MultidimSVariation.hkNorm_le_gridAtomNorm
#print axioms MultidimSVariation.ordConnected_level

-- RBoundedRange (13 declarations)
#print axioms MultidimSVariation.signNorm
#print axioms MultidimSVariation.signNorm_nonneg
#print axioms MultidimSVariation.signNorm_rpow
#print axioms MultidimSVariation.HasType
#print axioms MultidimSVariation.HasCotype
#print axioms MultidimSVariation.signNorm_blocks
#print axioms MultidimSVariation.signNorm_sum_le
#print axioms MultidimSVariation.signNorm_smul
#print axioms MultidimSVariation.holder_three
#print axioms MultidimSVariation.RBounded
#print axioms MultidimSVariation.signNorm_label_le
#print axioms MultidimSVariation.IsGridAtom.rBounded
#print axioms MultidimSVariation.rBounded_range_of_hardyKrause

-- ShapiroSequence (28 declarations)
#print axioms MultidimSVariation.shapiro
#print axioms MultidimSVariation.shapiro_two_mul
#print axioms MultidimSVariation.shapiro_two_mul_add_one
#print axioms MultidimSVariation.abs_shapiro
#print axioms MultidimSVariation.chr
#print axioms MultidimSVariation.norm_chr
#print axioms MultidimSVariation.chr_add
#print axioms MultidimSVariation.chr_natCast_mul
#print axioms MultidimSVariation.chr_one
#print axioms MultidimSVariation.chr_half
#print axioms MultidimSVariation.continuous_chr
#print axioms MultidimSVariation.trig
#print axioms MultidimSVariation.continuous_trig
#print axioms MultidimSVariation.trig_periodic
#print axioms MultidimSVariation.sum_range_two_mul'
#print axioms MultidimSVariation.shapiro_parallelogram
#print axioms MultidimSVariation.norm_trig_shapiro_sq_le
#print axioms MultidimSVariation.trig_shapiro_shift
#print axioms MultidimSVariation.pMean
#print axioms MultidimSVariation.continuous_trig_rpow
#print axioms MultidimSVariation.pMean_shift
#print axioms MultidimSVariation.pMean_shapiro_le
#print axioms MultidimSVariation.le_pMean_shapiro
#print axioms MultidimSVariation.half_le_norm_dirichlet
#print axioms MultidimSVariation.le_pMean_dirichlet
#print axioms MultidimSVariation.norm_dirichlet_mul_le
#print axioms MultidimSVariation.norm_dirichlet_le
#print axioms MultidimSVariation.pMean_dirichlet_le

-- DiagonalMultiplier (32 declarations)
#print axioms MultidimSVariation.diagSymbol
#print axioms MultidimSVariation.abs_diagSymbol_le
#print axioms MultidimSVariation.measurable_diagSymbol
#print axioms MultidimSVariation.variation_step_le
#print axioms MultidimSVariation.diagSymbol_line_variation
#print axioms MultidimSVariation.multiplier
#print axioms MultidimSVariation.integrable_multiplier
#print axioms MultidimSVariation.centre
#print axioms MultidimSVariation.diagDir
#print axioms MultidimSVariation.cubeBump
#print axioms MultidimSVariation.cubeBump_ne_zero
#print axioms MultidimSVariation.testHat
#print axioms MultidimSVariation.contDiff_testHat
#print axioms MultidimSVariation.hasCompactSupport_testHat
#print axioms MultidimSVariation.testFn
#print axioms MultidimSVariation.fourier_testFn
#print axioms MultidimSVariation.testFn_eq
#print axioms MultidimSVariation.hasCompactSupport_cubeBump
#print axioms MultidimSVariation.envelope
#print axioms MultidimSVariation.envelope_apply
#print axioms MultidimSVariation.envelope_ne_zero
#print axioms MultidimSVariation.testFn_apply
#print axioms MultidimSVariation.multiplier_testFn
#print axioms MultidimSVariation.shiftFn
#print axioms MultidimSVariation.norm_shiftFn
#print axioms MultidimSVariation.multiplier_shiftFn
#print axioms MultidimSVariation.lintegral_shiftFn
#print axioms MultidimSVariation.lintegral_envelope_ne_zero
#print axioms MultidimSVariation.lintegral_envelope_ne_top
#print axioms MultidimSVariation.pMean_le_of_bounded
#print axioms MultidimSVariation.two_pow_rpow_unbounded
#print axioms MultidimSVariation.diagSymbol_not_multiplier
