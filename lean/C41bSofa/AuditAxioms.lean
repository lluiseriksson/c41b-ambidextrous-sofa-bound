import C41bSofa.BrunnMinkowski

/-!
# C41bSofa.AuditAxioms — Full Constructive Axiom Audit

Verifies that every theorem in `C41bSofa` depends on ZERO `sorryAx`,
ZERO `Classical.choice`, and ZERO `Lean.ofReduceBool` (`native_decide`).
-/

#print axioms C41bSofa.pythagorean_theta_plus
#print axioms C41bSofa.pythagorean_theta_1
#print axioms C41bSofa.pythagorean_theta_2
#print axioms C41bSofa.strip_bound_lt_T
#print axioms C41bSofa.split_bound_lt_T
#print axioms C41bSofa.strip_bound_gt_sqrt2
#print axioms C41bSofa.root_h0_lo_valid
#print axioms C41bSofa.root_h1_hi_valid
#print axioms C41bSofa.root_x1_hi_cutoff
#print axioms C41bSofa.root_x1_lo_cutoff
#print axioms C41bSofa.world_record_chain
#print axioms C41bSofa.rho_involution
#print axioms C41bSofa.rho_preserves_sq_dist
#print axioms C41bSofa.rho_maps_H_in_to_H_out
#print axioms C41bSofa.rho_maps_H_out_to_H_in
#print axioms C41bSofa.rho_maps_V_to_V
#print axioms C41bSofa.rho_maps_L1_to_L2p
#print axioms C41bSofa.rho_maps_L2p_to_L1
#print axioms C41bSofa.exists_nonpos_exit_orientation
#print axioms C41bSofa.rot180_sum_le_one
#print axioms C41bSofa.clamp_L1_sound
#print axioms C41bSofa.clamp_L2_sound
#print axioms C41bSofa.brunn_minkowski_sq_int
#print axioms C41bSofa.sq_le_sq_of_abs_le
#print axioms C41bSofa.dotProd_le_absWeightedSum
#print axioms C41bSofa.staged_tree_soundness
