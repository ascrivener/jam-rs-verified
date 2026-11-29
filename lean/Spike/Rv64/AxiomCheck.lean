import Rv64Spike

/-! Run with `lake env lean AxiomCheck.lean`: each line must list only `propext`,
`Classical.choice` and `Quot.sound`. -/

#print axioms Rv64Spike.add64_template
#print axioms Rv64Spike.add64_fixed
#print axioms Rv64Spike.execute_add
#print axioms Rv64Spike.interp_rX
#print axioms Rv64Spike.interp_wX
#print axioms Rv64Spike.getX_setX
#print axioms Rv64Spike.Spec.exec_add64_regs
#print axioms Rv64Spike.extract_beq
#print axioms Rv64Spike.reg_bind
