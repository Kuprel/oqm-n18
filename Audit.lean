import N18

#check N18.three_fifths
#check N18.three_fifths_projective
#check N18.question_iff_below_three_fifths
#check N18.not_question_iff_three_fifths_witness
#print axioms N18.three_fifths
#print axioms N18.three_fifths_projective
#print axioms N18.question_iff_below_three_fifths
#print axioms N18.not_question_iff_three_fifths_witness

#print N18.Question
#check N18.maximally_entangled_projective
#check N18.simulation
#check N18.three_quarters
#check N18.five_eighths
#check N18.five_eighths_projective
#check N18.question_iff_below_five_eighths
#check N18.not_question_iff_five_eighths_witness
#check N18.certified_range
#check N18.certified_projective
#check N18.two_thirds_projective
#check N18.question_iff_remaining
#check N18.not_question_iff_witness
#print axioms N18.five_eighths
#print axioms N18.five_eighths_projective
#print axioms N18.question_iff_below_five_eighths
#print axioms N18.not_question_iff_five_eighths_witness
#print axioms N18.certified_range
#print axioms N18.certified_projective
#print axioms N18.two_thirds_projective
#print axioms N18.question_iff_remaining
#print axioms N18.not_question_iff_witness
#print axioms N18.oneBit_iff_bellBound
#print axioms N18.Quantum.projective_iff
#print axioms N18.maximally_entangled_projective
#print axioms N18.simulation
#print axioms N18.three_quarters
#print axioms N18.BellSearch.bound_iff
#print axioms N18.Six.normalized
#print axioms N18.Six.same_law

/- Include private declarations and generated helpers in every project module. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut nDecls := 0
  let mut nTheorems := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`N18).isPrefixOf mod.module || (`N18OneBit).isPrefixOf mod.module || (`N18Six).isPrefixOf mod.module do continue
    IO.println s!"auditing {mod.module}"
    for n in data.constNames, ci in data.constants do
      nDecls := nDecls + 1
      if ci.isTheorem then nTheorems := nTheorems + 1
      if let .axiomInfo _ := ci then throwError "New axiom {n}"
      for ax in ← collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{n} depends on {ax}"
  if nTheorems == 0 then throwError "No project theorems found"
  IO.println s!"Checked {nDecls} declarations, including {nTheorems} theorems."
