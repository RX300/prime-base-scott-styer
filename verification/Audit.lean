import ScottStyer

/-!
Inspect the input, the conclusion and the exact statements that do not
depend on the 2023 paper. An axiom listing alone cannot show hidden
premises of an implication. For that reason, print both definitions.
-/
open ScottStyer
#print Bases
#print Sol
#print Multiple
#print Six
#print listed
#print Candidate
#print LeStyer2023
#print PrimeBaseConjecture
#check @ScottStyer.oddDifferenceBound
#check @ScottStyer.cube_gap
#check @ScottStyer.powerGap
#check @ScottStyer.noEvenSystem
#check @ScottStyer.noCandidate
#check @ScottStyer.exceptionalSolutions
#check @ScottStyer.primeBase
#print axioms OAI.NumberTheory.Beal.Spectral.inequality
#print axioms OAI.NumberTheory.Beal.conjecture
#print axioms ScottStyer.cyclicHeight
#print axioms ScottStyer.oddDifferenceBound
#print axioms ScottStyer.cube_gap
#print axioms ScottStyer.powerGap
#print axioms ScottStyer.noEvenSystem
#print axioms ScottStyer.exclude_four
#print axioms ScottStyer.noCandidate
#print axioms ScottStyer.exceptionalSolutions
#print axioms ScottStyer.primeBase
