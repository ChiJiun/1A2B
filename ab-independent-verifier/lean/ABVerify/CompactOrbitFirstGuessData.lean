import ABVerify.CompactOrbit

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ABVerify

theorem cap3CanonicalRoot_parses : parseCode 5 10 [0, 1, 2, 3, 4] ≠ none := by
  decide

def cap3CanonicalRoot : Code 5 10 :=
  match h : parseCode 5 10 [0, 1, 2, 3, 4] with
  | some g => g
  | none => False.elim (cap3CanonicalRoot_parses h)

/-- For each legal guess, the first five entries of `rawTau` relabel the
canonical guess `[0,1,2,3,4]` to that guess; the remaining colors are listed
in increasing order to complete a permutation. -/
def cap3CanonicalGuessWitnesses : List RawOrbitWitness :=
  (allCodes 5 10).map fun g =>
    let used := g.syms.map Fin.val
    { repIdx := 0
      rawPi := [0, 1, 2, 3, 4]
      rawTau := used ++ (List.range 10).filter (fun n => !(inList n used)) }

def cap3CanonicalGuessPairs : List (Code 5 10 × RawOrbitWitness) :=
  (allCodes 5 10).zip cap3CanonicalGuessWitnesses

def cap3CanonicalGuessPairValid (pair : Code 5 10 × RawOrbitWitness) : Bool :=
  checkOrbitWitness ([] : History 5 10) [cap3CanonicalRoot] pair.1 pair.2

end ABVerify
