import DecodeSignedInput
import SortedSubsetSums
import Mathlib.Data.Fin.VecNotation

namespace SignedSubsetSum

/-- Decide signed subset sum on the frozen input tape. Reject malformed tapes. -/
def solveEncoded (tape : List (Option Bool)) : Bool :=
  match readBlocks tape none [] with
  | some (b :: values) => (solve ⟨values.length, values.get, b⟩).1
  | _ => false

private theorem input_from_values (x : Input36311) :
    (⟨(List.ofFn x.a).length, (List.ofFn x.a).get, x.b⟩ : Input36311) = x := by
  cases x with
  | mk n a b =>
    congr
    · exact List.length_ofFn
    · apply Function.hfunext (congrArg Fin List.length_ofFn)
      intro i j same
      rw [List.get_ofFn]
      have castEq : Fin.cast List.length_ofFn i = j := by
        exact Fin.ext ((Fin.heq_ext_iff List.length_ofFn).mp same)
      rw [castEq]

theorem solveEncoded_correct (x : Input36311) :
    solveEncoded (encode36311 x) = true ↔ hit36311 x := by
  rw [solveEncoded, reads_frozen_encoding]
  change (solve ⟨(List.ofFn x.a).length, (List.ofFn x.a).get, x.b⟩).1 = true ↔ hit36311 x
  rw [input_from_values, solve_correct]

example : solveEncoded (encode36311 ⟨3, ![4, -7, 4], -3⟩) = true := by cbv

example : solveEncoded (encode36311 ⟨3, ![4, -7, 4], -4⟩) = false := by cbv

example : solveEncoded (encode36311 ⟨0, Fin.elim0, 0⟩) = true := by cbv

end SignedSubsetSum

#print axioms SignedSubsetSum.solveEncoded_correct
