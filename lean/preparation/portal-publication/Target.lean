import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

structure Input36311 where
  n : ℕ
  a : Fin n → ℤ
  b : ℤ

def encode36311 (x : Input36311) : List (Option Bool) :=
  (x.b :: List.ofFn x.a).flatMap fun z =>
    some (decide (z < 0)) :: (z.natAbs.bits.map some ++ [none])

def hit36311 (x : Input36311) : Prop :=
  ∃ I : Finset (Fin x.n), (∑ i ∈ I, x.a i) = x.b

def wishpool_target_prop : Prop :=
  ∃ (M : Turing.TM2ComputableAux (Option Bool) Bool) (C d : ℕ),
    ∀ x : Input36311, ∃ (t : ℕ) (y : Bool),
      (y = true ↔ hit36311 x) ∧
      Nonempty (Turing.TM2OutputsInTime M.tm
        ((encode36311 x).map M.inputAlphabet.invFun)
        (some [M.outputAlphabet.invFun y]) t) ∧
      t ≤ C * ((encode36311 x).length + 1) ^ d * 2 ^ (x.n / 2)