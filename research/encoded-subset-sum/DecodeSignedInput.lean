import Target

namespace SignedSubsetSum

def readNat : List Bool → ℕ
  | [] => 0
  | b :: rest => Nat.bit b (readNat rest)

theorem readNat_bits (n : ℕ) : readNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [readNat]
  | bit b n nonzero ih =>
    have h : n = 0 → b = true := by
      intro eq
      cases b <;> simp_all
    rw [Nat.bits_append_bit n b h, readNat, ih]

def withSign (negative : Bool) (magnitude : ℕ) : ℤ :=
  if negative then -(magnitude : ℤ) else magnitude

private theorem withSign_natAbs (z : ℤ) : withSign (decide (z < 0)) z.natAbs = z := by
  cases z <;> simp [withSign]
  omega

/-- While reading a magnitude, save the previously read bits in reverse order. -/
def readBlocks : List (Option Bool) → Option Bool → List Bool → Option (List ℤ)
  | [], none, [] => some []
  | [], _, _ => none
  | some b :: rest, none, _ => readBlocks rest (some b) []
  | some b :: rest, some sign, bits => readBlocks rest (some sign) (b :: bits)
  | none :: rest, some sign, bits =>
    (readBlocks rest none []).map (withSign sign (readNat bits.reverse) :: ·)
  | none :: _, none, _ => none

private theorem readMagnitude (bits prev : List Bool) (sign : Bool)
    (tail : List (Option Bool)) :
    readBlocks (bits.map some ++ none :: tail) (some sign) prev =
      (readBlocks tail none []).map (withSign sign (readNat (prev.reverse ++ bits)) :: ·) := by
  induction bits generalizing prev with
  | nil => simp [readBlocks]
  | cons b bits ih => simp [readBlocks, ih, List.reverse_cons, List.append_assoc]

def signedBlock (z : ℤ) : List (Option Bool) :=
  some (decide (z < 0)) :: (z.natAbs.bits.map some ++ [none])

theorem decode_flatMap_signedBlock (values : List ℤ) :
    readBlocks (values.flatMap signedBlock) none [] = some values := by
  induction values with
  | nil => rfl
  | cons z values ih =>
    simp only [List.flatMap_cons, signedBlock, List.cons_append, List.append_assoc]
    rw [readBlocks, readMagnitude, List.reverse_nil, List.nil_append, readNat_bits,
      withSign_natAbs, List.nil_append, ih, Option.map_some]

theorem reads_frozen_encoding (x : Input36311) :
    readBlocks (encode36311 x) none [] = some (x.b :: List.ofFn x.a) :=
  decode_flatMap_signedBlock (x.b :: List.ofFn x.a)

end SignedSubsetSum

#print axioms SignedSubsetSum.reads_frozen_encoding
