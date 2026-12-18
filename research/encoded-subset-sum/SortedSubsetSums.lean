import Target
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sort

namespace SignedSubsetSum

def sums {ι : Type*} (value : ι → ℤ) (indices : List ι) : List ℤ :=
  indices.sublists.map fun is => (is.map value).sum

theorem length_sums {ι : Type*} (value : ι → ℤ) (indices : List ι) :
    (sums value indices).length = 2 ^ indices.length := by
  simp [sums, List.length_sublists]

private theorem indexSum_eq {ι : Type*} [DecidableEq ι] (value : ι → ℤ)
    (is : List ι) (distinct : is.Nodup) :
    (is.map value).sum = ∑ i ∈ is.toFinset, value i := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using fresh)]
    simp only [List.map_cons, List.sum_cons, ih tail]

theorem full_sums_iff (x : Input36311) :
    x.b ∈ sums x.a (List.finRange x.n) ↔ hit36311 x := by
  constructor
  · intro h
    obtain ⟨is, sub, value⟩ := List.mem_map.mp h
    have distinct := (List.mem_sublists.mp sub).nodup (List.nodup_finRange x.n)
    exact ⟨is.toFinset, (indexSum_eq x.a is distinct).symm.trans value⟩
  · rintro ⟨I, hI⟩
    let is := (List.finRange x.n).filter fun i => decide (i ∈ I)
    have sub : is.Sublist (List.finRange x.n) := List.filter_sublist
    have equal : is.toFinset = I := by
      ext i
      simp [is]
    apply List.mem_map.mpr
    refine ⟨is, List.mem_sublists.mpr sub, ?_⟩
    rw [indexSum_eq x.a is (sub.nodup (List.nodup_finRange x.n)), equal, hI]

theorem mem_sums_append {ι : Type*} (value : ι → ℤ) (left right : List ι) (target : ℤ) :
    target ∈ sums value (left ++ right) ↔
      ∃ u ∈ sums value left, ∃ v ∈ sums value right, u + v = target := by
  constructor
  · intro h
    obtain ⟨is, sub, equal⟩ := List.mem_map.mp h
    obtain ⟨l, r, rfl, hl, hr⟩ := List.sublist_append_iff.mp (List.mem_sublists.mp sub)
    exact ⟨_, List.mem_map.mpr ⟨l, List.mem_sublists.mpr hl, rfl⟩,
      _, List.mem_map.mpr ⟨r, List.mem_sublists.mpr hr, rfl⟩, by
        simpa only [List.map_append, List.sum_append] using equal⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    exact List.mem_map.mpr ⟨l ++ r,
      List.mem_sublists.mpr ((List.mem_sublists.mp hl).append (List.mem_sublists.mp hr)),
      by simpa only [List.map_append, List.sum_append] using huv⟩

def scan : ℕ → List ℤ → List ℤ → Bool × ℕ
  | fuel + 1, a :: as, b :: bs =>
    if a = b then (true, 1)
    else
      let result := if a < b then scan fuel as (b :: bs) else scan fuel (a :: as) bs
      (result.1, result.2 + 1)
  | _, _, _ => (false, 0)

theorem scan_comparisons (fuel : ℕ) (left right : List ℤ) :
    (scan fuel left right).2 ≤ fuel := by
  induction fuel generalizing left right with
  | zero => simp [scan]
  | succ fuel ih =>
    cases left with
    | nil => simp [scan]
    | cons a as =>
      cases right with
      | nil => simp [scan]
      | cons b bs =>
        simp only [scan]
        split
        · omega
        · split <;> apply Nat.succ_le_succ <;> apply ih

private theorem scan_correct (fuel : ℕ) (left right : List ℤ)
    (leftSorted : left.Pairwise (· ≤ ·)) (rightSorted : right.Pairwise (· ≤ ·))
    (enough : left.length + right.length ≤ fuel) :
    (scan fuel left right).1 = true ↔ ∃ a ∈ left, a ∈ right := by
  induction fuel generalizing left right with
  | zero =>
    have emptLeft : left = [] := List.length_eq_zero_iff.mp (by omega)
    subst left
    simp [scan]
  | succ fuel ih =>
    cases left with
    | nil => simp [scan]
    | cons a as =>
      cases right with
      | nil => simp [scan]
      | cons b bs =>
        obtain ⟨lowerA, tailA⟩ := List.pairwise_cons.mp leftSorted
        obtain ⟨lowerB, tailB⟩ := List.pairwise_cons.mp rightSorted
        by_cases eq : a = b
        · subst b
          simp [scan]
        by_cases lt : a < b
        · have shorter : as.length + (b :: bs).length ≤ fuel := by
            simp only [List.length_cons] at enough ⊢
            omega
          simp only [scan, eq, lt, ite_false, ite_true]
          rw [ih _ _ tailA rightSorted shorter]
          constructor
          · rintro ⟨v, hv, hv'⟩
            exact ⟨v, List.mem_cons_of_mem a hv, hv'⟩
          · rintro ⟨v, hv, hv'⟩
            rcases List.mem_cons.mp hv with rfl | hv
            · rcases List.mem_cons.mp hv' with rfl | hv'
              · omega
              · exact False.elim (not_le_of_gt lt (lowerB _ hv'))
            · exact ⟨v, hv, hv'⟩
        · have shorter : (a :: as).length + bs.length ≤ fuel := by
            simp only [List.length_cons] at enough ⊢
            omega
          simp only [scan, eq, lt, ite_false]
          rw [ih _ _ leftSorted tailB shorter]
          constructor
          · rintro ⟨v, hv, hv'⟩
            exact ⟨v, hv, List.mem_cons_of_mem b hv'⟩
          · rintro ⟨v, hv, hv'⟩
            rcases List.mem_cons.mp hv' with rfl | hv'
            · rcases List.mem_cons.mp hv with rfl | hv
              · exact False.elim (eq rfl)
              · have := lowerA _ hv
                omega
            · exact ⟨v, hv, hv'⟩

def solve (x : Input36311) : Bool × ℕ :=
  let indices := List.finRange x.n
  let split := x.n / 2
  let left := (sums x.a (indices.take split)).mergeSort
  let right := ((sums x.a (indices.drop split)).map (x.b - ·)).mergeSort
  scan (left.length + right.length) left right

theorem solve_correct (x : Input36311) : (solve x).1 = true ↔ hit36311 x := by
  dsimp only [solve]
  rw [scan_correct _ _ _ (List.pairwise_mergeSort' (· ≤ ·) _)
    (List.pairwise_mergeSort' (· ≤ ·) _) (Nat.le_refl _)]
  simp only [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
  have split := mem_sums_append x.a ((List.finRange x.n).take (x.n / 2))
    ((List.finRange x.n).drop (x.n / 2)) x.b
  rw [List.take_append_drop] at split
  rw [← full_sums_iff x, split]
  constructor
  · rintro ⟨a, ha, b, hb, equal⟩
    exact ⟨a, ha, b, hb, by omega⟩
  · rintro ⟨a, ha, b, hb, equal⟩
    exact ⟨a, ha, b, hb, by omega⟩

theorem solve_scan_bound (x : Input36311) : (solve x).2 ≤ 3 * 2 ^ (x.n / 2) := by
  dsimp only [solve]
  refine (scan_comparisons _ _ _).trans ?_
  simp only [List.length_mergeSort, List.length_map, length_sums, List.length_take,
    List.length_drop, List.length_finRange, min_eq_left (Nat.div_le_self _ _)]
  have half : x.n - x.n / 2 ≤ x.n / 2 + 1 := by omega
  calc
    2 ^ (x.n / 2) + 2 ^ (x.n - x.n / 2) ≤ 2 ^ (x.n / 2) + 2 ^ (x.n / 2 + 1) :=
      Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) half) _
    _ = 3 * 2 ^ (x.n / 2) := by rw [pow_succ]; omega

end SignedSubsetSum

#print axioms SignedSubsetSum.solve_correct
#print axioms SignedSubsetSum.solve_scan_bound
