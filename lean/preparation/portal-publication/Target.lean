import Mathlib

def wishpool_target_prop : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      let total : ℝ := (Finset.range (n * n + 1)).sum fun size =>
        (Finset.univ : Finset (Nat.Partition size)).sum fun partition =>
          let parts := partition.parts
          let largestPart := parts.toFinset.sup (fun part => part)
          let perimeter := if parts.card = 0 then 1 else largestPart + parts.card - 1
          if perimeter = n then 1 / (parts.prod : ℝ) else 0
      total / (n : ℝ))
    Filter.atTop (nhds (1 : ℝ))
