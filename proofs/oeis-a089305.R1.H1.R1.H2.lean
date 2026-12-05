import OMAReductions.R_oeis_a089305_R1_H1_R1

-- Step oeis-a089305.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a089305.R1.H1.R1
-- Credit: @markgoho
-- H2 := ∀ n m : ℕ, 0 < n → 0 < m →     ((n.ascFactorial m + 1).Prime ↔       ∀ r : ℕ, r.Prime → r ^ 2 ≤ n.ascFactorial m + 1 →         let a := n % r         let t := r - (a + m)         0 < a → a + m ≤ r → ((a - 1).factorial : ZMod r) * t.factorial * (-1) ^ t ≠ 1)

theorem OMA.solution : OMA.R_oeis_a089305_R1_H1_R1.H2 := by
  exact OMA.R_oeis_a089305_R1_H1_R1.bridge_from_parent
