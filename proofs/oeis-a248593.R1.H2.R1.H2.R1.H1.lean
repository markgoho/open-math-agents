import OMAReductions.R_oeis_a248593_R1_H2_R1_H2_R1

-- Step oeis-a248593.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a248593.R1.H2.R1.H2.R1
-- Credit: @markgoho
-- H1 := ∀ n : ℕ, 61 ≤ n →     (n ≤ 2520 ∨ (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 41)) →     ∃ m : ℕ, 0 < m ∧ m ≤ n*(n-1) ∧ m+n ∣ Nat.fib m

theorem OMA.solution : OMA.R_oeis_a248593_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a248593_R1_H2_R1_H2_R1.covered
