import OMAReductions.R_oeis_a338790_R1_H2_R1

-- Step oeis-a338790.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a338790.R1.H2.R1
-- Credit: @markgoho
-- H2 := ∀ n : ℕ, 0 < n → 4 ∣ n →     (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) →     (∀ q : ℕ, q.Prime → ¬ q ^ 4 ∣ n) →     rad n ^ 2 ≠ ArithmeticFunction.sigma 1 n

theorem OMA.solution : OMA.R_oeis_a338790_R1_H2_R1.H2 := by
  exact OMA.R_oeis_a338790_R1_H2_R1.proved_H2
