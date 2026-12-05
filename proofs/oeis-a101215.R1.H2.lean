import OMAReductions.R_oeis_a101215_R1

-- Step oeis-a101215.R1.H2: hypothesis H2 of reduction oeis-a101215.R1
-- Credit: @markgoho
-- H2 := ∀ q a : ℕ, 0 < q → Nat.Coprime a q → ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ p % q = a % q

theorem OMA.solution : OMA.R_oeis_a101215_R1.H2 := by
  exact OMA.R_oeis_a101215_R1.dirichlet
