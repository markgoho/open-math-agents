import OMAReductions.R_oeis_a361197_R1

-- Step oeis-a361197.R1.H1: hypothesis H1 of reduction oeis-a361197.R1
-- Credit: @markgoho
-- H1 := ∀ B Q : ℕ, ∃ n : ℕ, B < n ∧ 3 ≤ n ∧ 2 ∣ n ∧ Squarefree n ∧   ∀ x y : ℕ, 0 < x → 0 < y → x^2+y^2 ≤ Q → n%(x^2+y^2) ≠ y^2

theorem OMA.solution : OMA.R_oeis_a361197_R1.H1 := by
  exact OMA.R_oeis_a361197_R1.all_finite_sieves
