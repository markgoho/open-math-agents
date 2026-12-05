import OMAReductions.R_oeis_a101349_R2

-- Step oeis-a101349.R2.H1: hypothesis H1 of reduction oeis-a101349.R2
-- Credit: @markgoho
-- H1 := ∀ n : ℕ, 1 ≤ n → prime (n + 1) < 27000000 → a n ≤ 1

theorem OMA.solution : OMA.R_oeis_a101349_R2.H1 := by
  exact OMA.R_oeis_a101349_R2.h1_proof
