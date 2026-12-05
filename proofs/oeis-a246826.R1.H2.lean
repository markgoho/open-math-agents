import OMAReductions.R_oeis_a246826_R1

-- Step oeis-a246826.R1.H2: hypothesis H2 of reduction oeis-a246826.R1
-- Credit: @markgoho
-- H2 := ∀ n : ℕ, (n = 0 ∨ n = 10 ∨ n = 26 ∨ n = 30 ∨ n = 36 ∨ n = 136 ∨ n = 156 ∨ n = 433) → (∀ p : ℕ, n ^ 2 + n < p → p < n ^ 2 + 3 * n + 2 →       ¬ _root_.OMA.S_oeis_a246826.IsTwinPrimeMember p)  set_option maxRecDepth 1000000 in set_option maxHeartbeats 4000000 in

theorem OMA.solution : OMA.R_oeis_a246826_R1.H2 := by
  exact OMA.R_oeis_a246826_R1.h2_true
