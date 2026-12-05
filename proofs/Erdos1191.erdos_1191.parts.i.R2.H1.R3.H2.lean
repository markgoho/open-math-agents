import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3

-- Step Erdos1191.erdos_1191.parts.i.R2.H1.R3.H2: hypothesis H2 of reduction Erdos1191.erdos_1191.parts.i.R2.H1.R3
-- Credit: @markgoho
-- H2 := ∀ (S : Finset ℕ), (∀ a ∈ S, 1 ≤ a) → ∀ x : ℕ,     (S.filter (· ≤ x)).card = ((S : Set ℕ) ∩ Icc 1 x).ncard

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H2 := by
  first
    | exact OMA.R_Erdos1191_erdos_1191_parts_i_R2.prefix_filter_card
    | (intros; first | exact OMA.R_Erdos1191_erdos_1191_parts_i_R2.prefix_filter_card .. | (apply OMA.R_Erdos1191_erdos_1191_parts_i_R2.prefix_filter_card <;> assumption) | (rw [OMA.R_Erdos1191_erdos_1191_parts_i_R2.prefix_filter_card]) | (exact (OMA.R_Erdos1191_erdos_1191_parts_i_R2.prefix_filter_card ..).symm) | (simp only [OMA.R_Erdos1191_erdos_1191_parts_i_R2.prefix_filter_card]))
