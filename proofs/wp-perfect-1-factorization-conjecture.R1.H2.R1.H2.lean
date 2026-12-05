import OMAReductions.R_wp_perfect_1_factorization_conjecture_R1_H2_R1

-- Step wp-perfect-1-factorization-conjecture.R1.H2.R1.H2: hypothesis H2 of reduction wp-perfect-1-factorization-conjecture.R1.H2.R1
-- Credit: @markgoho
-- H2 := ∀ m : ℕ,     let V := Fin (m + 1)     let weight (c : Fin m) (D : Finset (Finset V)) : ℕ :=       let rem := (Finset.univ.erase (Fin.last m)).erase c.castSucc       let sig := fun v : V => D.filter (v ∈ ·)       if sig (Fin.last m) ≠ sig c.castSucc then 0 else         ∏ t ∈ rem.image sig, if Even (rem.filter (sig · = t)).card then           Nat.doubleFactorial ((rem.filter (sig · = t)).card - 1) else 0     let E := (Finset.univ : Finset (Fin m × Fin m × Finset V)).filter       fun (i, j, S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S     let good := fun e : Fin m × Fin m × Finset V =>       Even e.2.2.card ∧ e.1.castSucc ∉ e.2.2 ∧ e.2.1.castSucc ∉ e.2.2     let cuts := fun (T : Finset (Fin m × Fin m × Finset V)) (c : Fin m) =>       (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)     (∑ T ∈ E.powerset, (-1 : ℤ) ^ T.card * ∏ c, (weight c (cuts T c) : ℤ)) =       (∑ T ∈ (E.filter good).powerset, (-1 : ℤ) ^ T.card * ∏ c, (weight c (cuts T c) : ℤ))

theorem OMA.solution : OMA.R_wp_perfect_1_factorization_conjecture_R1_H2_R1.H2 := by
  exact OMA.R_wp_perfect_1_factorization_conjecture_R1_H2_R1.proved_H2
