import OMAReductions.R_oeis_a088643_R1_H1_R2

-- Step oeis-a088643.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a088643.R1.H1.R2
-- Credit: @markgoho
-- H1 := ∀ m p : ℕ, 2 ≤ m → m < p → p < 2*m → p.Prime →     (∀ q, q.Prime → q < 2*m → q ≤ p) →     let a := p-m     let expand (C : Finset ℕ) := C ∪ (C.filter (fun z => a ≤ z)).image (fun z => p-z)     let step (st : ℕ × Finset ℕ) : ℕ × Finset ℕ :=       let choices := (expand st.2).filter (fun y => (y + st.1).Prime)       if h : choices.Nonempty then         let y := choices.max' h         (if a ≤ y then p-y else y, st.2.erase (min y (p-y)))       else st     let C := (Icc 1 (p/2)).erase a     Icc 1 m \ (row m).toFinset = expand ((step^[p/2-1] (a,C)).2)

theorem OMA.solution : OMA.R_oeis_a088643_R1_H1_R2.H1 := by
  exact OMA.R_oeis_a088643_R1_H1_R2.contracted_row
