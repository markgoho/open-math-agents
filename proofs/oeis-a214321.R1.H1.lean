import OMAReductions.R_oeis_a214321_R1

-- Step oeis-a214321.R1.H1: hypothesis H1 of reduction oeis-a214321.R1
-- Credit: @markgoho
-- H1 := {v : ℕ | v ≤ 933 ∧ ∃ i < 10003, a i = v} = known ∧
--   (a 10000 % 2 = 0 ∧ a (10000 + 1) % 2 = 1 ∧ a (10000 + 2) % 2 = 0)
--
-- Method: a fuel-structural walker carries three consecutive terms of the sequence and a bit
-- mask of the values at most 933 seen so far. After 10000 steps the mask, completed with the
-- last three terms, equals the mask of the 57 listed values, and the three parities are read
-- off. The kernel evaluates the walk with big-number arithmetic (gcd included).

namespace OMA.A214321H1

open OMA.S_oeis_a214321

def add (x seen : ℕ) : ℕ := if x ≤ 933 then seen ||| (1 <<< x) else seen

lemma add_bit (x seen v : ℕ) :
    (add x seen).testBit v = true ↔ seen.testBit v = true ∨ (v = x ∧ x ≤ 933) := by
  unfold add
  split_ifs with h
  · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
      Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, h⟩
    · rintro (h1 | ⟨rfl, _⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨le_refl _, Nat.sub_self _⟩
  · constructor
    · exact Or.inl
    · rintro (h1 | ⟨_, h2⟩)
      · exact h1
      · exact absurd h2 h

lemma a_step (n : ℕ) : a (n + 3) = (a (n + 2) + a n) / Nat.gcd (a (n + 2)) (a n) := by
  rw [a]

def K : ℕ := 0x20000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000040000000000020001000000000040000000208000000008201000000100400009184000000882000009220000814a42124298701242cafe

def run : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, y, z, seen =>
      (add z (add y (add x seen)) == K) && (x % 2 == 0) && (y % 2 == 1) && (z % 2 == 0)
  | f + 1, x, y, z, seen =>
      if add x seen = 0 then false
      else run f y z ((z + x) / Nat.gcd z x) (add x seen)

lemma run_sound : ∀ f k seen : ℕ, run f (a k) (a (k + 1)) (a (k + 2)) seen = true →
    (∀ v : ℕ, seen.testBit v = true ↔ v ≤ 933 ∧ ∃ i : ℕ, i < k ∧ a i = v) →
    (∀ v : ℕ, K.testBit v = true ↔ v ≤ 933 ∧ ∃ i : ℕ, i < k + f + 3 ∧ a i = v) ∧
      a (k + f) % 2 = 0 ∧ a (k + f + 1) % 2 = 1 ∧ a (k + f + 2) % 2 = 0 := by
  intro f
  induction f with
  | zero =>
    intro k seen h hs
    simp only [run, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hK, h0⟩, h1⟩, h2⟩ := h
    refine ⟨?_, h0, h1, h2⟩
    intro v
    rw [← hK, add_bit, add_bit, add_bit, hs]
    constructor
    · rintro (((⟨hv, i, hi, e⟩ | ⟨e, hv⟩) | ⟨e, hv⟩) | ⟨e, hv⟩)
      · exact ⟨hv, i, by omega, e⟩
      · exact ⟨by omega, k, by omega, e.symm⟩
      · exact ⟨by omega, k + 1, by omega, e.symm⟩
      · exact ⟨by omega, k + 2, by omega, e.symm⟩
    · rintro ⟨hv, i, hi, e⟩
      by_cases c0 : i < k
      · exact Or.inl (Or.inl (Or.inl ⟨hv, i, c0, e⟩))
      · by_cases c1 : i = k
        · subst c1
          exact Or.inl (Or.inl (Or.inr ⟨e.symm, by omega⟩))
        · by_cases c2 : i = k + 1
          · subst c2
            exact Or.inl (Or.inr ⟨e.symm, by omega⟩)
          · have c3 : i = k + 2 := by omega
            subst c3
            exact Or.inr ⟨e.symm, by omega⟩
  | succ f ih =>
    intro k seen h hs
    rw [run] at h
    split_ifs at h with hz
    rw [← a_step] at h
    have hs' : ∀ v : ℕ, (add (a k) seen).testBit v = true ↔
        v ≤ 933 ∧ ∃ i : ℕ, i < k + 1 ∧ a i = v := by
      intro v
      rw [add_bit, hs]
      constructor
      · rintro (⟨hv, i, hi, e⟩ | ⟨e, hv⟩)
        · exact ⟨hv, i, by omega, e⟩
        · exact ⟨by omega, k, by omega, e.symm⟩
      · rintro ⟨hv, i, hi, e⟩
        by_cases c0 : i < k
        · exact Or.inl ⟨hv, i, c0, e⟩
        · have c1 : i = k := by omega
          subst c1
          exact Or.inr ⟨e.symm, by omega⟩
    obtain ⟨g1, g2, g3, g4⟩ := ih (k + 1) (add (a k) seen) h hs'
    have e1 : k + (f + 1) = k + 1 + f := by omega
    rw [e1]
    exact ⟨g1, g2, g3, g4⟩

lemma run_ok : run 10000 1 1 1 0 = true := by decide +kernel

def knownF : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 15, 17, 22, 25, 28, 36, 37, 38, 43, 44, 47, 49, 54, 57, 60, 65, 70, 73, 75, 78, 80, 87, 105, 109, 112, 115, 137, 143, 147, 174, 179, 180, 184, 187, 206, 216, 244, 253, 259, 295, 301, 334, 376, 393, 442, 727, 933}

lemma known_eq : known = ↑knownF := by
  ext v
  simp [known, knownF]

lemma K_iff : ∀ v : Fin 934, K.testBit v = true ↔ (v : ℕ) ∈ knownF := by decide +kernel

lemma known_le : ∀ v ∈ knownF, v ≤ 933 := by decide +kernel

end OMA.A214321H1

open OMA.A214321H1 OMA.S_oeis_a214321

theorem OMA.solution : OMA.R_oeis_a214321_R1.H1 := by
  have h0 : run 10000 (a 0) (a (0 + 1)) (a (0 + 2)) 0 = true := run_ok
  obtain ⟨hK, p0, p1, p2⟩ := run_sound 10000 0 0 h0 (by intro v; simp)
  refine ⟨?_, by simpa using p0, by simpa using p1, by simpa using p2⟩
  ext v
  rw [known_eq]
  constructor
  · rintro ⟨hv, i, hi, e⟩
    have hb := (hK v).mpr ⟨hv, i, by omega, e⟩
    exact Finset.mem_coe.mpr ((K_iff ⟨v, by omega⟩).mp hb)
  · intro hm
    have hm' := Finset.mem_coe.mp hm
    have hv := known_le v hm'
    obtain ⟨_, i, hi, e⟩ := (hK v).mp ((K_iff ⟨v, by omega⟩).mpr hm')
    exact ⟨hv, i, by omega, e⟩
