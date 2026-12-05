import OMAReductions.R_oeis_a120123_R1_H2_R1

-- Step oeis-a120123.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a120123.R1.H2.R1
-- Credit: @markgoho
-- H2 := ∀ m : ℕ, 0 < m → IsDigitProductTotientSumFixedPoint m →     6 < (Nat.digits 10 m).length → (Nat.digits 10 m).length ≤ 84 →     0 ∉ Nat.digits 10 m → m ≤ 139968

namespace OMAaux

def phiPack : ℕ := 13255561179145215026614205915126724104608520231447978764088923807546661944895559628865537691252402301078076689158240792953238857201940042101022368344496521362725904084116504024238049314850877104895034079076870697370771964123021258985023872989845997282111026755426559203649585838948785348722381856835472090249012047611109259580473576422731747508510305667453864554283548718346526119349844907350003349901448449544947245109598845914246899658180271125399256002932023810388586750949156634973474906905632605740820422609150311221659722788478203337624806519506650342393305217314107312938087999271593843321794671914173681907965891212303418308772798742514492814233332928318760755536697440183185379251897680823213690031020932161056564334518582844765284621768776002719199326455436191615010295127797707649919947367910575101665090978339747745681685443253174120082858296113889940860874496841665275993591854502782446714449861932325472299777467935708294917005735136049499578313516559208620122258170501444861887313613544584646921599120669935835867272747445679133628381501255526756509161550375255006581065076214271529837897750292647066850198801134475877000048413786310857071809955317022521057073905800157839653448399168341718351473880256907817749153144591403649849922002558318051210944515419896056561978883337674036333355394557289922474037988487359569864580785655745824046359543159010698139695264284489305058913504613020244040696338332227583211751173261711088115658678142412084788368910545703576626629369875909079661099189345100012521130617277021143733475284852693050128110324659726497966872416050344690119739200406533409199700710031563016986256058040125504615242049380030390780067835233429988166484739789099641853368150596076356376099539267983323333499361996588144839318102330661810371488913215866803534675249939731642554852719313287297874539001434238299205460731442017272845431906373245430149173672332058275222816154457698942120350539530722444191165639144838654860962178737837872446148117695249683016265796844851631222669915434501906785862839232248463723045424761469985224855559113884367838097256893549424816307377572877526093722686859942103584971447969658845054090520107589310324903702879536123926844291434447761679245294061660889607615952788623102332324691959357588395604770643519389006197425152

def phi (s : ℕ) : ℕ := phiPack / 1024 ^ s % 1024

set_option maxHeartbeats 4000000 in
theorem phi_ok : ∀ s : ℕ, s < 757 → Nat.totient s = phi s := by decide +kernel

def dsum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => m % 10 + dsum f (m / 10)

def dprod : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, m => m % 10 * dprod f (m / 10)

theorem dsum_dprod : ∀ (f m : ℕ), (Nat.digits 10 m).length = f →
    dsum f m = (Nat.digits 10 m).sum ∧ dprod f m = (Nat.digits 10 m).prod := by
  intro f
  induction f with
  | zero =>
    intro m h
    have : Nat.digits 10 m = [] := List.length_eq_zero_iff.mp h
    simp [dsum, dprod, this]
  | succ f ih =>
    intro m h
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by decide) hm] at h ⊢
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    obtain ⟨h1, h2⟩ := ih (m / 10) h
    simp only [dsum, dprod, List.sum_cons, List.prod_cons, h1, h2, and_self]

def leaf (L P S : ℕ) : Bool :=
  if 10 ^ (L - 1) ≤ P * phi S ∧ dsum L (P * phi S) = S ∧ dprod L (P * phi S) = P then false else true

def walk (L : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, P, S => leaf L P S
  | r + 1, dmin, P, S =>
    leaf L (P * 9 ^ (r + 1)) (S + 9 * (r + 1)) &&
    [1, 2, 3, 4, 5, 6, 7, 8].all (fun e =>
      decide (e < dmin) || decide (P * e * 9 ^ r * (9 * L) < 10 ^ (L - 1)) ||
        walk L r e (P * e) (S + e))

theorem prod_le (l : List ℕ) (hh : ∀ d ∈ l, d ≤ 9) :
    l.prod ≤ 9 ^ l.length ∧ l.sum ≤ 9 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hp, hs⟩ := ih fun d hd => hh d (List.mem_cons_of_mem a hd)
    have ha : a ≤ 9 := hh a List.mem_cons_self
    simp only [List.prod_cons, List.sum_cons, List.length_cons, pow_succ]
    constructor
    · calc
        a * l.prod ≤ 9 * 9 ^ l.length := Nat.mul_le_mul ha hp
        _ = 9 ^ l.length * 9 := Nat.mul_comm _ _
    · omega

theorem all9 (l : List ℕ) (h : ∀ x ∈ l, x = 9) :
    l.prod = 9 ^ l.length ∧ l.sum = 9 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨hp, hs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha : a = 9 := h a List.mem_cons_self
    subst ha
    simp only [List.prod_cons, List.sum_cons, List.length_cons, pow_succ, hp, hs]
    constructor <;> ring

theorem walk_spec (L : ℕ) : ∀ (r dmin P S : ℕ), 1 ≤ dmin → walk L r dmin P S = true →
    ∀ l : List ℕ, l.length = r → l.Pairwise (· ≤ ·) → (∀ x ∈ l, dmin ≤ x ∧ x ≤ 9) →
    leaf L (P * l.prod) (S + l.sum) = true ∨ P * l.prod * (9 * L) < 10 ^ (L - 1) := by
  intro r
  induction r with
  | zero =>
    intro dmin P S _ hw l hl _ _
    have : l = [] := List.length_eq_zero_iff.mp hl
    subst this
    left
    simpa [walk] using hw
  | succ r ih =>
    intro dmin P S hd hw l hl hs hb
    match l, hl, hs, hb with
    | x :: t, hl, hs, hb =>
      have hlt : t.length = r := by simpa using hl
      have hx := hb x List.mem_cons_self
      rw [List.pairwise_cons] at hs
      obtain ⟨hxt, hst⟩ := hs
      simp only [walk, Bool.and_eq_true, List.all_eq_true] at hw
      obtain ⟨hleaf, hall⟩ := hw
      by_cases h9 : x = 9
      · have ht9 : ∀ y ∈ t, y = 9 := fun y hy => by
          have h1 := hxt y hy
          have h2 := (hb y (List.mem_cons_of_mem x hy)).2
          omega
        obtain ⟨hp, hsum⟩ := all9 t ht9
        left
        rw [List.prod_cons, List.sum_cons, hp, hsum, h9, hlt]
        have e1 : P * (9 * 9 ^ r) = P * 9 ^ (r + 1) := by ring
        have e2 : S + (9 + 9 * r) = S + 9 * (r + 1) := by ring
        rw [e1, e2]
        exact hleaf
      · have hmem : x ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by
          have : 1 ≤ x ∧ x ≤ 8 := by omega
          simp
          omega
        have hx' := hall x hmem
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hx'
        have htb : ∀ y ∈ t, x ≤ y ∧ y ≤ 9 := fun y hy =>
          ⟨hxt y hy, (hb y (List.mem_cons_of_mem x hy)).2⟩
        rcases hx' with (hlt' | hbd) | hrec
        · omega
        · right
          have hp := (prod_le t (fun y hy => (htb y hy).2)).1
          rw [hlt] at hp
          rw [List.prod_cons]
          calc P * (x * t.prod) * (9 * L) ≤ P * x * 9 ^ r * (9 * L) := by
                apply Nat.mul_le_mul_right
                rw [← Nat.mul_assoc]
                exact Nat.mul_le_mul_left _ hp
            _ < _ := hbd
        · have := ih x (P * x) (S + x) (by omega) hrec t hlt hst htb
          rw [List.prod_cons, List.sum_cons, ← Nat.mul_assoc, ← Nat.add_assoc]
          exact this

set_option maxHeartbeats 4000000 in
theorem ck0 : (List.range' 7 5).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck1 : (List.range' 12 2).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck2 : (List.range' 14 2).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck3 : (List.range' 16 2).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck4 : (List.range' 18 2).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck5 : (List.range' 20 2).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck6 : (List.range' 22 2).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck7 : (List.range' 24 2).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck8 : (List.range' 26 2).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck9 : (List.range' 28 3).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck10 : (List.range' 31 4).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck11 : (List.range' 35 6).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck12 : (List.range' 41 27).all (fun L => walk L L 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ck13 : (List.range' 68 17).all (fun L => walk L L 1 1 0) = true := by decide +kernel

theorem walk_ok (L : ℕ) (h7 : 7 ≤ L) (h84 : L ≤ 84) : walk L L 1 1 0 = true := by
  by_cases a0 : L < 12
  · have := List.all_eq_true.mp ck0 L (by rw [List.mem_range'_1]; omega)
    exact this
  by_cases a1 : L < 14
  · have := List.all_eq_true.mp ck1 L (by rw [List.mem_range'_1]; omega)
    exact this
  by_cases a2 : L < 16
  · have := List.all_eq_true.mp ck2 L (by rw [List.mem_range'_1]; omega)
    exact this
  by_cases a3 : L < 18
  · have := List.all_eq_true.mp ck3 L (by rw [List.mem_range'_1]; omega)
    exact this
  by_cases a4 : L < 20
  · have := List.all_eq_true.mp ck4 L (by rw [List.mem_range'_1]; omega)
    exact this
  by_cases a5 : L < 22
  · have := List.all_eq_true.mp ck5 L (by rw [List.mem_range'_1]; omega)
    exact this
  by_cases a6 : L < 24
  · have := List.all_eq_true.mp ck6 L (by rw [List.mem_range'_1]; omega)
    exact this
  by_cases a7 : L < 26
  · have := List.all_eq_true.mp ck7 L (by rw [List.mem_range'_1]; omega)
    exact this
  by_cases a8 : L < 28
  · have := List.all_eq_true.mp ck8 L (by rw [List.mem_range'_1]; omega)
    exact this
  by_cases a9 : L < 31
  · have := List.all_eq_true.mp ck9 L (by rw [List.mem_range'_1]; omega)
    exact this
  by_cases a10 : L < 35
  · have := List.all_eq_true.mp ck10 L (by rw [List.mem_range'_1]; omega)
    exact this
  by_cases a11 : L < 41
  · have := List.all_eq_true.mp ck11 L (by rw [List.mem_range'_1]; omega)
    exact this
  by_cases a12 : L < 68
  · have := List.all_eq_true.mp ck12 L (by rw [List.mem_range'_1]; omega)
    exact this
  · have := List.all_eq_true.mp ck13 L (by rw [List.mem_range'_1]; omega)
    exact this

end OMAaux

theorem OMA.solution : OMA.R_oeis_a120123_R1_H2_R1.H2 := by
  intro m hpos hfix h6 h84 hz
  have hl9 : ∀ x ∈ Nat.digits 10 m, x ≤ 9 := fun x hx => by
    have := Nat.digits_lt_base (by decide : 1 < 10) hx
    omega
  have hl1 : ∀ x ∈ Nat.digits 10 m, 1 ≤ x := fun x hx => by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; exact absurd hx hz
    · exact h
  have hperm := List.perm_insertionSort (· ≤ ·) (Nat.digits 10 m)
  have hsort := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 m)
  have hw := OMAaux.walk_ok (Nat.digits 10 m).length (by omega) h84
  have hsp := OMAaux.walk_spec (Nat.digits 10 m).length (Nat.digits 10 m).length 1 1 0 le_rfl hw _
    hperm.length_eq hsort
    (fun x hx => ⟨hl1 x (hperm.mem_iff.mp hx), hl9 x (hperm.mem_iff.mp hx)⟩)
  rw [hperm.prod_eq, hperm.sum_eq, one_mul, zero_add] at hsp
  unfold OMA.S_oeis_a120123.IsDigitProductTotientSumFixedPoint at hfix
  have hS := (OMAaux.prod_le _ hl9).2
  have hphi := OMAaux.phi_ok (Nat.digits 10 m).sum (by omega)
  have hlow : 10 ^ ((Nat.digits 10 m).length - 1) ≤ m := by
    have h := Nat.base_pow_length_digits_le 10 m (by decide) (by omega)
    have e : 10 ^ (Nat.digits 10 m).length = 10 * 10 ^ ((Nat.digits 10 m).length - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  rcases hsp with hleaf | hbd
  · have e : (Nat.digits 10 m).prod * OMAaux.phi (Nat.digits 10 m).sum = m := by
      rw [← hphi]
      exact hfix.symm
    unfold OMAaux.leaf at hleaf
    rw [e] at hleaf
    obtain ⟨d1, d2⟩ := OMAaux.dsum_dprod _ m rfl
    rw [if_pos ⟨hlow, d1, d2⟩] at hleaf
    exact absurd hleaf Bool.false_ne_true
  · have hm : m ≤ (Nat.digits 10 m).prod * (9 * (Nat.digits 10 m).length) := by
      calc m = (Nat.digits 10 m).prod * Nat.totient (Nat.digits 10 m).sum := hfix
        _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.totient_le _).trans hS)
    exact absurd (lt_of_le_of_lt (hlow.trans hm) hbd) (lt_irrefl _)
