module
public import Machine.Game

/-!
# Fixed subtraction sets simulate circular tapes

The argument uses only Lean core. The theorem statement and definitions
are repeated independently in the Challenge module.

Losses inside each block of `w` heaps sit only at the permanent markers
0, 1 and 4 or at gate slots, which are 10 modulo 24. A shift that keeps
the three markers losing must therefore be a whole number of blocks.
-/

public section

namespace SubtractionMachine
open Gate

variable {k : Nat}

private theorem loss_cases (P : Plan k) {n : Nat} {T : Nat → Bits k} {y : Nat}
    (h : P.loss n T y) :
    (y % 24 = 0 ∧ y % P.w = 0) ∨ y % 24 = 1 ∨ y % 24 = 4 ∨ y % 24 = 10 := by
  have hm : y % P.w % 24 = y % 24 :=
    Nat.mod_mod_of_dvd y (Nat.dvd_of_mod_eq_zero P.grid)
  unfold Plan.loss Plan.occupied at h
  rcases h with h|⟨g,he,_⟩
  · unfold marker at h
    omega
  · have := P.residue g
    omega

/-- Every eventual period of the game is a positive number of whole blocks. -/
private theorem period_blocks (P : Plan k) {n : Nat} {T : Nat → Bits k} {x p : Nat}
    (hrep : OutcomeRepeat (P.loss n T) x p) : ∃ d, p = P.w * d ∧ 0 < d := by
  obtain ⟨hp, hr⟩ := hrep
  have hw0 : 0 < P.w := by have := P.big; omega
  have hx : x ≤ P.w * x := Nat.le_mul_of_pos_left x hw0
  have h24 : P.w * x % 24 = 0 :=
    Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero P.grid) (Nat.dvd_mul_right _ _))
  have mark (j : Nat) (hj : marker j) : P.loss n T (P.w * x + j + p) := by
    apply (hr _ (by omega)).mpr
    rw [P.at_block x (by have := Plan.mark_small hj; have := P.big; omega)]
    exact Or.inl hj
  have r1 := loss_cases P (mark 1 (Or.inr (Or.inl rfl)))
  have r4 := loss_cases P (mark 4 (Or.inr (Or.inr rfl)))
  have hz : (P.w * x + p) % P.w = 0 := by
    have r0 := loss_cases P (mark 0 (Or.inl rfl))
    rw [Nat.add_zero] at r0
    rcases r0 with ⟨_,h⟩|h|h|h
    · exact h
    all_goals omega
  rw [Nat.mul_add_mod] at hz
  have he : p = P.w * (p / P.w) := by
    have := Nat.div_add_mod p P.w
    omega
  refine ⟨p / P.w, he, Nat.pos_of_ne_zero fun h0 => ?_⟩
  rw [h0, Nat.mul_zero] at he
  omega

/-- Once the trace repeats, so do its read words, after one full delay. -/
private theorem read_shift {n b d t : Nat} {T : Nat → Bits k} (hn : 2 ≤ n)
    (hrep : TraceRepeat T b d) (ht : b + n ≤ t) :
    readBits n T (t+d) = readBits n T t := by
  funext i
  change (if delay n i ≤ t+d then T (t+d-delay n i) i else false) =
    (if delay n i ≤ t then T (t-delay n i) i else false)
  have hle : delay n i ≤ n := by unfold delay; split <;> omega
  generalize delay n i = e at hle ⊢
  simp only [show e ≤ t + d by omega, show e ≤ t by omega, ↓reduceIte]
  rw [show t + d - e = (t - e) + d by omega, hrep.2 (t-e) (by omega)]

private theorem active_shift {n b d t : Nat} {T : Nat → Bits k} (hn : 2 ≤ n)
    (hrep : TraceRepeat T b d) (ht : b + n ≤ t) (g : Gate k) :
    active n T (t+d) g ↔ active n T t g := by
  have hr := read_shift hn hrep ht
  have hT : T (t+d) = T t := hrep.2 t (by omega)
  cases g <;> simp only [active, hr, hT]

/-- A period of the machine gives a period of the game, scaled by the block. -/
private theorem trace_to_outcome (P : Plan k) {n b d : Nat} {T : Nat → Bits k}
    (hn : 2 ≤ n) (hrep : TraceRepeat T b d) :
    OutcomeRepeat (P.loss n T) (P.w*(b+n)) (P.w*d) := by
  have hw0 : 0 < P.w := by have := P.big; omega
  refine ⟨Nat.mul_pos hw0 hrep.1, ?_⟩
  intro x hx
  have hq : b + n ≤ x / P.w :=
    (Nat.le_div_iff_mul_le hw0).mpr (by rw [Nat.mul_comm]; exact hx)
  have hm : x % P.w < P.w := Nat.mod_lt _ hw0
  have e2 : x + P.w * d = P.w * (x / P.w + d) + x % P.w := by
    have := Nat.div_add_mod x P.w
    rw [Nat.mul_add]
    omega
  rw [e2, P.at_block _ hm]
  show P.occupied n T (x/P.w+d) (x%P.w) ↔ P.occupied n T (x/P.w) (x%P.w)
  unfold Plan.occupied
  simp only [active_shift hn hrep hq]

/-- A period of the game is a whole number of blocks and repeats the machine. -/
private theorem outcome_to_trace (P : Plan k) {n x p : Nat} {T : Nat → Bits k}
    (hrep : OutcomeRepeat (P.loss n T) x p) :
    ∃ d, p = P.w*d ∧ TraceRepeat T ((x+P.w-1)/P.w) d := by
  obtain ⟨d, rfl, hd⟩ := period_blocks P hrep
  refine ⟨d, rfl, hd, ?_⟩
  intro t ht
  have hw0 : 0 < P.w := by have := P.big; omega
  have hB : x ≤ P.w * t := by
    have h1 := Nat.div_add_mod (x+P.w-1) P.w
    have h2 := Nat.mod_lt (x+P.w-1) hw0
    have h3 := Nat.mul_le_mul_left P.w ht
    omega
  funext i
  have r := P.readout n T
  apply Bool.eq_iff_iff.mpr
  rw [← r (t+d) i, ← r t i,
    show P.w*(t+d) + P.output i = P.w*t + P.output i + P.w*d by rw [Nat.mul_add]; omega]
  exact hrep.2 _ (by omega)

/-- Every finite transition on a control word and a circular tape can
be simulated by adjoining one varying move to a single fixed subtraction
set. The same length w, shift D and offsets work for every n ≥ 2.
Bit i of step t is the outcome of heap w*t + o i. A trace repeat from b
gives a game repeat from w*(b+n), and a game repeat from x is a multiple of
w that gives a trace repeat from ⌈x/w⌉. So eventual periods of the game are
exactly w times the trace periods. -/
theorem simulate (k : Nat) (F : Bits k → Bits k) :
    ∃ (S : List Nat) (w D : Nat) (o : Port k → Nat),
      S.Nodup ∧ (∀ s ∈ S, 0 < s ∧ s < w) ∧ 0 < D ∧ D < w ∧
      (∀ i, o i < w) ∧ (∀ i j, o i = o j → i = j) ∧
      ∀ n : Nat, 2 ≤ n →
        w < w*n-D ∧
        (∃ T, IsTrace F n T) ∧ (∃ L, IsOutcome ((w*n-D) :: S) L) ∧
        ∀ (T : Nat → Bits k) (L : Nat → Prop),
          IsTrace F n T → IsOutcome ((w*n-D) :: S) L →
            ReadsOut w o T L ∧
            (∀ b d, TraceRepeat T b d → OutcomeRepeat L (w*(b+n)) (w*d)) ∧
            (∀ x p, OutcomeRepeat L x p →
              ∃ d, p = w*d ∧ TraceRepeat T ((x+w-1)/w) d) := by
  obtain ⟨P⟩ := plan_exists k
  refine ⟨P.fixed F, P.w, P.D, P.output, P.fixed_nodup F, ?_, P.gap.1,
    by have := P.gap; omega, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨h1,h2,_⟩ := P.fixed_iff.mp hs
    exact ⟨h2,h1⟩
  · intro i
    have := P.small (.out i)
    unfold Plan.output
    omega
  · intro i j h
    exact Gate.out.inj (P.injective _ _ h)
  · intro n hn
    obtain ⟨T0, hT0⟩ := trace_exists F hn
    refine ⟨P.long_gt hn, ⟨T0, hT0⟩, ⟨P.loss n T0, P.valid hn hT0⟩, ?_⟩
    intro T L hT hL
    obtain rfl : L = P.loss n T := P.identify hn hT hL
    exact ⟨P.readout n T, fun _ _ h => trace_to_outcome P hn h,
      fun _ _ h => outcome_to_trace P h⟩

end SubtractionMachine
