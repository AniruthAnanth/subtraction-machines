module

/-!
# Fixed subtraction sets simulate circular tapes

A step sees a control word and a tape symbol, returns the next control
word, overwrites that symbol, then advances one cell around the tape.
The tape has n cells. All bits start at zero. No condition is imposed
on the finite transition function.
-/

@[expose] public section

namespace SubtractionMachine

/-- L x means that the player facing a single heap of size x loses. -/
def IsOutcome (S : List Nat) (L : Nat → Prop) : Prop :=
  ∀ x : Nat, L x ↔ ∀ s ∈ S, s ≤ x → ¬ L (x-s)

/-- A control bit (false) or a tape bit (true), with an index in its bank. -/
abbrev Port (k : Nat) := Bool × Fin k

abbrev Bits (k : Nat) := Port k → Bool

/-- Read control one step back and tape n steps back. Initially both are zero. -/
def readBits {k : Nat} (n : Nat) (T : Nat → Bits k) (t : Nat) : Bits k :=
  fun i =>
    let d := if i.1 then n else 1
    if d ≤ t then T (t-d) i else false

/-- A deterministic finite transition table, identical at all times. -/
def IsTrace {k : Nat} (F : Bits k → Bits k) (n : Nat) (T : Nat → Bits k) : Prop :=
  ∀ t : Nat, T t = F (readBits n T t)

/-- A loss at a designated heap encodes a one in the output word. -/
def ReadsOut {k : Nat} (w : Nat) (o : Port k → Nat) (T : Nat → Bits k)
    (L : Nat → Prop) : Prop :=
  ∀ (t : Nat) (i : Port k), L (w*t + o i) ↔ T t i = true

def OutcomeRepeat (L : Nat → Prop) (b d : Nat) : Prop :=
  0 < d ∧ ∀ x : Nat, b ≤ x → (L (x+d) ↔ L x)

def TraceRepeat {k : Nat} (T : Nat → Bits k) (b d : Nat) : Prop :=
  0 < d ∧ ∀ t : Nat, b ≤ t → T (t+d) = T t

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
  sorry

end SubtractionMachine
