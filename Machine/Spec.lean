module

/-!
# Normal play and finite machines with a delay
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

end SubtractionMachine
