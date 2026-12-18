module
public import Machine.Spec

/-!
# Computing a transition by NOR

A gate fires exactly when it has no firing predecessor. A row of the
truth table fires if none of the input bits disagree with that row.
-/

@[expose] public section

namespace SubtractionMachine

variable {k : Nat}

def delay (n : Nat) (i : Port k) : Nat := if i.1 then n else 1

private def iterate (F : Bits k → Bits k) (n t : Nat) : Bits k :=
  F (fun i => if _h : 0 < delay n i ∧ delay n i ≤ t then
      iterate F n (t - delay n i) i else false)
termination_by t
decreasing_by omega

private theorem delay_pos (n : Nat) (hn : 2 ≤ n) (i : Port k) : 0 < delay n i := by
  unfold delay
  split <;> omega

theorem trace_exists (F : Bits k → Bits k) {n : Nat} (hn : 2 ≤ n) :
    ∃ T, IsTrace F n T := by
  refine ⟨iterate F n, ?_⟩
  intro t
  rw [iterate]
  apply congrArg F
  funext i
  simp only [dite_eq_ite, delay_pos n hn, true_and]
  rfl

theorem trace_unique {F : Bits k → Bits k} {n : Nat} (hn : 2 ≤ n)
    {T U : Nat → Bits k} (ht : IsTrace F n T) (hu : IsTrace F n U) : T = U := by
  funext t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [ht t, hu t]
    apply congrArg F
    funext i
    change (if delay n i ≤ t then T (t-delay n i) i else false) =
      (if delay n i ≤ t then U (t-delay n i) i else false)
    split
    · have h := delay_pos n hn i
      rw [ih _ (by omega)]
    · rfl

inductive Gate (k : Nat) where
  | neg (i : Port k)
  | pos (i : Port k)
  | row (r : Bits k)
  | anti (i : Port k)
  | out (i : Port k)

namespace Gate

/-- Select a mismatch signal. -/
def mismatch (i : Port k) (v : Bool) : Gate k :=
  if v then .neg i else .pos i

/-- A connection goes from source to destination after d steps. -/
inductive Edge (F : Bits k → Bits k) (n : Nat) : Gate k → Gate k → Nat → Prop
  | read (i : Port k) : Edge F n (.out i) (.neg i) (delay n i)
  | complement (i : Port k) : Edge F n (.neg i) (.pos i) 0
  | test (r : Bits k) (i : Port k) : Edge F n (mismatch i (r i)) (.row r) 0
  | collect (r : Bits k) (i : Port k) (h : F r i = true) :
      Edge F n (.row r) (.anti i) 0
  | emit (i : Port k) : Edge F n (.anti i) (.out i) 0

/-- The intended firing pattern at time t. -/
def active (n : Nat) (T : Nat → Bits k) (t : Nat) : Gate k → Prop
  | .neg i => readBits n T t i = false
  | .pos i => readBits n T t i = true
  | .row r => readBits n T t = r
  | .anti i => T t i = false
  | .out i => T t i = true

private theorem input_at (n : Nat) (T : Nat → Bits k) (t : Nat) (i : Port k) :
    readBits n T t i = true ↔ ∃ l, l+delay n i = t ∧ T l i = true := by
  change (if delay n i ≤ t then T (t-delay n i) i else false) = true ↔ _
  constructor
  · intro h
    split at h
    · exact ⟨t-delay n i,by omega,h⟩
    · contradiction
  · rintro ⟨l, rfl, he⟩
    simp [he]

private theorem mismatch_iff (n : Nat) (T : Nat → Bits k) (t : Nat)
    (i : Port k) (v : Bool) :
    active n T t (mismatch i v) ↔ readBits n T t i ≠ v := by
  cases v <;> simp [mismatch, active]

theorem nor {F : Bits k → Bits k} {n : Nat} {T : Nat → Bits k}
    (ht : IsTrace F n T) (t : Nat) (g : Gate k) :
    active n T t g ↔
      ∀ u d l, Edge F n u g d → l+d=t → ¬ active n T l u := by
  constructor
  · intro ha u d l edge hl hv
    cases edge with
    | read i =>
      have h := (input_at n T t i).mpr ⟨l, hl, hv⟩
      exact Bool.noConfusion (h.symm.trans ha)
    | complement i | emit i =>
      subst t
      simp only [Nat.add_zero, active] at ha hv
      exact Bool.noConfusion (ha.symm.trans hv)
    | test r i =>
      subst t
      exact (mismatch_iff _ _ _ _ _).mp hv (congrFun ha i)
    | collect r i hh =>
      subst t
      simp only [Nat.add_zero, active] at ha hv
      rw [ht l, hv, hh] at ha
      contradiction
  · intro no
    cases g with
    | neg i =>
      show readBits n T t i = false
      cases h : readBits n T t i with
      | false => rfl
      | true =>
        obtain ⟨l,hl,hv⟩ := (input_at _ _ _ _).mp h
        exact False.elim (no _ _ _ (.read i) hl hv)
    | pos i =>
      have h := no _ _ t (.complement i) rfl
      simpa [active] using h
    | row r =>
      show readBits n T t = r
      funext i
      exact Classical.byContradiction fun h =>
        no _ _ t (.test r i) rfl ((mismatch_iff _ _ _ _ _).mpr h)
    | anti i =>
      show T t i = false
      rw [ht t]
      cases h : F (readBits n T t) i with
      | false => rfl
      | true => exact False.elim (no _ _ t (.collect _ i h) rfl rfl)
    | out i =>
      have h := no _ _ t (.emit i) rfl
      simpa [active] using h

end Gate
end SubtractionMachine
