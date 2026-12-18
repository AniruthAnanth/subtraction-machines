module
public import Machine.Logic

/-!
# Labeling a finite table

The number of gates is finite even with one row for every bit pattern.
Assign distinct integer ranks that respect the order of the five levels.
-/

@[expose] public section

namespace SubtractionMachine.Gate

variable {k : Nat}

def level : Gate k → Nat
  | .neg _ => 0
  | .pos _ => 1
  | .row _ => 2
  | .anti _ => 3
  | .out _ => 4

private def ports (k : Nat) : List (Port k) :=
  ((List.finRange k).map (Prod.mk false)) ++ ((List.finRange k).map (Prod.mk true))

private theorem has_port (i : Port k) : i ∈ ports k := by
  obtain ⟨b,i⟩ := i
  cases b <;> simp [ports, List.mem_finRange]

private def patterns : List (Port k) → List (Bits k)
  | [] => [fun _ => false]
  | i::is => (patterns is).flatMap fun f =>
    [fun j => if i = j then false else f j, fun j => if i = j then true else f j]

private theorem has_extension (r : Bits k) (is : List (Port k)) :
    ∃ f ∈ patterns is, ∀ i ∈ is, f i = r i := by
  induction is with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons i is ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨fun j => if i = j then r i else f j, ?_, ?_⟩
    · rw [patterns]
      refine List.mem_flatMap.mpr ⟨f,hf,?_⟩
      cases h : r i <;> simp
    · intro j hj
      by_cases h : i = j
      · subst j; simp
      · have hj' := (List.mem_cons.mp hj).resolve_left (Ne.symm h)
        simp [h, he j hj']

private theorem has_pattern (r : Bits k) : r ∈ patterns (ports k) := by
  obtain ⟨f,hf,he⟩ := has_extension r (ports k)
  have e : f = r := funext fun i => he i (has_port i)
  exact e ▸ hf

private def gates (k : Nat) : List (Gate k) :=
  (ports k).map neg ++ (ports k).map pos ++ (patterns (ports k)).map row ++
    (ports k).map anti ++ (ports k).map out

private theorem has_gate (g : Gate k) : g ∈ gates k := by
  cases g <;> simp [gates, has_port, has_pattern]

theorem ranks (k : Nat) :
    ∃ (f : Gate k → Nat) (N : Nat), (∀ g, f g < N) ∧
      (∀ x y, f x = f y → x = y) ∧ (∀ x y, level x < level y → f x < f y) := by
  classical
  let l := gates k
  let m := l.length
  let j := fun g => l.idxOf g
  let f := fun g => m * level g + j g
  have hj (g : Gate k) : j g < m := List.idxOf_lt_length_of_mem (has_gate g)
  have hi (x y : Gate k) (h : j x = j y) : x = y := by
    have hx : l[j x]'(hj x) = x := List.getElem_idxOf (hj x)
    have hy : l[j y]'(hj y) = y := List.getElem_idxOf (hj y)
    rw [← hx, ← hy]
    simp only [h]
  have hlt (x y : Gate k) (h : level x < level y) : f x < f y := by
    have hz := Nat.mul_le_mul_left m h
    rw [Nat.mul_succ] at hz
    have := hj x
    unfold f
    omega
  refine ⟨f,m*5,?_,?_,hlt⟩
  · intro g
    have he : level g < 5 := by cases g <;> simp [level]
    have hz := Nat.mul_le_mul_left m he
    rw [Nat.mul_succ] at hz
    have := hj g
    unfold f
    omega
  · intro x y h
    rcases Nat.lt_trichotomy (level x) (level y) with lt | eq | gt
    · exact False.elim ((Nat.ne_of_lt (hlt _ _ lt)) h)
    · apply hi
      unfold f at h
      rw [eq] at h
      exact Nat.add_left_cancel h
    · exact False.elim ((Nat.ne_of_lt (hlt _ _ gt)) h.symm)

/-- A tape output is paired with the corresponding negated tape input. -/
def key : Gate k → Gate k
  | .out (true,i) => .neg (true,i)
  | g => g

def high : Gate k → Bool
  | .out (true,_) => true
  | _ => false

theorem low_key (g : Gate k) (h : high g = false) : key g = g := by
  match g with
  | .out (true,_) => contradiction
  | .out (false,_) | .neg _ | .pos _ | .row _ | .anti _ => rfl

theorem high_iff (g : Gate k) : high g = true ↔ ∃ i, g = .out (true,i) := by
  cases g with
  | out p => obtain ⟨b,i⟩ := p; cases b <;> simp [high]
  | _ => simp [high]

theorem key_inj {x y : Gate k} (he : key x = key y) (hh : high x = high y) : x = y := by
  cases e : high y with
  | false => rwa [low_key x (hh.trans e), low_key y e] at he
  | true =>
    obtain ⟨i,rfl⟩ := (high_iff x).mp (hh.trans e)
    obtain ⟨j,rfl⟩ := (high_iff y).mp e
    simp [key] at he
    rw [he]

def single (u : Gate k) : Prop := ∀ x, key x = key u → x = u

private theorem ordinary (u : Gate k) (h : level u ≠ 0) (h' : high u = false) :
    single u := by
  intro x he
  rw [low_key u h'] at he
  cases hx : high x with
  | false => rwa [low_key x hx] at he
  | true =>
    obtain ⟨i,rfl⟩ := (high_iff x).mp hx
    subst u
    exact False.elim (h rfl)

def Short (F : Bits k → Bits k) (u v : Gate k) (d : Nat) : Prop :=
  Edge F 2 u v d ∧ d < 2

theorem short_kind {F : Bits k → Bits k} {u v : Gate k} {d : Nat}
    (h : Short F u v d) :
    ((d=0 ∧ level u < level v) ∨ (d=1 ∧ level v < level u)) ∧
      key u ≠ key v ∧ (single u ∨ single v) := by
  obtain ⟨e,hd⟩ := h
  cases e with
  | read p =>
    obtain ⟨b,i⟩ := p
    cases b
    · exact ⟨Or.inr ⟨rfl, by simp [level]⟩, by simp [key], Or.inl (ordinary _ (by simp [level]) rfl)⟩
    · exact False.elim ((Nat.lt_irrefl 2) hd)
  | complement i =>
    exact ⟨Or.inl ⟨rfl, by simp [level]⟩, by simp [key], Or.inr (ordinary _ (by simp [level]) rfl)⟩
  | test r i =>
    refine ⟨Or.inl ⟨rfl, ?_⟩, ?_, Or.inr (ordinary _ (by simp [level]) rfl)⟩
    · unfold mismatch; split <;> simp [level]
    · unfold mismatch; split <;> simp [key]
  | collect r i hh =>
    exact ⟨Or.inl ⟨rfl, by simp [level]⟩, by simp [key], Or.inr (ordinary _ (by simp [level]) rfl)⟩
  | emit i =>
    obtain ⟨b,i⟩ := i
    refine ⟨Or.inl ⟨rfl, by simp [level]⟩, ?_, Or.inl (ordinary _ (by simp [level]) rfl)⟩
    cases b <;> simp [key]

theorem edge_iff (F : Bits k → Bits k) (n : Nat) (u v : Gate k) (d : Nat) :
    Edge F n u v d ↔ Short F u v d ∨
      (d = n ∧ ∃ i, u = .out (true,i) ∧ v = .neg (true,i)) := by
  constructor
  · intro h
    cases h with
    | read i =>
      obtain ⟨b,i⟩ := i
      cases b
      · exact Or.inl ⟨.read _,by simp [delay]⟩
      · exact Or.inr ⟨rfl,i,rfl,rfl⟩
    | complement i => exact Or.inl ⟨.complement i,by simp⟩
    | test r i => exact Or.inl ⟨.test r i,by simp⟩
    | collect r i hh => exact Or.inl ⟨.collect r i hh,by simp⟩
    | emit i => exact Or.inl ⟨.emit i,by simp⟩
  · rintro (⟨he,hd⟩|⟨rfl,i,rfl,rfl⟩)
    · cases he with
      | read i =>
        obtain ⟨b,i⟩ := i
        cases b
        · exact .read _
        · exact False.elim ((Nat.lt_irrefl 2) hd)
      | complement i => exact .complement i
      | test r i => exact .test r i
      | collect r i hh => exact .collect r i hh
      | emit i => exact .emit i
    · exact .read _

end SubtractionMachine.Gate
