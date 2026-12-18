module
public import Machine.Plan

/-!
# Filling the unused heaps

Offsets 0, 1 and 4 are permanent losses in every block. A filler
is a short move which never links two reserved offsets, even across
a block boundary. A small modular calculation proves complete coverage.
-/

@[expose] public section

namespace SubtractionMachine

def marker (i : Nat) : Prop := i = 0 ∨ i = 1 ∨ i = 4

namespace Plan
variable {k : Nat} (P : Plan k)

def reserved (i : Nat) : Prop := marker i ∨ ∃ x, P.slot x = i

def clean (s : Nat) : Prop :=
  ∀ i j, P.reserved i → P.reserved j → i+s ≠ j ∧ i+s ≠ P.w+j

theorem mark_small {i : Nat} (hi : marker i) : i ≤ 4 := by unfold marker at hi; omega

theorem reserved_small {i : Nat} (hi : P.reserved i) : 2*i < P.w := by
  rcases hi with h|⟨g,rfl⟩
  · have := mark_small h
    have := P.big
    omega
  · exact P.small g

theorem mark_slot (x : Gate k) : ¬ marker (P.slot x) := by
  intro h
  have := mark_small h
  have := P.residue x
  omega

/-- Every possible collision has a residue in this list. -/
private def unsafeRem (s : Nat) : Prop :=
  s%24=0 ∨ s%24=1 ∨ s%24=3 ∨ s%24=4 ∨ s%24=6 ∨ s%24=9 ∨ s%24=10 ∨
  s%24=14 ∨ s%24=15 ∨ s%24=18 ∨ s%24=20 ∨ s%24=21 ∨ s%24=23

private instance (s : Nat) : Decidable (unsafeRem s) := by
  unfold unsafeRem
  infer_instance

private theorem clean_mod {s : Nat} (h : ¬ unsafeRem s) : P.clean s := by
  intro i j hi hj
  have := P.grid
  unfold unsafeRem at h
  rcases hi with hi|⟨x,rfl⟩ <;> rcases hj with hj|⟨y,rfl⟩
  · unfold marker at hi hj
    omega
  · have := P.residue y
    unfold marker at hi
    omega
  · have := P.residue x
    unfold marker at hj
    omega
  · have := P.residue x
    have := P.residue y
    omega

/-- The three small markers together cover every other residue class. -/
private theorem cover_mod {i : Nat} (hn : i%24 ≠ 0) (hm : i%24 ≠ 1)
    (hp : i%24 ≠ 4) (hg : i%24 ≠ 10) :
    ∃ a, marker a ∧ a < i ∧ ¬ unsafeRem (i-a) := by
  have check : ∀ r : Fin 24, r.val = 0 ∨ r.val = 1 ∨ r.val = 4 ∨ r.val = 10 ∨
      (0 < r.val ∧ ¬ unsafeRem r.val) ∨ (1 < r.val ∧ ¬ unsafeRem (r.val-1)) ∨
      (4 < r.val ∧ ¬ unsafeRem (r.val-4)) := by decide +kernel
  have hc := check ⟨i%24,Nat.mod_lt _ (by decide)⟩
  simp only at hc
  rcases hc with a|a|a|a|ha|ha|ha
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨0,Or.inl rfl,by omega,by simpa [unsafeRem] using ha.2⟩
  · refine ⟨1,Or.inr (Or.inl rfl),by omega,?_⟩
    have := ha.2
    unfold unsafeRem at this ⊢
    omega
  · refine ⟨4,Or.inr (Or.inr rfl),by omega,?_⟩
    have := ha.2
    unfold unsafeRem at this ⊢
    omega

private theorem nonzero_special {i : Nat} (hi : i < P.w) (hr : ¬ P.reserved i)
    (hc : i%24 = 1 ∨ i%24 = 4 ∨ i%24 = 10) : P.clean i := by
  intro a b ha hb
  have := P.grid
  have := P.reserved_small hb
  have hm : ¬ marker i := fun h => hr (Or.inl h)
  unfold marker at hm
  rcases ha with ha|⟨x,rfl⟩ <;> rcases hb with hb|⟨y,rfl⟩
  · unfold marker at ha hb
    omega
  · have := P.residue y
    have hne : P.slot y ≠ i := fun e => hr (Or.inr ⟨y,e⟩)
    unfold marker at ha
    omega
  · have := P.residue x
    unfold marker at hb
    omega
  · have := P.residue x
    have := P.residue y
    omega

private theorem zero_special {i : Nat} (hi : i < P.w) (hp : 0 < i)
    (hr : i%24 = 0) : P.clean (i-1) := by
  intro a b ha hb
  have := P.grid
  rcases ha with ha|⟨x,rfl⟩ <;> rcases hb with hb|⟨y,rfl⟩
  · unfold marker at ha hb
    omega
  · have := P.residue y
    unfold marker at ha
    omega
  · have := P.residue x
    unfold marker at hb
    omega
  · have := P.residue x
    have := P.residue y
    omega

theorem cover {i : Nat} (hi : i < P.w) (hr : ¬ P.reserved i) :
    ∃ a, marker a ∧ a < i ∧ P.clean (i-a) := by
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun he => hr (Or.inl (Or.inl he))
  by_cases hz : i%24 = 0
  · exact ⟨1,Or.inr (Or.inl rfl),by omega,P.zero_special hi hi0 hz⟩
  by_cases hs : i%24 = 1 ∨ i%24 = 4 ∨ i%24 = 10
  · exact ⟨0,Or.inl rfl,hi0,P.nonzero_special hi hr hs⟩
  obtain ⟨a,ha,hl,hc⟩ := cover_mod hz (by omega) (by omega) (by omega)
  exact ⟨a,ha,hl,P.clean_mod hc⟩

end Plan
end SubtractionMachine
