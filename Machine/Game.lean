module
public import Machine.Wiring

/-!
# Exact simulation

The support test uses the permanent markers and the states of the NOR gates.
No heap below the first legal subtraction receives a prescribed outcome.
-/

@[expose] public section

namespace SubtractionMachine.Plan
open Gate

variable {k : Nat} (P : Plan k)

def occupied (n : Nat) (T : Nat → Bits k) (t i : Nat) : Prop :=
  marker i ∨ ∃ g, P.slot g = i ∧ active n T t g

def loss (n : Nat) (T : Nat → Bits k) (x : Nat) : Prop :=
  P.occupied n T (x/P.w) (x%P.w)

def output (i : Port k) : Nat := P.slot (.out i)

theorem at_block {n : Nat} {T : Nat → Bits k} (t : Nat) {i : Nat} (hi : i < P.w) :
    P.loss n T (P.w*t+i) ↔ P.occupied n T t i := by
  have h0 : 0 < P.w := by omega
  simp [loss,Nat.mul_add_div h0,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]

theorem support {n : Nat} {T : Nat → Bits k} {t i : Nat} (h : P.occupied n T t i) :
    P.reserved i := by
  rcases h with h|⟨g,he,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨g,he⟩

theorem gate_iff {n t : Nat} {T : Nat → Bits k} (g : Gate k) :
    P.occupied n T t (P.slot g) ↔ active n T t g := by
  constructor
  · rintro (hm|⟨x,he,h⟩)
    · exact False.elim (P.mark_slot g hm)
    · rwa [P.injective x g he] at h
  · exact fun h => Or.inr ⟨g,rfl,h⟩

theorem readout (n : Nat) (T : Nat → Bits k) : ReadsOut P.w P.output T (P.loss n T) := by
  intro t i
  have := P.small (.out i)
  rw [output,P.at_block t (by omega),P.gate_iff]
  rfl

private theorem from_earlier {n x : Nat} {T : Nat → Bits k} {t i : Nat}
    {F : Bits k → Bits k} (hn : 2 ≤ n) (hT : IsTrace F n T)
    (h : P.occupied n T t i)
    (hs : x ∈ P.game F n) (hx : x ≤ P.w*t+i) :
    ¬ P.loss n T (P.w*t+i-x) := by
  let prev := P.w*t+i-x
  intro hL
  change P.occupied n T (prev/P.w) (prev%P.w) at hL
  have he : P.w*(prev/P.w)+prev%P.w+x = P.w*t+i := by
    rw [Nat.div_add_mod]
    unfold prev
    omega
  obtain ⟨u,v,d,hu,hv,edge,eq⟩ := P.decode hn (P.support hL) (P.support h) hs he
  have hv' : active n T t v := (P.gate_iff v).mp (by rwa [hv])
  have hu' : active n T (prev/P.w) u := (P.gate_iff u).mp (by rwa [hu])
  exact (nor hT t v).mp hv' u d _ edge eq hu'

private theorem no_option_loses {n t i : Nat} {T : Nat → Bits k} {F : Bits k → Bits k}
    (hn : 2 ≤ n) (hT : IsTrace F n T) (hi : i < P.w)
    (h : ∀ s ∈ P.game F n, s ≤ P.w*t+i → ¬ P.loss n T (P.w*t+i-s)) :
    P.occupied n T t i := by
  by_cases hr : P.reserved i
  · rcases hr with hm|⟨v,rfl⟩
    · exact Or.inl hm
    apply (P.gate_iff v).mpr
    apply (nor hT t v).mpr
    intro u d l he hl hu
    obtain ⟨s,hs,eq⟩ := P.encode hn he hl
    apply h s hs (by omega)
    have hsmall := P.small u
    rw [← eq, Nat.add_sub_cancel,P.at_block l (by omega),P.gate_iff]
    exact hu
  · obtain ⟨a,ha,hlt,hc⟩ := P.cover hi hr
    have hs : i-a ∈ P.game F n :=
      List.mem_cons.mpr (Or.inr (P.fixed_iff.mpr ⟨by omega,by omega,Or.inl hc⟩))
    apply False.elim
    apply h (i-a) hs (by omega)
    rw [show P.w*t+i-(i-a) = P.w*t+a by omega,P.at_block t (by omega)]
    exact Or.inl ha

theorem valid {F : Bits k → Bits k} {n : Nat} {T : Nat → Bits k}
    (hn : 2 ≤ n) (ht : IsTrace F n T) : IsOutcome (P.game F n) (P.loss n T) := by
  intro x
  have h0 := P.big
  have split (t i : Nat) (hi : i < P.w) :
      P.loss n T (P.w*t+i) ↔
      ∀ s ∈ P.game F n, s ≤ P.w*t+i → ¬ P.loss n T (P.w*t+i-s) := by
    rw [P.at_block t hi]
    exact ⟨fun ho _ => P.from_earlier hn ht ho,P.no_option_loses hn ht hi⟩
  simpa only [Nat.div_add_mod] using split (x/P.w) (x%P.w) (Nat.mod_lt _ (by omega))

theorem identify {F : Bits k → Bits k} {n : Nat} {T : Nat → Bits k}
    {L : Nat → Prop} (hn : 2 ≤ n) (ht : IsTrace F n T) (hl : IsOutcome (P.game F n) L) :
    L = P.loss n T := by
  funext x
  apply propext
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [hl x,P.valid hn ht x]
    constructor
    · intro h s hs hx hv
      exact h s hs hx ((ih (x-s) (by have := P.positive hn hs; omega)).mpr hv)
    · intro h s hs hx hv
      exact h s hs hx ((ih (x-s) (by have := P.positive hn hs; omega)).mp hv)

end SubtractionMachine.Plan
