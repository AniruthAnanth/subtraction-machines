module
public import Machine.Labels

/-!
# Placing all gates on a line

Powers of two form a Sidon set. The two ends of every tape link share
one low coordinate but have different high coordinates. Every other
edge has at least one endpoint whose low coordinate is unique.
-/

@[expose] public section

namespace SubtractionMachine
open Gate

variable {k : Nat}

structure Plan (k : Nat) where
  w : Nat
  D : Nat
  slot : Gate k → Nat
  big : 24 ≤ w
  grid : w % 24 = 0
  shift : D % 24 = 0
  gap : 0 < D ∧ 2*D < w
  small : ∀ g, 2*slot g < w
  residue : ∀ g, slot g % 24 = 10
  injective : ∀ x y, slot x = slot y → x = y
  ordered : ∀ x y, level x < level y → slot x < slot y
  isolated : ∀ (F : Bits k → Bits k) u v d x y, Short F u v d →
    slot x + slot v = slot y + slot u → x = u ∧ y = v
  paired : ∀ x y, slot x = slot y + D ↔ ∃ i, x = .out (true,i) ∧ y = .neg (true,i)

private theorem power_inj {a b : Nat} (h : 2^a = 2^b) : a = b := by
  rcases Nat.lt_trichotomy a b with h1|h1|h1
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h1)) h)
  · exact h1
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h1)) h.symm)

private theorem bigger {a b c : Nat} (ha : a < c) (hb : b < c) :
    2^a + 2^b ≤ 2^c := by
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  rw [Nat.pow_succ] at h1 h2
  omega

private theorem power_pair {a b c d : Nat} (h : 2^a + 2^b = 2^c + 2^d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have same : a=c ∨ a=d ∨ b=c ∨ b=d := by
    have ha := Nat.two_pow_pos a
    have hb := Nat.two_pow_pos b
    have hc := Nat.two_pow_pos c
    have hd := Nat.two_pow_pos d
    by_cases h1 : a < c ∧ b < c
    · have := bigger h1.1 h1.2
      omega
    by_cases h2 : a < d ∧ b < d
    · have := bigger h2.1 h2.2
      omega
    by_cases h3 : c < a ∧ d < a
    · have := bigger h3.1 h3.2
      omega
    by_cases h4 : c < b ∧ d < b
    · have := bigger h4.1 h4.2
      omega
    omega
  rcases same with rfl|rfl|rfl|rfl
  · exact Or.inl ⟨rfl,power_inj (by omega)⟩
  · exact Or.inr ⟨rfl,power_inj (by omega)⟩
  · exact Or.inr ⟨power_inj (by omega),rfl⟩
  · exact Or.inl ⟨power_inj (by omega),rfl⟩

private def lift (H : Nat) (g : Gate k) : Nat := if high g then H else 0

private theorem split_sum {H : Nat} {a b : Nat} (ha : a < H) (hb : b < H)
    (x y u v : Gate k)
    (he : a + (lift H x + lift H v) = b + (lift H y + lift H u)) : a = b := by
  unfold lift at he
  split at he <;> split at he <;> split at he <;> split at he <;> omega

theorem plan_exists (k : Nat) : Nonempty (Plan k) := by
  obtain ⟨f,N,hb,hf,hl⟩ := ranks k
  let H := 2^(N+1)
  let g := fun x => 2^(f (key x))
  let slot := fun x => 24*(g x + lift H x)+10
  have hH : 2 ≤ H := by
    unfold H
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos N
    omega
  have hg (x : Gate k) : 2*g x < H := by
    have he := Nat.pow_lt_pow_right (by decide : 1 < 2) (hb (key x))
    unfold H g
    rw [Nat.pow_succ]
    omega
  have hL (x : Gate k) : lift H x ≤ H := by unfold lift; split <;> omega
  have loweq (x y : Gate k) (h : g x = g y) : key x = key y :=
    hf _ _ (power_inj h)
  have inj (x y : Gate k) (e : slot x = slot y) : x = y := by
    unfold slot at e
    have h1 := hg x
    have h2 := hg y
    have hkey : g x = g y := by unfold lift at e; split at e <;> split at e <;> omega
    refine key_inj (loweq x y hkey) ?_
    cases hx : high x <;> cases hy : high y <;> simp [lift, hx, hy] at e ⊢ <;> omega
  refine ⟨⟨24*(4*H),24*H,slot,by omega,by omega,by omega,by omega,
    ?_,?_,inj,?_,?_,?_⟩⟩
  · intro x
    have := hg x
    have := hL x
    unfold slot
    omega
  · intro x
    unfold slot
    omega
  · intro x y h
    have hx : high x = false := by
      cases he : high x with
      | false => rfl
      | true =>
        obtain ⟨i,rfl⟩ := (high_iff x).mp he
        cases y <;> simp [level] at h
    unfold slot
    cases hy : high y with
    | true =>
      have := hg x
      simp only [lift,hx,hy,↓reduceIte,Bool.false_eq_true] 
      omega
    | false =>
      have hlt : g x < g y := by
        unfold g
        rw [low_key x hx,low_key y hy]
        exact Nat.pow_lt_pow_right (by decide) (hl x y h)
      simp [lift,hx,hy]
      omega
  · intro F u v d x y hs he
    obtain ⟨_,hd,huniq⟩ := short_kind hs
    have h1 := hg x
    have h2 := hg v
    have h3 := hg y
    have h4 := hg u
    have hsum : g x + g v = g y + g u := by
      apply split_sum (H := H) (by omega) (by omega) x y u v
      unfold slot at he
      omega
    have hx : key x = key u ∧ key v = key y := by
      rcases power_pair hsum with h|h
      · exact False.elim (hd (hf _ _ h.2.symm))
      · exact ⟨hf _ _ h.1,hf _ _ h.2⟩
    rcases huniq with hu|hv
    · have ex := hu x hx.1
      subst x
      exact ⟨rfl,inj y v (by omega)⟩
    · have ey := hv y hx.2.symm
      subst y
      exact ⟨inj x u (by omega),rfl⟩
  · intro x y
    constructor
    · intro he
      have h1 := hg x
      have h2 := hg y
      unfold slot at he
      have hlift : high x = true ∧ high y = false ∧ g x = g y := by
        cases hx : high x <;> cases hy : high y <;> simp [lift,hx,hy] at he ⊢ <;> omega
      have heq := loweq x y hlift.2.2
      rw [low_key y hlift.2.1] at heq
      obtain ⟨i,rfl⟩ := (high_iff x).mp hlift.1
      exact ⟨i,rfl,heq.symm⟩
    · rintro ⟨i,rfl,rfl⟩
      simp only [slot,g,key,lift,high,↓reduceIte,Bool.false_eq_true]
      omega

end SubtractionMachine
