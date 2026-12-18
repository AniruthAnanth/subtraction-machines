module
public import Machine.Fill

/-!
# From connections to legal subtractions

Every short connection contributes a fixed move. Every tape connection
contributes the same varying move w*n-D. Between reserved sites, these
moves give precisely the prescribed connections.
-/

@[expose] public section

namespace SubtractionMachine.Plan
open Gate

variable {k : Nat} (P : Plan k)

def implements (F : Bits k → Bits k) (s : Nat) : Prop :=
  ∃ u v d, Short F u v d ∧ s+P.slot u = P.w*d+P.slot v

noncomputable def fixed (F : Bits k → Bits k) : List Nat := by
  classical
  exact (List.range P.w).filter fun s => decide (0 < s ∧ (P.clean s ∨ P.implements F s))

noncomputable def game (F : Bits k → Bits k) (n : Nat) : List Nat :=
  (P.w*n-P.D) :: P.fixed F

theorem fixed_iff {s : Nat} {F : Bits k → Bits k} :
    s ∈ P.fixed F ↔ s < P.w ∧ 0 < s ∧ (P.clean s ∨ P.implements F s) := by
  classical
  simp [fixed]

theorem fixed_nodup (F : Bits k → Bits k) : (P.fixed F).Nodup := by
  classical
  exact List.nodup_range.filter _

theorem long_gt {n : Nat} (hn : 2 ≤ n) : P.w < P.w*n-P.D := by
  have := Nat.mul_le_mul_left P.w hn
  have := P.gap
  omega

theorem positive {n s : Nat} {F : Bits k → Bits k} (hn : 2 ≤ n) (hs : s ∈ P.game F n) :
    0 < s := by
  rcases List.mem_cons.mp hs with h|h
  · have := P.long_gt hn
    omega
  · exact (P.fixed_iff.mp h).2.1

theorem block_inj {t r i j : Nat} (hi : i < P.w) (hj : j < P.w)
    (he : P.w*t+i = P.w*r+j) : t = r ∧ i = j := by
  have h0 : 0 < P.w := by omega
  have ht := congrArg (fun x => x / P.w) he
  simp only [Nat.mul_add_div h0, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj,
    Nat.add_zero] at ht
  exact ⟨ht, by subst t; omega⟩

private theorem no_clean {a b l t s : Nat} (ha : P.reserved a) (hb : P.reserved b)
    (hs : s < P.w) (h : P.clean s)
    (he : P.w*l+a+s = P.w*t+b) : False := by
  obtain ⟨h0,h1⟩ := h a b ha hb
  have := P.reserved_small ha
  have := P.reserved_small hb
  by_cases h' : a+s < P.w
  · obtain ⟨_,h2⟩ := P.block_inj h' (by omega : b < P.w) (t := l) (r := t) (by omega)
    exact h0 h2
  · have he' : P.w*(l+1)+(a+s-P.w) = P.w*t+b := by rw [Nat.mul_succ]; omega
    obtain ⟨_,h2⟩ := P.block_inj (by omega) (by omega) he'
    omega

private theorem short_sites {F : Bits k → Bits k} {a b : Nat} {u v : Gate k}
    {d : Nat} (ha : P.reserved a) (hb : P.reserved b)
    (hs : Short F u v d) (he : a+P.slot v = b+P.slot u) :
    P.slot u = a ∧ P.slot v = b := by
  have hu := P.residue u
  have hv := P.residue v
  have hne : P.slot u ≠ P.slot v :=
    fun e => (short_kind hs).2.1 (congrArg key (P.injective u v e))
  rcases ha with ha|⟨x,rfl⟩ <;> rcases hb with hb|⟨y,rfl⟩
  · have := mark_small ha
    have := mark_small hb
    omega
  · have := mark_small ha
    have := P.residue y
    omega
  · have := P.residue x
    have := mark_small hb
    omega
  · obtain ⟨rfl,rfl⟩ := P.isolated F u v d x y hs he
    exact ⟨rfl,rfl⟩

private theorem long_sites {a b : Nat} (ha : P.reserved a) (hb : P.reserved b)
    (he : a = b+P.D) : ∃ i, P.slot (.out (true,i)) = a ∧ P.slot (.neg (true,i)) = b := by
  have := P.shift
  have := P.gap
  rcases ha with ha|⟨x,rfl⟩ <;> rcases hb with hb|⟨y,rfl⟩
  · have := mark_small ha
    omega
  · have := mark_small ha
    omega
  · have := P.residue x
    have := mark_small hb
    omega
  · obtain ⟨i,rfl,rfl⟩ := (P.paired x y).mp he
    exact ⟨i,rfl,rfl⟩

theorem decode {F : Bits k → Bits k} {n a b l t s : Nat} (hn : 2 ≤ n)
    (ha : P.reserved a) (hb : P.reserved b)
    (hs : s ∈ P.game F n) (he : P.w*l+a+s = P.w*t+b) :
    ∃ x y d, P.slot x = a ∧ P.slot y = b ∧ Edge F n x y d ∧ l+d=t := by
  have ha' := P.reserved_small ha
  have hb' := P.reserved_small hb
  rcases List.mem_cons.mp hs with h|h
  · have := P.long_gt hn
    have := P.gap
    have he' : P.w*(l+n)+a = P.w*t+(b+P.D) := by rw [Nat.mul_add]; omega
    obtain ⟨ht,hb0⟩ := P.block_inj (by omega) (by omega) he'
    obtain ⟨i,hx,hy⟩ := P.long_sites ha hb hb0
    exact ⟨_,_,_,hx,hy,.read (true,i),ht⟩
  · obtain ⟨hlt,_,clean|wire⟩ := P.fixed_iff.mp h
    · exact False.elim (P.no_clean ha hb hlt clean he)
    · obtain ⟨u,v,d,huv,e⟩ := wire
      have := P.small u
      have := P.small v
      have he' : P.w*(l+d)+(a+P.slot v) = P.w*t+(b+P.slot u) := by
        rw [Nat.mul_add]
        omega
      obtain ⟨ht,hb0⟩ := P.block_inj (by omega) (by omega) he'
      obtain ⟨hx,hy⟩ := P.short_sites ha hb huv hb0
      exact ⟨u,v,d,hx,hy,(edge_iff _ _ _ _ _).mpr (Or.inl huv),ht⟩

theorem encode {F : Bits k → Bits k} {n l t d : Nat} {u v : Gate k}
    (hn : 2 ≤ n) (he : Edge F n u v d) (ht : l+d=t) :
    ∃ s ∈ P.game F n, P.w*l+P.slot u+s = P.w*t+P.slot v := by
  subst t
  rw [Nat.mul_add]
  rcases (edge_iff _ _ _ _ _).mp he with hs|⟨rfl,i,rfl,rfl⟩
  · have bounds : P.slot u < P.w*d + P.slot v ∧ P.w*d + P.slot v < P.w + P.slot u := by
      have := P.small u
      have := P.small v
      rcases (short_kind hs).1 with ⟨rfl,h⟩|⟨rfl,h⟩
      · have := P.ordered u v h
        rw [Nat.mul_zero]
        omega
      · have := P.ordered v u h
        rw [Nat.mul_one]
        omega
    let s := P.w*d+P.slot v-P.slot u
    refine ⟨s,List.mem_cons.mpr (Or.inr (P.fixed_iff.mpr ?_)),?_⟩
    · unfold s
      exact ⟨by omega,by omega,Or.inr ⟨u,v,d,hs,by omega⟩⟩
    · unfold s
      omega
  · refine ⟨_,List.mem_cons_self,?_⟩
    have h := (P.paired (.out (true,i)) (.neg (true,i))).mpr ⟨i,rfl,rfl⟩
    have := P.long_gt hn
    omega

end SubtractionMachine.Plan
