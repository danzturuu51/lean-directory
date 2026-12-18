import AmmMath.TickMath

open AmmMath.TickMath

/-- The ratio computed from a prefix of the factor list (bits `1 .. k-1`),
with the same bit-0 seed as `ratioAtAbsTick`. -/
private def Rl (l : List (Nat × Nat)) (a : Nat) : Nat :=
  applyBits a l (if a.testBit 0 then BIT0_FACTOR else Q64)

private theorem applyBits_append (a : Nat) :
    ∀ (l₁ l₂ : List (Nat × Nat)) (r : Nat),
      applyBits a (l₁ ++ l₂) r = applyBits a l₂ (applyBits a l₁ r) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ r; rfl
  | cons p rest ih =>
    intro l₂ r
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih l₂ _

private theorem applyBits_congr_bits {a b : Nat} :
    ∀ (l : List (Nat × Nat)) (r : Nat),
      (∀ p ∈ l, a.testBit p.1 = b.testBit p.1) →
      applyBits a l r = applyBits b l r := by
  intro l
  induction l with
  | nil => intro r _; rfl
  | cons p rest ih =>
    intro r h
    obtain ⟨i, c⟩ := p
    have hbit : a.testBit i = b.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = b.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hbit]
    exact ih _ hrest

private theorem applyBits_le (a : Nat) :
    ∀ (l : List (Nat × Nat)) (r : Nat),
      (∀ p ∈ l, p.2 ≤ Q64) → applyBits a l r ≤ r := by
  intro l
  induction l with
  | nil => intro r _; exact Nat.le_refl _
  | cons p rest ih =>
    intro r h
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits]
    refine Nat.le_trans (ih _ hrest) ?_
    split
    · unfold mulShift
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm Q64 r]
      exact Nat.mul_le_mul_left r hc
    · exact Nat.le_refl _

private theorem Rl_le_Q64 {l : List (Nat × Nat)} (hlfac : ∀ p ∈ l, p.2 ≤ Q64)
    (a : Nat) : Rl l a ≤ Q64 := by
  have hseed : (if a.testBit 0 then BIT0_FACTOR else Q64) ≤ Q64 := by
    split
    · decide
    · exact Nat.le_refl _
  unfold Rl
  exact Nat.le_trans (applyBits_le a l _ hlfac) hseed

private theorem mulShift_mono {x y c : Nat} (h : x ≤ y) :
    mulShift x c ≤ mulShift y c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem mulShift_le_of_le_Q64 {x c : Nat} (hx : x ≤ Q64) :
    mulShift x c ≤ c := by
  have heq : mulShift Q64 c = c := by
    unfold mulShift
    exact Nat.mul_div_cancel_left c (by decide)
  have hmono := mulShift_mono (c := c) hx
  omega

private theorem mulShift_gap {x y c D D' : Nat} (h : y + D ≤ x)
    (hwithin : D' * Q64 ≤ D * c) :
    mulShift y c + D' ≤ mulShift x c := by
  have hQ : 0 < Q64 := by decide
  unfold mulShift
  rw [Nat.le_div_iff_mul_le hQ]
  have h1 : (y * c / Q64 + D') * Q64 = (y * c / Q64) * Q64 + D' * Q64 := by
    rw [Nat.add_mul]
  have h2 : (y * c / Q64) * Q64 ≤ y * c := Nat.div_mul_le_self _ _
  have h3 : (y + D) * c ≤ x * c := Nat.mul_le_mul_right c h
  have h4 : (y + D) * c = y * c + D * c := Nat.add_mul y D c
  omega

/-- One binary step: if the ratio from the factor prefix for bits `< k`
drops by at least `D` between any two distinct inputs below `2^k`, and the
next factor `c` satisfies the three numeric side conditions, then the ratio
with bit `k` included drops by at least `D'` below `2^(k+1)`. -/
private theorem gapStep {l : List (Nat × Nat)} {k c D D' m : Nat}
    (hk : 1 ≤ k)
    (hgap : ∀ a b : Nat, a < b → b < 2 ^ k → Rl l b + D ≤ Rl l a)
    (hlbits : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < k)
    (hlfac : ∀ p ∈ l, p.2 ≤ Q64)
    (hm : Rl l (2 ^ k - 1) = m)
    (_hcQ : c ≤ Q64)
    (hD'D : D' ≤ D)
    (hcross : c + D' ≤ m)
    (hwithin : D' * Q64 ≤ D * c) :
    ∀ a b : Nat, a < b → b < 2 ^ (k + 1) →
      Rl (l ++ [(k, c)]) b + D' ≤ Rl (l ++ [(k, c)]) a := by
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [Nat.pow_succ]
    omega
  have hlow : ∀ x : Nat, x < 2 ^ k → Rl (l ++ [(k, c)]) x = Rl l x := by
    intro x hx
    unfold Rl
    rw [applyBits_append]
    simp [applyBits, Nat.testBit_lt_two_pow hx]
  have hhigh : ∀ x : Nat, 2 ^ k ≤ x → x < 2 ^ (k + 1) →
      Rl (l ++ [(k, c)]) x = mulShift (Rl l (x - 2 ^ k)) c := by
    intro x hx1 hx2
    have hxlt : x - 2 ^ k < 2 ^ k := by omega
    have hxeq : x = 2 ^ k + (x - 2 ^ k) := by omega
    have hseed : (if x.testBit 0 then BIT0_FACTOR else Q64) =
        (if (x - 2 ^ k).testBit 0 then BIT0_FACTOR else Q64) := by
      have hb : x.testBit 0 = (x - 2 ^ k).testBit 0 := by
        rw [congrArg (fun y => y.testBit 0) hxeq]
        exact Nat.testBit_two_pow_add_gt (by omega : 0 < k) (x - 2 ^ k)
      rw [hb]
    have hinner : applyBits x l (if x.testBit 0 then BIT0_FACTOR else Q64) =
        applyBits (x - 2 ^ k) l
          (if (x - 2 ^ k).testBit 0 then BIT0_FACTOR else Q64) := by
      rw [hseed]
      apply applyBits_congr_bits
      intro p hp
      have hpk : p.1 < k := (hlbits p hp).2
      rw [congrArg (fun y => y.testBit p.1) hxeq]
      exact Nat.testBit_two_pow_add_gt hpk (x - 2 ^ k)
    have hbit : x.testBit k = true := by
      rw [congrArg (fun y => y.testBit k) hxeq,
        Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hxlt]
      rfl
    unfold Rl
    rw [applyBits_append, hinner]
    simp [applyBits, hbit]
  intro a b hab hb
  rcases Nat.lt_or_ge b (2 ^ k) with hbLow | hbHigh
  · have haLow : a < 2 ^ k := by omega
    rw [hlow a haLow, hlow b hbLow]
    have hg := hgap a b hab hbLow
    omega
  · rcases Nat.lt_or_ge a (2 ^ k) with haLow | haHigh
    · rw [hlow a haLow, hhigh b hbHigh hb]
      have hmul : mulShift (Rl l (b - 2 ^ k)) c ≤ c :=
        mulShift_le_of_le_Q64 (Rl_le_Q64 hlfac _)
      have hma : m ≤ Rl l a := by
        rcases Nat.lt_or_ge a (2 ^ k - 1) with h | h
        · have hg := hgap a (2 ^ k - 1) h (by omega)
          rw [hm] at hg
          omega
        · have haeq : a = 2 ^ k - 1 := by omega
          rw [haeq, hm]
          exact Nat.le_refl _
      omega
    · rw [hhigh a haHigh (by omega), hhigh b hbHigh hb]
      have hg := hgap (a - 2 ^ k) (b - 2 ^ k) (by omega) (by omega)
      exact mulShift_gap hg hwithin

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have hlo' : -443636 ≤ t := hlo
  have hhi' : t' ≤ 443636 := hhi
  -- Binary induction over bits 1..18: the ratio drops by at least 3808
  -- between any two distinct absolute ticks below 2^19.
  have h1 : ∀ a b : Nat, a < b → b < 2 ^ 1 →
      Rl [] b + 922268034156544 ≤ Rl [] a := by
    intro a b hab hb
    have ha : a = 0 := by omega
    have hb1 : b = 1 := by omega
    subst ha
    subst hb1
    decide
  have h2 := gapStep (k := 1) (c := 0xfff97272373d4000) (D := 922268034156544) (D' := 922175816574886)
    (by omega) h1 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h3 := gapStep (k := 2) (c := 0xfff2e50f5f657000) (D := 922175816574886) (D' := 921991409073157)
    (by omega) h2 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h4 := gapStep (k := 3) (c := 0xffe5caca7e10f000) (D := 921991409073157) (D' := 921622704690232)
    (by omega) h3 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h5 := gapStep (k := 4) (c := 0xffcb9843d60f7000) (D := 921622704690232) (D' := 920885738200089)
    (by omega) h4 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h6 := gapStep (k := 5) (c := 0xff973b41fa98e800) (D := 920885738200089) (D' := 919413572672487)
    (by omega) h5 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h7 := gapStep (k := 6) (c := 0xff2ea16466c9b000) (D := 919413572672487) (D' := 916476298246639)
    (by omega) h6 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h8 := gapStep (k := 7) (c := 0xfe5dee046a9a3800) (D := 916476298246639) (D' := 910629870777061)
    (by omega) h7 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h9 := gapStep (k := 8) (c := 0xfcbe86c7900bb000) (D := 910629870777061) (D' := 899048665310448)
    (by omega) h8 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h10 := gapStep (k := 9) (c := 0xf987a7253ac65800) (D := 899048665310448) (D' := 876326243452057)
    (by omega) h9 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h11 := gapStep (k := 10) (c := 0xf3392b0822bb6000) (D := 876326243452057) (D' := 832589734691674)
    (by omega) h10 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h12 := gapStep (k := 11) (c := 0xe7159475a2caf000) (D := 832589734691674) (D' := 751556301430952)
    (by omega) h11 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h13 := gapStep (k := 12) (c := 0xd097f3bdfd2f2000) (D := 751556301430952) (D' := 612382057345698)
    (by omega) h12 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h14 := gapStep (k := 13) (c := 0xa9f746462d9f8000) (D := 612382057345698) (D' := 406578427141530)
    (by omega) h13 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h15 := gapStep (k := 14) (c := 0x70d869a156f31c00) (D := 406578427141530) (D' := 179220662916285)
    (by omega) h14 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h16 := gapStep (k := 15) (c := 0x31be135f97ed3200) (D := 179220662916285) (D' := 34823753120850)
    (by omega) h15 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h17 := gapStep (k := 16) (c := 0x9aa508b5b85a500) (D := 34823753120850) (D' := 1314772364715)
    (by omega) h16 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h18 := gapStep (k := 17) (c := 0x5d6af8dedc582c) (D := 1314772364715) (D' := 1874133615)
    (by omega) h17 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have h19 := gapStep (k := 18) (c := 0x2216e584f5fa) (D := 1874133615) (D' := 3808)
    (by omega) h18 (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have hgap : ∀ a b : Nat, a < b → b ≤ 443636 →
      ratioAtAbsTick b + 3808 ≤ ratioAtAbsTick a := by
    intro a b hab hb
    exact h19 a b hab (by omega)
  have hr0 : ratioAtAbsTick 0 = Q64 := rfl
  have hratio_lt_Q64 : ∀ a : Nat, 1 ≤ a → a ≤ 443636 →
      ratioAtAbsTick a + 3808 ≤ Q64 := by
    intro a ha1 ha2
    have hg := hgap 0 a ha1 ha2
    omega
  by_cases ht' : t' ≤ 0
  · -- Both ticks non-positive: larger tick, smaller absolute value.
    have hnat : t'.natAbs < t.natAbs := by omega
    have hbnd : t.natAbs ≤ 443636 := by omega
    have hg := hgap t'.natAbs t.natAbs hnat hbnd
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega : ¬ 0 < t), ite_eq_right (by omega : ¬ 0 < t')]
    omega
  · have ht'pos : 0 < t' := by omega
    by_cases ht : 0 < t
    · -- Both ticks positive: ratio drops, so its reciprocal rises.
      have hnat : t.natAbs < t'.natAbs := by omega
      have hbnd : t'.natAbs ≤ 443636 := by omega
      have hg := hgap t.natAbs t'.natAbs hnat hbnd
      have haQ := hratio_lt_Q64 t.natAbs (by omega) (by omega)
      have hAge : Q64 - 1 ≤ sqrtPriceAtTick t :=
        (sqrt_price_at_tick_well_defined t).2.2.2.2 ht
      have hypos : 0 < ratioAtAbsTick t'.natAbs :=
        (sqrt_price_at_tick_well_defined t').1
      unfold sqrtPriceAtTick at hAge ⊢
      rw [ite_eq_left ht] at hAge
      rw [ite_eq_left ht, ite_eq_left ht'pos]
      refine Nat.lt_of_not_ge fun hBA => ?_
      have hAx : (U128_MAX / ratioAtAbsTick t.natAbs) *
          ratioAtAbsTick t.natAbs ≤ U128_MAX :=
        Nat.div_mul_le_self _ _
      have hB : U128_MAX < ((U128_MAX / ratioAtAbsTick t'.natAbs) + 1) *
          ratioAtAbsTick t'.natAbs :=
        (Nat.div_lt_iff_lt_mul hypos).mp (Nat.lt_succ_self _)
      have h3 : ((U128_MAX / ratioAtAbsTick t'.natAbs) + 1) *
            ratioAtAbsTick t'.natAbs =
          (U128_MAX / ratioAtAbsTick t'.natAbs) *
            ratioAtAbsTick t'.natAbs + ratioAtAbsTick t'.natAbs := by
        rw [Nat.add_mul, Nat.one_mul]
      have h4 : (U128_MAX / ratioAtAbsTick t.natAbs) *
            (ratioAtAbsTick t'.natAbs + 1) ≤
          (U128_MAX / ratioAtAbsTick t.natAbs) *
            ratioAtAbsTick t.natAbs :=
        Nat.mul_le_mul_left _ (by omega)
      have h5 : (U128_MAX / ratioAtAbsTick t.natAbs) *
            (ratioAtAbsTick t'.natAbs + 1) =
          (U128_MAX / ratioAtAbsTick t.natAbs) *
            ratioAtAbsTick t'.natAbs +
            (U128_MAX / ratioAtAbsTick t.natAbs) := by
        rw [Nat.mul_add, Nat.mul_one]
      have h6 : (U128_MAX / ratioAtAbsTick t'.natAbs) *
            ratioAtAbsTick t'.natAbs ≤
          (U128_MAX / ratioAtAbsTick t.natAbs) *
            ratioAtAbsTick t'.natAbs :=
        Nat.mul_le_mul_right _ hBA
      omega
    · -- Crossing zero: non-positive side is at most Q64, positive side
      -- is strictly above Q64.
      have ht0 : t ≤ 0 := by omega
      have hsqrt_t : sqrtPriceAtTick t ≤ Q64 :=
        (sqrt_price_at_tick_well_defined t).2.2.2.1 ht0
      have hypos : 0 < ratioAtAbsTick t'.natAbs :=
        (sqrt_price_at_tick_well_defined t').1
      have hyQ := hratio_lt_Q64 t'.natAbs (by omega) (by omega)
      have hgt : Q64 < sqrtPriceAtTick t' := by
        unfold sqrtPriceAtTick
        rw [ite_eq_left ht'pos]
        have hle : Q64 + 1 ≤ U128_MAX / ratioAtAbsTick t'.natAbs := by
          rw [Nat.le_div_iff_mul_le hypos]
          have hmul : (Q64 + 1) * ratioAtAbsTick t'.natAbs ≤
              (Q64 + 1) * (Q64 - 3808) :=
            Nat.mul_le_mul_left _ (by omega)
          have hnum : (Q64 + 1) * (Q64 - 3808) ≤ U128_MAX := by decide
          omega
        omega
      omega
