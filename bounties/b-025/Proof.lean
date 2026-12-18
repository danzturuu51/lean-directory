import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hS : p.shares = 0
  · -- First deposit: reserves were empty, so the new pool holds exactly
    -- (a0, a1) against m = Nat.sqrt (a0 * a1) shares, and burning all m
    -- shares pays m * a / m ≤ a (also correct when m = 0).
    obtain ⟨hr0, hr1⟩ := hempty hS
    simp only [addLiq, removeLiq, hS, ite_true, Nat.min_self, hr0, hr1,
      Nat.zero_add]
    constructor
    · apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
    · apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
  · -- Later deposit: m = min (a0 * shares / r0) (a1 * shares / r1).
    -- Key bounds: m * r0 ≤ a0 * shares and m * r1 ≤ a1 * shares, since
    -- m ≤ a * shares / r implies m * r ≤ a * shares (and if r = 0 then
    -- the division is 0, so m = 0). Then
    -- m * (r + a) = m * r + m * a ≤ shares * a + m * a = (shares + m) * a,
    -- so the payout m * (r + a) / (shares + m) ≤ a.
    simp only [addLiq, removeLiq, hS, ite_false]
    generalize hm_def : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hm_le0 : m ≤ a0 * p.shares / p.r0 := by
      rw [← hm_def]; exact Nat.min_le_left _ _
    have hm_le1 : m ≤ a1 * p.shares / p.r1 := by
      rw [← hm_def]; exact Nat.min_le_right _ _
    have hm0 : m * p.r0 ≤ a0 * p.shares := by
      by_cases hr0 : p.r0 = 0
      · have hm_le := hm_le0
        rw [hr0] at hm_le
        simp at hm_le
        simp [hm_le]
      · calc m * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 :=
            Nat.mul_le_mul hm_le0 (Nat.le_refl _)
          _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
    have hm1 : m * p.r1 ≤ a1 * p.shares := by
      by_cases hr1 : p.r1 = 0
      · have hm_le := hm_le1
        rw [hr1] at hm_le
        simp at hm_le
        simp [hm_le]
      · calc m * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 :=
            Nat.mul_le_mul hm_le1 (Nat.le_refl _)
          _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (by omega)
    rw [hmin]
    constructor
    · apply Nat.div_le_of_le_mul
      calc m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add _ _ _
        _ ≤ a0 * p.shares + m * a0 := Nat.add_le_add_right hm0 _
        _ = (p.shares + m) * a0 := by
            rw [Nat.add_mul, Nat.mul_comm a0 p.shares]
    · apply Nat.div_le_of_le_mul
      calc m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add _ _ _
        _ ≤ a1 * p.shares + m * a1 := Nat.add_le_add_right hm1 _
        _ = (p.shares + m) * a1 := by
            rw [Nat.add_mul, Nat.mul_comm a1 p.shares]
