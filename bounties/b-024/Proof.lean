import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  generalize haddr : effectiveAddr (s.regs.get dst) off = addr
  rw [haddr] at writable sameAddr
  have hrange : s.regions.containsRange addr w.bytes = true := by
    unfold RegionTable.containsWritable at writable
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at writable ⊢
    obtain ⟨r, hr, hcond⟩ := writable
    refine ⟨r, hr, ?_⟩
    cases hdata : r.isData <;> cases hw : r.writable <;>
      cases hcontains : r.contains addr w.bytes <;> simp [hdata, hw, hcontains] at hcond ⊢
  have hst : step (.stx w dst off src) s =
      { s with
        mem := writeByWidth s.mem addr (s.regs.get src % 2 ^ (w.bytes * 8)) w,
        pc := s.pc + 1 } := by
    simp [step, writable, haddr, -RegFile.get]
  have hld : step (.ldx w dst' src' off') (step (.stx w dst off src) s) =
      { s with
        mem := writeByWidth s.mem addr (s.regs.get src % 2 ^ (w.bytes * 8)) w,
        regs := s.regs.set dst'
          (readByWidth (writeByWidth s.mem addr (s.regs.get src % 2 ^ (w.bytes * 8)) w) addr w),
        pc := s.pc + 1 + 1 } := by
    rw [hst]
    simp [step, sameAddr, hrange, -RegFile.get, -RegFile.set]
  rw [hld]
  show (s.regs.set dst'
      (readByWidth (writeByWidth s.mem addr (s.regs.get src % 2 ^ (w.bytes * 8)) w) addr w)).get dst' =
    s.regs.get src % 2 ^ (w.bytes * 8)
  rw [RegFile.get_set_self _ _ _ notFp]
  cases w with
  | byte =>
    show readU8 (writeU8 s.mem addr (s.regs.get src % 2 ^ (1 * 8))) addr =
      s.regs.get src % 2 ^ (1 * 8)
    exact readU8_writeU8_same s.mem addr _ (Nat.mod_lt _ (by decide))
  | half =>
    show readU16 (writeU16 s.mem addr (s.regs.get src % 2 ^ (2 * 8))) addr =
      s.regs.get src % 2 ^ (2 * 8)
    unfold readU16
    show (writeU16 s.mem addr (s.regs.get src % 2 ^ (2 * 8))).read addr % 256 +
        (writeU16 s.mem addr (s.regs.get src % 2 ^ (2 * 8))).read (addr + 1) % 256 * 0x100 =
      s.regs.get src % 2 ^ (2 * 8)
    rw [writeU16_read_at_0, writeU16_read_at_1]
    have hlt : s.regs.get src % 2 ^ (2 * 8) < 2 ^ (2 * 8) :=
      Nat.mod_lt _ (by decide)
    omega
  | word =>
    show readU32 (writeU32 s.mem addr (s.regs.get src % 2 ^ (4 * 8))) addr =
      s.regs.get src % 2 ^ (4 * 8)
    exact readU32_writeU32_same s.mem addr _ (Nat.mod_lt _ (by decide))
  | dword =>
    show readU64 (writeU64 s.mem addr (s.regs.get src % 2 ^ (8 * 8))) addr =
      s.regs.get src % 2 ^ (8 * 8)
    exact readU64_writeU64_same s.mem addr _ (Nat.mod_lt _ (by decide))
