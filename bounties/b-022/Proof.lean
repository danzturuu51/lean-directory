import Geppetto

open Geppetto.Verify

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- Address arithmetic: every target field address is `target.toNat + offset`
  -- with no wraparound, and the recipient lamport word is disjoint from
  -- `[target + 40, target + 96)`.
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have htNat : target.toNat ≤ 2 ^ 64 - 256 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    have h2 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hrNat : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have h1 := UInt64.le_iff_toNat_le.mp hrec
    have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have haddNat : ∀ a c : UInt64, a.toNat + c.toNat < 2 ^ 64 →
      (a + c).toNat = a.toNat + c.toNat :=
    fun a c hc => by rw [UInt64.toNat_add, Nat.mod_eq_of_lt hc]
  have hT : ∀ c : UInt64, c.toNat ≤ 96 → (target + c).toNat = target.toNat + c.toNat :=
    fun c hc => haddNat target c (by omega)
  have hT40 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := hT 40 (by decide)
  have hT48 : (target + ABI.accOwnerOffset + 8).toNat = target.toNat + 48 := by
    rw [haddNat _ 8 (by rw [hT40]; omega), hT40]; omega
  have hT56 : (target + ABI.accOwnerOffset + 16).toNat = target.toNat + 56 := by
    rw [haddNat _ 16 (by rw [hT40]; omega), hT40]; omega
  have hT64 : (target + ABI.accOwnerOffset + 24).toNat = target.toNat + 64 := by
    rw [haddNat _ 24 (by rw [hT40]; omega), hT40]; omega
  have hT72 : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := hT 72 (by decide)
  have hT80 : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := hT 80 (by decide)
  have hT88 : (target + ABI.accDataOffset).toNat = target.toNat + 88 := hT 88 (by decide)
  have hdisjNat : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
    rcases hdisj with hd | hd
    · left
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have e1 : (recipient + ABI.accLamportsOffset + 8).toNat =
          (recipient + ABI.accLamportsOffset).toNat + 8 := by
        rw [haddNat _ 8 (by omega)]; omega
      rw [e1, hT40] at h1
      exact h1
    · right
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have e1 : (target + ABI.accDataOffset + 8).toNat = target.toNat + 96 := by
        rw [haddNat _ 8 (by rw [hT88]; omega), hT88]; omega
      rw [e1] at h1
      exact h1
  -- Read-over-write / mem-over-write for disjoint words, in `Nat` form.
  have read_disj : ∀ (st : SvmState) (a b v : UInt64),
      a.toNat + 8 ≤ 2 ^ 64 → b.toNat + 8 ≤ 2 ^ 64 →
      (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
      (st.writeU64 a v).readU64 b = st.readU64 b := by
    intro st a b v ha hb hd
    exact LeanSVM.Verify.readU64_writeU64_disjoint_span st a b v ha hb hd
  have mem_out : ∀ (st : SvmState) (a x v : UInt64),
      a.toNat + 8 ≤ 2 ^ 64 →
      (x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) →
      (st.writeU64 a v).mem x = st.mem x := by
    intro st a x v ha hout
    refine LeanSVM.Verify.mem_writeU64_outside_span st a x v ha ?_
    intro hx
    unfold LeanSVM.Verify.inSpan at hx
    omega
  -- Key step: from the state `s3` after the two lamport stores (and the
  -- optional discriminator store), the remaining stores are `data_len := 0`
  -- and the four owner words `:= 0`; peel them off each conclusion.
  have key : ∀ (s3 : SvmState),
      (s3 = (s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
          (recipient + ABI.accLamportsOffset)
          (s.readU64 (recipient + ABI.accLamportsOffset) +
            s.readU64 (target + ABI.accLamportsOffset)) ∨
       s3 = ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
          (recipient + ABI.accLamportsOffset)
          (s.readU64 (recipient + ABI.accLamportsOffset) +
            s.readU64 (target + ABI.accLamportsOffset))).writeU64
          (target + ABI.accDataOffset) 0) →
      ∀ sf : SvmState,
      (((rawStoreU64 (target + ABI.accDataLenOffset) 0 >>= fun _ =>
        rawStoreU64 (LeanSVM.AccountView.ownerPtr target) 0 >>= fun _ =>
        rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 8) 0 >>= fun _ =>
        rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 16) 0 >>= fun _ =>
        rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 24) 0) : SolanaM Unit) s3 =
        SvmStep.ok () sf) →
      sf.readU64 (target + ABI.accLamportsOffset) = 0 ∧
      sf.readU64 (recipient + ABI.accLamportsOffset) =
        s.readU64 (recipient + ABI.accLamportsOffset) +
          s.readU64 (target + ABI.accLamportsOffset) ∧
      sf.readU64 (target + ABI.accDataLenOffset) = 0 ∧
      ∀ k : UInt64, k < 32 → sf.mem (target + ABI.accOwnerOffset + k) = 0 := by
    intro s3 hs3 sf hfin
    have hw4 : rawStoreU64 (target + ABI.accDataLenOffset) 0 s3 =
        .ok () (s3.writeU64 (target + ABI.accDataLenOffset) 0) := rfl
    solana_bind hfin with hw4
    have hw5 : rawStoreU64 (LeanSVM.AccountView.ownerPtr target) 0
        (s3.writeU64 (target + ABI.accDataLenOffset) 0) =
        .ok () ((s3.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (target + ABI.accOwnerOffset) 0) := rfl
    solana_bind hfin with hw5
    have hw6 : rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 8) 0
        ((s3.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (target + ABI.accOwnerOffset) 0) =
        .ok () (((s3.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (target + ABI.accOwnerOffset) 0).writeU64
          (target + ABI.accOwnerOffset + 8) 0) := rfl
    solana_bind hfin with hw6
    have hw7 : rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 16) 0
        (((s3.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (target + ABI.accOwnerOffset) 0).writeU64
          (target + ABI.accOwnerOffset + 8) 0) =
        .ok () ((((s3.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (target + ABI.accOwnerOffset) 0).writeU64
          (target + ABI.accOwnerOffset + 8) 0).writeU64
          (target + ABI.accOwnerOffset + 16) 0) := rfl
    solana_bind hfin with hw7
    have hw8 : rawStoreU64 (LeanSVM.AccountView.ownerPtr target + 24) 0
        ((((s3.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (target + ABI.accOwnerOffset) 0).writeU64
          (target + ABI.accOwnerOffset + 8) 0).writeU64
          (target + ABI.accOwnerOffset + 16) 0) =
        .ok () (((((s3.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (target + ABI.accOwnerOffset) 0).writeU64
          (target + ABI.accOwnerOffset + 8) 0).writeU64
          (target + ABI.accOwnerOffset + 16) 0).writeU64
          (target + ABI.accOwnerOffset + 24) 0) := rfl
    rw [hw8] at hfin
    have hsf : sf = (((((s3.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (target + ABI.accOwnerOffset) 0).writeU64
          (target + ABI.accOwnerOffset + 8) 0).writeU64
          (target + ABI.accOwnerOffset + 16) 0).writeU64
          (target + ABI.accOwnerOffset + 24) 0) := by
      simp only [SvmStep.ok.injEq] at hfin
      exact hfin.2.symm
    subst hsf
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- target lamports: peel owner words and data_len, then recipient/data
      rw [read_disj _ (target + ABI.accOwnerOffset + 24) (target + ABI.accLamportsOffset) _
            (by omega) (by omega) (Or.inl (by omega)),
          read_disj _ (target + ABI.accOwnerOffset + 16) (target + ABI.accLamportsOffset) _
            (by omega) (by omega) (Or.inl (by omega)),
          read_disj _ (target + ABI.accOwnerOffset + 8) (target + ABI.accLamportsOffset) _
            (by omega) (by omega) (Or.inl (by omega)),
          read_disj _ (target + ABI.accOwnerOffset) (target + ABI.accLamportsOffset) _
            (by omega) (by omega) (Or.inl (by omega)),
          read_disj _ (target + ABI.accDataLenOffset) (target + ABI.accLamportsOffset) _
            (by omega) (by omega) (Or.inr (by omega))]
      rcases hs3 with rfl | rfl
      · rw [read_disj _ (recipient + ABI.accLamportsOffset) (target + ABI.accLamportsOffset) _
              (by omega) (by omega) (by omega)]
        exact SvmState.readU64_writeU64_same _ _ _
      · rw [read_disj _ (target + ABI.accDataOffset) (target + ABI.accLamportsOffset) _
              (by omega) (by omega) (Or.inr (by omega)),
            read_disj _ (recipient + ABI.accLamportsOffset) (target + ABI.accLamportsOffset) _
              (by omega) (by omega) (by omega)]
        exact SvmState.readU64_writeU64_same _ _ _
    · -- recipient lamports: peel owner words and data_len, then data
      rw [read_disj _ (target + ABI.accOwnerOffset + 24) (recipient + ABI.accLamportsOffset) _
            (by omega) (by omega) (by omega),
          read_disj _ (target + ABI.accOwnerOffset + 16) (recipient + ABI.accLamportsOffset) _
            (by omega) (by omega) (by omega),
          read_disj _ (target + ABI.accOwnerOffset + 8) (recipient + ABI.accLamportsOffset) _
            (by omega) (by omega) (by omega),
          read_disj _ (target + ABI.accOwnerOffset) (recipient + ABI.accLamportsOffset) _
            (by omega) (by omega) (by omega),
          read_disj _ (target + ABI.accDataLenOffset) (recipient + ABI.accLamportsOffset) _
            (by omega) (by omega) (by omega)]
      rcases hs3 with rfl | rfl
      · exact SvmState.readU64_writeU64_same _ _ _
      · rw [read_disj _ (target + ABI.accDataOffset) (recipient + ABI.accLamportsOffset) _
              (by omega) (by omega) (by omega)]
        exact SvmState.readU64_writeU64_same _ _ _
    · -- data_len: peel owner words
      rw [read_disj _ (target + ABI.accOwnerOffset + 24) (target + ABI.accDataLenOffset) _
            (by omega) (by omega) (Or.inl (by omega)),
          read_disj _ (target + ABI.accOwnerOffset + 16) (target + ABI.accDataLenOffset) _
            (by omega) (by omega) (Or.inl (by omega)),
          read_disj _ (target + ABI.accOwnerOffset + 8) (target + ABI.accDataLenOffset) _
            (by omega) (by omega) (Or.inl (by omega)),
          read_disj _ (target + ABI.accOwnerOffset) (target + ABI.accDataLenOffset) _
            (by omega) (by omega) (Or.inl (by omega))]
      exact SvmState.readU64_writeU64_same _ _ _
    · -- owner bytes: the byte lies in one of the four zeroed owner words
      intro k hk
      have hkNat : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
      have hxNat : (target + ABI.accOwnerOffset + k).toNat =
          target.toNat + 40 + k.toNat := by
        rw [haddNat _ k (by rw [hT40]; omega), hT40]
      by_cases hk8 : k.toNat < 8
      · rw [mem_out _ (target + ABI.accOwnerOffset + 24) (target + ABI.accOwnerOffset + k) _
              (by omega) (Or.inl (by omega)),
            mem_out _ (target + ABI.accOwnerOffset + 16) (target + ABI.accOwnerOffset + k) _
              (by omega) (Or.inl (by omega)),
            mem_out _ (target + ABI.accOwnerOffset + 8) (target + ABI.accOwnerOffset + k) _
              (by omega) (Or.inl (by omega))]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
      · by_cases hk16 : k.toNat < 16
        · rw [mem_out _ (target + ABI.accOwnerOffset + 24) (target + ABI.accOwnerOffset + k) _
                (by omega) (Or.inl (by omega)),
              mem_out _ (target + ABI.accOwnerOffset + 16) (target + ABI.accOwnerOffset + k) _
                (by omega) (Or.inl (by omega))]
          exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
        · by_cases hk24 : k.toNat < 24
          · rw [mem_out _ (target + ABI.accOwnerOffset + 24) (target + ABI.accOwnerOffset + k) _
                  (by omega) (Or.inl (by omega))]
            exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
          · exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)
  -- Now run `close` itself: peel the guards, the lamport loads and the
  -- checked add, then the two lamport stores and the data_len load.
  unfold Geppetto.AccountView.close at h
  solana_vc h
  cases hpe : pubkeyEq (LeanSVM.AccountView.keyPtr target)
      (LeanSVM.AccountView.keyPtr recipient) s with
  | err _ _ =>
    change SolanaM.bind (pubkeyEq _ _) _ s = _ at h
    unfold SolanaM.bind at h
    rw [hpe] at h
    cases h
  | ok same sp =>
    solana_bind h with hpe
    have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ same s sp).mp hpe
    rw [hspec.2] at h
    cases same with
    | true =>
      simp [SolanaM.require, SolanaM.fail, Bind.bind, SolanaM.bind] at h
    | false =>
      have hr : SolanaM.require (!false) Geppetto.ProgramError.invalidAccountData s =
          .ok () s := rfl
      solana_bind h with hr
      have hl1 : LeanSVM.AccountView.lamports target s =
          .ok (s.readU64 (target + ABI.accLamportsOffset)) s := rfl
      solana_bind h with hl1
      have hl2 : LeanSVM.AccountView.lamports recipient s =
          .ok (s.readU64 (recipient + ABI.accLamportsOffset)) s := rfl
      solana_bind h with hl2
      cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
          (s.readU64 (target + ABI.accLamportsOffset)) s with
      | err _ _ =>
        change SolanaM.bind (checkedAdd64 _ _) _ s = _ at h
        unfold SolanaM.bind at h
        rw [hadd] at h
        cases h
      | ok newRec sadd =>
        solana_bind h with hadd
        have haspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
        rw [haspec.2.2.2, haspec.2.1] at h
        have hw1 : LeanSVM.AccountView.setLamports target 0 s =
            .ok () (s.writeU64 (target + ABI.accLamportsOffset) 0) := rfl
        solana_bind h with hw1
        have hw2 : LeanSVM.AccountView.setLamports recipient
            (s.readU64 (recipient + ABI.accLamportsOffset) +
              s.readU64 (target + ABI.accLamportsOffset))
            (s.writeU64 (target + ABI.accLamportsOffset) 0) =
            .ok () ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
              (recipient + ABI.accLamportsOffset)
              (s.readU64 (recipient + ABI.accLamportsOffset) +
                s.readU64 (target + ABI.accLamportsOffset))) := rfl
        solana_bind h with hw2
        have hdlen : LeanSVM.AccountView.dataLen target
            ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
              (recipient + ABI.accLamportsOffset)
              (s.readU64 (recipient + ABI.accLamportsOffset) +
                s.readU64 (target + ABI.accLamportsOffset))) =
            .ok (((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
              (recipient + ABI.accLamportsOffset)
              (s.readU64 (recipient + ABI.accLamportsOffset) +
                s.readU64 (target + ABI.accLamportsOffset))).readU64
              (target + ABI.accDataLenOffset))
              ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
              (recipient + ABI.accLamportsOffset)
              (s.readU64 (recipient + ABI.accLamportsOffset) +
                s.readU64 (target + ABI.accLamportsOffset))) := rfl
        solana_bind h with hdlen
        by_cases hge : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
            (recipient + ABI.accLamportsOffset)
            (s.readU64 (recipient + ABI.accLamportsOffset) +
              s.readU64 (target + ABI.accLamportsOffset))).readU64
            (target + ABI.accDataLenOffset) ≥ 8
        · simp only [hge, ↓reduceIte] at h
          have hw3 : rawStoreU64 (LeanSVM.AccountView.dataPtr target) 0
              ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                (recipient + ABI.accLamportsOffset)
                (s.readU64 (recipient + ABI.accLamportsOffset) +
                  s.readU64 (target + ABI.accLamportsOffset))) =
              .ok () (((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                (recipient + ABI.accLamportsOffset)
                (s.readU64 (recipient + ABI.accLamportsOffset) +
                  s.readU64 (target + ABI.accLamportsOffset))).writeU64
                (target + ABI.accDataOffset) 0) := rfl
          solana_bind h with hw3
          exact key _ (Or.inr rfl) s' h
        · simp only [hge, ↓reduceIte] at h
          exact key _ (Or.inl rfl) s' h
