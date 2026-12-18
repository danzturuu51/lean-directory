import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

/-- A computation never fails with exit code `0`, so `runEntry = (0, ·)` means success. -/
private def NoZeroErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (c : UInt64) (s' : SvmState), m s = .err c s' → c ≠ 0

namespace NoZeroErr

private theorem of_alwaysOk {α : Type} {m : SolanaM α}
    (h : ∀ s, ∃ a s', m s = .ok a s') : NoZeroErr m := by
  intro s c s' herr
  rcases h s with ⟨a, s'', hok⟩
  rw [hok] at herr
  cases herr

private theorem pure {α : Type} (a : α) : NoZeroErr (Pure.pure a : SolanaM α) :=
  of_alwaysOk fun s => ⟨a, s, rfl⟩

private theorem solanaPure {α : Type} (a : α) : NoZeroErr (SolanaM.pure a) :=
  of_alwaysOk fun s => ⟨a, s, rfl⟩

private theorem fail {α : Type} {code : UInt64} (h : code ≠ 0) :
    NoZeroErr (SolanaM.fail code : SolanaM α) := by
  intro s c s' herr
  cases herr
  exact h

private theorem require {cond : Bool} {code : UInt64} (h : code ≠ 0) :
    NoZeroErr (SolanaM.require cond code) := by
  unfold SolanaM.require
  cases cond
  · exact fail h
  · exact solanaPure ()

private theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NoZeroErr m) (hf : ∀ a, NoZeroErr (f a)) : NoZeroErr (m >>= f) := by
  intro s c s' herr
  change SolanaM.bind m f s = .err c s' at herr
  unfold SolanaM.bind at herr
  cases hm_eq : m s with
  | err ce ste =>
    rw [hm_eq] at herr
    cases herr
    exact hm s c s' hm_eq
  | ok a s1 =>
    rw [hm_eq] at herr
    exact hf a s1 c s' herr

private theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → NoZeroErr t) (he : b = false → NoZeroErr e) :
    NoZeroErr (if b then t else e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

private theorem ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → NoZeroErr t) (he : ¬ c → NoZeroErr e) :
    NoZeroErr (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

private theorem rawLoadU8 (ptr : Ptr) : NoZeroErr (rawLoadU8 ptr) :=
  of_alwaysOk fun s => ⟨s.readU8 ptr, s, rfl⟩

private theorem rawLoadU64 (ptr : Ptr) : NoZeroErr (rawLoadU64 ptr) :=
  of_alwaysOk fun s => ⟨s.readU64 ptr, s, rfl⟩

private theorem rawStoreU64 (ptr v : UInt64) : NoZeroErr (rawStoreU64 ptr v) :=
  of_alwaysOk fun s => ⟨(), s.writeU64 ptr v, rfl⟩

private theorem loadU64 (ptr off : UInt64) : NoZeroErr (loadU64 ptr off) :=
  rawLoadU64 (ptr + off)

private theorem numAccounts (input : Ptr) : NoZeroErr (Input.numAccounts input) :=
  rawLoadU64 input

private theorem dataLen (acc : AccountView) : NoZeroErr (AccountView.dataLen acc) :=
  rawLoadU64 _

private theorem readDataU64 (acc : AccountView) (off : UInt64) :
    NoZeroErr (AccountView.readDataU64 acc off) :=
  rawLoadU64 _

private theorem writeDataU64 (acc : AccountView) (off v : UInt64) :
    NoZeroErr (AccountView.writeDataU64 acc off v) :=
  rawStoreU64 _ v

private theorem isSigner (acc : AccountView) : NoZeroErr (AccountView.isSigner acc) :=
  bind (rawLoadU8 _) fun _ => pure _

private theorem isWritable (acc : AccountView) : NoZeroErr (AccountView.isWritable acc) :=
  bind (rawLoadU8 _) fun _ => pure _

private theorem requireSigner (acc : AccountView) :
    NoZeroErr (AccountView.requireSigner acc) :=
  bind (isSigner acc) fun _ => require (by decide)

private theorem requireWritable (acc : AccountView) :
    NoZeroErr (AccountView.requireWritable acc) :=
  bind (isWritable acc) fun _ => require (by decide)

private theorem requireNonDup (acc : AccountView) :
    NoZeroErr (AccountView.requireNonDup acc) :=
  bind (rawLoadU8 _) fun _ => require (by decide)

private theorem pubkeyEq (p1 p2 : Ptr) : NoZeroErr (LeanSVM.pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => pure _

private theorem requireKeyEq (p1 p2 : Ptr) (err : UInt64) (h : err ≠ 0) :
    NoZeroErr (LeanSVM.requireKeyEq p1 p2 err) :=
  bind (pubkeyEq p1 p2) fun _ => require h

private theorem pubkeyCopy (dst src : Ptr) : NoZeroErr (LeanSVM.pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  refine bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => rawStoreU64 _ _

private theorem nextCursor (acc : AccountView) :
    NoZeroErr (AccountView.nextCursor acc) :=
  bind (rawLoadU8 _) fun _ =>
    cond _ (fun _ => bind (rawLoadU64 _) fun _ => pure _) (fun _ => pure _)

private theorem skipAccounts (cursor : Ptr) (rem : UInt64) :
    NoZeroErr (Input.skipAccounts cursor rem) := by
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      NoZeroErr (Input.skipAccounts c r) from
    this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    exact pure _
  | succ k ih =>
    intro r c hr
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    refine bind (nextCursor c) fun nxt => ?_
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hrsub : (r - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
      omega
    exact ih (r - 1) nxt hrsub

private theorem parse2 (input : Ptr) : NoZeroErr (Input.parse2 input) := by
  unfold Input.parse2
  refine bind (numAccounts input) fun _ => bind (require (by decide)) fun _ =>
    bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
    bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

private theorem reserve (budget perRequest reserved expected sequence amount : UInt64) :
    NoZeroErr (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  intro s c s' herr
  unfold Foundra.SpendQuota.reserve at herr
  split at herr
  · cases herr; decide
  · split at herr
    · cases herr; decide
    · split at herr
      · cases herr; decide
      · split at herr
        · cases herr; decide
        · cases herr

private theorem initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    NoZeroErr (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine bind (requireSigner quota) fun _ =>
    bind (readDataU64 quota 0) fun _ =>
    bind (require (by decide)) fun _ =>
    bind (require (by decide)) fun _ =>
    bind (pubkeyCopy _ _) fun _ =>
    bind (writeDataU64 quota _ budget) fun _ =>
    bind (writeDataU64 quota _ perRequest) fun _ =>
    bind (writeDataU64 quota _ 0) fun _ =>
    bind (writeDataU64 quota _ 1) fun _ =>
    writeDataU64 quota 0 1

private theorem reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    NoZeroErr (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine bind (readDataU64 quota 0) fun _ =>
    bind (require (by decide)) fun _ =>
    bind (requireKeyEq _ _ _ (by decide)) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (reserve _ _ _ _ sequence amount) fun ⟨total, following⟩ =>
    bind (writeDataU64 quota _ total) fun _ =>
    writeDataU64 quota _ following

private theorem entrypoint (input : Ptr) :
    NoZeroErr (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  refine bind (numAccounts input) fun _ =>
    bind (require (by decide)) fun _ =>
    bind (parse2 input) fun ⟨quota, authority, ix, programId⟩ =>
    bind (require (by decide)) fun _ =>
    bind (requireNonDup quota) fun _ =>
    bind (requireNonDup authority) fun _ =>
    bind (requireWritable quota) fun _ =>
    bind (requireSigner authority) fun _ =>
    bind (requireKeyEq _ _ _ (by decide)) fun _ =>
    bind (dataLen quota) fun _ =>
    bind (require (by decide)) fun _ =>
    bind (loadU64 ix.ptr 0) fun operation =>
    bind (loadU64 ix.ptr 8) fun first =>
    bind (loadU64 ix.ptr 16) fun second =>
    cond _ (fun _ => initializeQuota quota authority first second) fun _ =>
    cond _ (fun _ => reserveQuota quota authority first second) fun _ =>
    fail (by decide)

end NoZeroErr

/-- `runEntry` reporting code `0` for this entrypoint is a genuine success. -/
private theorem entrypoint_ok_of_runEntry (input : Ptr) (state result : SvmState)
    (accepted : SolanaM.runEntry (Foundra.SpendQuota.entrypoint input) state = (0, result)) :
    Foundra.SpendQuota.entrypoint input state = .ok () result := by
  cases h : Foundra.SpendQuota.entrypoint input state with
  | ok u s' =>
    cases u
    unfold SolanaM.runEntry at accepted
    rw [h] at accepted
    cases accepted
    rfl
  | err c s' =>
    unfold SolanaM.runEntry at accepted
    rw [h] at accepted
    have hc : c = 0 := congrArg Prod.fst accepted
    exact absurd hc (NoZeroErr.entrypoint input state c s' h)

/-- The accounts returned by a successful `parse2` are the first account and
    its successor cursor, and parsing does not change the state. -/
private theorem parse2_ok_decomp (input : Ptr) (state s' : SvmState)
    (quota authority : AccountView) (ix : ByteSlice) (programId : Ptr)
    (hparse : Input.parse2 input state = .ok (quota, authority, ix, programId) s') :
    s' = state ∧ quota = Input.firstAccount input ∧
      AccountView.nextCursor quota state = .ok authority state := by
  unfold Input.parse2 at hparse
  rcases (bind_ok_iff _ _ _ _ _).mp hparse with ⟨n, s1, hn, h1⟩
  have hs1 : state = s1 := ((PureM.numAccounts input).eq_state hn).symm
  subst hs1
  rcases (bind_ok_iff _ _ _ _ _).mp h1 with ⟨_, s2, hreq, h2⟩
  have hs2 : state = s2 := (((require_ok_iff _ _ _ _ _).mp hreq).2).symm
  subst hs2
  rcases (bind_ok_iff _ _ _ _ _).mp h2 with ⟨acc1, s3, hnext, h3⟩
  have hs3 : state = s3 := ((PureM.nextCursor _).eq_state hnext).symm
  subst hs3
  rcases (bind_ok_iff _ _ _ _ _).mp h3 with ⟨after1, s4, hnext2, h4⟩
  have hs4 : state = s4 := ((PureM.nextCursor _).eq_state hnext2).symm
  subst hs4
  rcases (bind_ok_iff _ _ _ _ _).mp h4 with ⟨after, s5, hskip, h5⟩
  have hs5 : state = s5 := ((PureM.skipAccounts _ _).eq_state hskip).symm
  subst hs5
  rcases (bind_ok_iff _ _ _ _ _).mp h5 with ⟨ixLen, s6, hlen, h6⟩
  have hs6 : state = s6 := ((PureM.rawLoadU64 _).eq_state hlen).symm
  subst hs6
  cases h6
  exact ⟨rfl, rfl, hnext⟩

/-- Decomposition of a successful entrypoint run: the second account signed
    (in the pre-state), and the dispatch step succeeded from the pre-state
    on the first account and the parsed second account. -/
private theorem entrypoint_ok_decomp (input : Ptr) (state result : SvmState)
    (hok : Foundra.SpendQuota.entrypoint input state = .ok () result) :
    ∃ (authority : AccountView) (ix : ByteSlice) (programId : Ptr)
      (operation first second : UInt64),
      Input.parse2 input state =
          .ok (Input.firstAccount input, authority, ix, programId) state ∧
        state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
        (if operation == 1 then
            Foundra.SpendQuota.initializeQuota (Input.firstAccount input) authority first second
          else if operation == 2 then
            Foundra.SpendQuota.reserveQuota (Input.firstAccount input) authority first second
          else SolanaM.fail Err.invalidInstructionData) state = .ok () result := by
  unfold Foundra.SpendQuota.entrypoint at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨count, s1, hcount, h1⟩
  have hs1 : state = s1 := ((PureM.numAccounts input).eq_state hcount).symm
  subst hs1
  rcases (bind_ok_iff _ _ _ _ _).mp h1 with ⟨_, s2, hreq, h2⟩
  have hs2 : state = s2 := (((require_ok_iff _ _ _ _ _).mp hreq).2).symm
  subst hs2
  rcases (bind_ok_iff _ _ _ _ _).mp h2 with
    ⟨⟨quota, authority, ix, programId⟩, s3, hparse, h3⟩
  obtain ⟨hs3, hquota, -⟩ := parse2_ok_decomp input state s3 quota authority ix programId hparse
  have hs3' : state = s3 := hs3.symm
  subst hs3'
  subst hquota
  rcases (bind_ok_iff _ _ _ _ _).mp h3 with ⟨_, s4, hreq4, h4⟩
  have hs4 : state = s4 := (((require_ok_iff _ _ _ _ _).mp hreq4).2).symm
  subst hs4
  rcases (bind_ok_iff _ _ _ _ _).mp h4 with ⟨_, s5, hnd5, h5⟩
  have hs5 : state = s5 := ((PureM.requireNonDup _).eq_state hnd5).symm
  subst hs5
  rcases (bind_ok_iff _ _ _ _ _).mp h5 with ⟨_, s6, hnd6, h6⟩
  have hs6 : state = s6 := ((PureM.requireNonDup _).eq_state hnd6).symm
  subst hs6
  rcases (bind_ok_iff _ _ _ _ _).mp h6 with ⟨_, s7, hwr, h7⟩
  have hs7 : state = s7 := ((PureM.requireWritable _).eq_state hwr).symm
  subst hs7
  rcases (bind_ok_iff _ _ _ _ _).mp h7 with ⟨_, s8, hsign, h8⟩
  have hs8 : state = s8 := ((PureM.requireSigner _).eq_state hsign).symm
  subst hs8
  have hsigned : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 :=
    ((requireSigner_ok_iff authority Err.missingRequiredSignature state state).mp hsign).1
  rcases (bind_ok_iff _ _ _ _ _).mp h8 with ⟨_, s9, howner, h9⟩
  have hs9 : state = s9 := ((PureM.requireKeyEq _ _ _).eq_state howner).symm
  subst hs9
  rcases (bind_ok_iff _ _ _ _ _).mp h9 with ⟨size, s10, hsize, h10⟩
  have hs10 : state = s10 := ((PureM.dataLen _).eq_state hsize).symm
  subst hs10
  rcases (bind_ok_iff _ _ _ _ _).mp h10 with ⟨_, s11, hreq11, h11⟩
  have hs11 : state = s11 := (((require_ok_iff _ _ _ _ _).mp hreq11).2).symm
  subst hs11
  rcases (bind_ok_iff _ _ _ _ _).mp h11 with ⟨operation, s12, hop, h12⟩
  have hs12 : state = s12 := ((PureM.loadU64 _ _).eq_state hop).symm
  subst hs12
  rcases (bind_ok_iff _ _ _ _ _).mp h12 with ⟨first, s13, hfirst, h13⟩
  have hs13 : state = s13 := ((PureM.loadU64 _ _).eq_state hfirst).symm
  subst hs13
  rcases (bind_ok_iff _ _ _ _ _).mp h13 with ⟨second, s14, hsecond, h14⟩
  have hs14 : state = s14 := ((PureM.loadU64 _ _).eq_state hsecond).symm
  subst hs14
  exact ⟨authority, ix, programId, operation, first, second, hparse, hsigned, h14⟩

/-- A `writeDataU64` at an offset inside the 72-byte quota data writes only
    inside that data span. -/
private theorem writeDataU64_within_quota (quota : AccountView) (off v : UInt64)
    (hoff : off.toNat + 8 ≤ 72)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have haddr : quota + (ABI.accDataOffset + off) = AccountView.dataPtr quota + off := by
    unfold AccountView.dataPtr
    rw [UInt64.add_assoc]
  have htoNat : (AccountView.dataPtr quota + off).toNat =
      (AccountView.dataPtr quota).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  refine WritesWithin.weaken ?_ (WritesWithin.writeDataU64 quota off v ?_)
  · intro x hx
    unfold inSpan at hx ⊢
    rw [haddr, htoNat] at hx
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [h8] at hx
    rw [h72]
    omega
  · rw [haddr, htoNat]
    omega

/-- Copying the authority key into the quota data writes only inside the
    72-byte quota data span. -/
private theorem pubkeyCopy_within_quota (quota authority : AccountView)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset)
        (AccountView.keyPtr authority)) := by
  have htoNat : (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset).toNat =
      (AccountView.dataPtr quota).toNat + 8 :=
    u64_add_toNat_noWrap (by
      have h8 : Foundra.SpendQuota.authorityOffset.toNat = 8 := rfl
      rw [h8]
      omega)
  refine WritesWithin.weaken ?_ (WritesWithin.pubkeyCopy _ _ ?_)
  · intro x hx
    unfold inSpan at hx ⊢
    rw [htoNat] at hx
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rw [h32] at hx
    rw [h72]
    omega
  · rw [htoNat]
    omega

private theorem initializeQuota_within_quota (quota authority : AccountView)
    (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireSigner quota)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (pubkeyCopy_within_quota quota authority fits) fun _ =>
    WritesWithin.bind (writeDataU64_within_quota quota _ budget (by decide) fits) fun _ =>
    WritesWithin.bind (writeDataU64_within_quota quota _ perRequest (by decide) fits) fun _ =>
    WritesWithin.bind (writeDataU64_within_quota quota _ 0 (by decide) fits) fun _ =>
    WritesWithin.bind (writeDataU64_within_quota quota _ 1 (by decide) fits) fun _ =>
    writeDataU64_within_quota quota 0 1 (by decide) fits

private theorem reserveQuota_within_quota (quota authority : AccountView)
    (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  have hpureReserve : ∀ budget perRequest reserved expected : UInt64,
      PureM (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
    intro budget perRequest reserved expected s a s' h
    unfold Foundra.SpendQuota.reserve at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            rfl
  unfold Foundra.SpendQuota.reserveQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireKeyEq _ _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (hpureReserve _ _ _ _))
      fun ⟨total, following⟩ =>
    WritesWithin.bind (writeDataU64_within_quota quota _ total (by decide) fits) fun _ =>
    writeDataU64_within_quota quota _ following (by decide) fits

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hok := entrypoint_ok_of_runEntry input state result accepted
  obtain ⟨auth, ix, programId, operation, arg1, arg2, -, -, hdispatch⟩ :=
    entrypoint_ok_decomp input state result hok
  have houtside : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    unfold inSpan
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rw [h72]
    omega
  by_cases hop1 : operation = 1
  · have hinit :
        Foundra.SpendQuota.initializeQuota (Input.firstAccount input) auth arg1 arg2 state =
          .ok () result := by
      have hbeq : (operation == 1) = true := by simp [hop1]
      simpa [hbeq] using hdispatch
    exact WritesWithin.readU8_outside
      (initializeQuota_within_quota _ _ _ _ fits) hinit houtside
  by_cases hop2 : operation = 2
  · have hreserve :
        Foundra.SpendQuota.reserveQuota (Input.firstAccount input) auth arg1 arg2 state =
          .ok () result := by
      have hbeq1 : (operation == 1) = false := beq_false_of_ne hop1
      have hbeq2 : (operation == 2) = true := by simp [hop2]
      simpa [hbeq1, hbeq2] using hdispatch
    exact WritesWithin.readU8_outside
      (reserveQuota_within_quota _ _ _ _ fits) hreserve houtside
  · exfalso
    have hbeq1 : (operation == 1) = false := beq_false_of_ne hop1
    have hbeq2 : (operation == 2) = false := beq_false_of_ne hop2
    simp [hbeq1, hbeq2, SolanaM.fail] at hdispatch
