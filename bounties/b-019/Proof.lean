import LeanBunker.Action

open LeanSVM

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {b : β} (h : (m >>= f) s = .ok b s') :
    ∃ a s'', m s = .ok a s'' ∧ f a s'' = .ok b s' := by
  cases hm : m s with
  | ok a s'' =>
      exact ⟨a, s'', rfl, by simpa [Bind.bind, SolanaM.bind, hm] using h⟩
  | err c s'' =>
      simp [Bind.bind, SolanaM.bind, hm] at h

private theorem require_ok {cond : Bool} {code : UInt64} {s s' : SvmState}
    (h : SolanaM.require cond code s = .ok () s') : cond = true ∧ s' = s := by
  unfold SolanaM.require at h
  split at h
  · simp [SolanaM.pure] at h
    exact ⟨by assumption, h.symm⟩
  · simp [SolanaM.fail] at h

private theorem takeOpt_ok {p len off size : UInt64} {s s' : SvmState}
    {r : Bool × UInt64 × UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok r s') :
    s' = s ∧ s.readU8 (p + off) = (if r.1 then 1 else 0) ∧
      r.2.2 = off + 1 + (if r.1 then size else 0) := by
  unfold LeanBunker.Action.takeOpt at h
  obtain ⟨_, s1, hreq, h1⟩ := bind_ok h
  obtain ⟨_, hs1⟩ := require_ok hreq
  cases hs1
  obtain ⟨flag, s2, hload, h2⟩ := bind_ok h1
  have hflag : flag = s.readU8 (p + off) := by
    have := congrArg (fun x => match x with | .ok v _ => v | .err _ _ => 0) hload
    simpa [loadU8, rawLoadU8] using this.symm
  have hs2 : s2 = s := by
    have := congrArg (fun x => match x with | .ok _ st => st | .err _ st => st) hload
    simpa [loadU8, rawLoadU8] using this.symm
  cases hs2
  by_cases hf0 : flag == 0
  · simp [hf0] at h2
    obtain ⟨hr, hs'⟩ := h2
    subst hr; subst hs'
    have : flag = 0 := by simpa using hf0
    simp [← hflag, this]
  · simp [hf0] at h2
    obtain ⟨_, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hcond, hs3⟩ := require_ok hreq2
    cases hs3
    simp [SolanaM.pure] at h3
    obtain ⟨hr, hs'⟩ := h3
    subst hr; subst hs'
    have hflag1 : flag = 1 := by
      have : (flag == 1 && off + 1 + size <= len) = true := hcond
      simp at this
      simpa using this.1
    simp [← hflag, hflag1]

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  unfold LeanBunker.Action.decode at h
  obtain ⟨_, s1, hreq, h1⟩ := bind_ok h
  obtain ⟨_, hs1⟩ := require_ok hreq
  cases hs1
  obtain ⟨tag, s2, hload, h2⟩ := bind_ok h1
  have hs2 : s2 = s := by
    have := congrArg (fun x => match x with | .ok _ st => st | .err _ st => st) hload
    simpa [loadU8, rawLoadU8] using this.symm
  cases hs2
  by_cases ht0 : tag == 0
  · simp [ht0] at h2
    obtain ⟨_, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hlen, hs3⟩ := require_ok hreq2
    cases hs3
    obtain ⟨lamports, s4, _, h4⟩ := bind_ok h3
    simp [SolanaM.pure] at h4
    obtain ⟨ha, -⟩ := h4
    subst ha
    left
    constructor
    · simpa using ht0
    · simpa using hlen
  by_cases ht1 : tag == 1
  · simp [ht0, ht1] at h2
    obtain ⟨_, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hlen, hs3⟩ := require_ok hreq2
    cases hs3
    simp [SolanaM.pure] at h3
    obtain ⟨ha, -⟩ := h3
    subst ha
    right; left
    constructor
    · simpa using ht1
    · simpa using hlen
  by_cases ht2 : tag == 2
  · simp [ht0, ht1, ht2] at h2
    obtain ⟨r1, s3, hto1, h3⟩ := bind_ok h2
    obtain ⟨hs3, hflag1, ho1⟩ := takeOpt_ok hto1
    cases hs3
    obtain ⟨r2, s4, hto2, h4⟩ := bind_ok h3
    obtain ⟨hs4, hflag2, ho2⟩ := takeOpt_ok hto2
    cases hs4
    obtain ⟨r3, s5, hto3, h5⟩ := bind_ok h4
    obtain ⟨hs5, hflag3, ho3⟩ := takeOpt_ok hto3
    cases hs5
    obtain ⟨_, s6, hreq2, h6⟩ := bind_ok h5
    obtain ⟨hlen, hs6⟩ := require_ok hreq2
    cases hs6
    obtain ⟨hasUnixTs, tsOff, o1⟩ := r1
    obtain ⟨hasEpoch, epOff, o2⟩ := r2
    obtain ⟨hasCustodian, cuOff, o3⟩ := r3
    cases hasUnixTs <;> cases hasEpoch <;> cases hasCustodian <;>
      simp [loadU64, rawLoadU64, Bind.bind, SolanaM.bind, Functor.map, SolanaM.pure] at h6 <;>
      obtain ⟨ha, -⟩ := h6 <;> subst ha <;>
      dsimp only at hflag1 hflag2 hflag3 ho1 ho2 ho3 ⊢ <;>
      simp at hlen
    all_goals
      simp at hflag1 hflag2 hflag3 ho1
      simp [ho1] at ho2
      simp [ho2] at ho3
      right; right; left
      refine ⟨by simpa using ht2, hflag1, ?_, ?_, ?_⟩
      · rw [ho1] at hflag2; rw [UInt64.add_assoc]; exact hflag2
      · rw [ho2] at hflag3; rw [UInt64.add_assoc, UInt64.add_assoc]; exact hflag3
      · rw [← hlen, ho3]; rfl
  by_cases ht3 : tag == 3
  · simp [ht0, ht1, ht2, ht3] at h2
    obtain ⟨_, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hlen, hs3⟩ := require_ok hreq2
    cases hs3
    obtain ⟨index, s4, _, h4⟩ := bind_ok h3
    simp [SolanaM.pure] at h4
    obtain ⟨ha, -⟩ := h4
    subst ha
    right; right; right; left
    constructor
    · simpa using ht3
    · have : len = 899 := by simpa [LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.RAW_PUBKEY_LEN] using hlen
      exact this
  by_cases ht4 : tag == 4
  · simp [ht0, ht1, ht2, ht3, ht4] at h2
    obtain ⟨_, s3, hreq2, h3⟩ := bind_ok h2
    obtain ⟨hlen, hs3⟩ := require_ok hreq2
    cases hs3
    obtain ⟨threshold, s4, _, h4⟩ := bind_ok h3
    simp [SolanaM.pure] at h4
    obtain ⟨ha, -⟩ := h4
    subst ha
    right; right; right; right
    constructor
    · simpa using ht4
    · simpa using hlen
  · simp [ht0, ht1, ht2, ht3, ht4, SolanaM.fail] at h2
