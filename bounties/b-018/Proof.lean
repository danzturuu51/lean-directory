import LeanMultisig.Model.Proofs

open LeanMultisig.Model

private theorem approved_mem_of_approve
    (ms : Multisig) (q q' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalApprove ms q member now = .ok q') :
    ∀ k ∈ q'.approved, k = member ∨ k ∈ q.approved := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro k hk
      dsimp only at hk
      exact (LeanMultisig.Model.Proofs.mem_insertKeySorted member k q.approved).mp hk
  | _ => rw [hst] at h; cases h

private theorem approved_mem_of_reject
    (ms : Multisig) (q q' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalReject ms q member now = .ok q') :
    ∀ k ∈ q'.approved, k ∈ q.approved := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro k hk
      dsimp only at hk
      exact LeanMultisig.Model.Proofs.mem_removeKey_imp member k q.approved hk
  | _ => rw [hst] at h; cases h

private theorem reject_not_approved
    (ms : Multisig) (q q' : Proposal) (member : Pubkey) (now ts : Int)
    (h : proposalReject ms q member now = .ok q') :
    q'.status ≠ .approved ts := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts' =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      dsimp only
      split
      · intro hcon; cases hcon
      · intro hcon; cases hcon
  | _ => rw [hst] at h; cases h

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  -- Invariant maintained by every successful vote step.
  let Inv : Proposal → Prop := fun q =>
    q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ t, q.status = .approved t → ms.threshold ≤ q.approved.length)
  have step_approve : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      Inv q → proposalApprove ms q member now = .ok q' → Inv q' := by
    intro q q' member now hq h
    obtain ⟨hndA, hndR, hdisj, hvote, _⟩ := hq
    obtain ⟨hndA', hndR', hdisj'⟩ :=
      LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup
        ms q q' member now hndA hndR hdisj h
    refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
    · intro k hk
      rcases approved_mem_of_approve ms q q' member now h k hk with hkm | hkq
      · rw [hkm]
        exact (LeanMultisig.Model.Proofs.proposalApprove_requires_vote
          ms q q' member now h).2
      · exact hvote k hkq
    · intro t ht
      exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold
        ms q q' member now t h ht
  have step_reject : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      Inv q → proposalReject ms q member now = .ok q' → Inv q' := by
    intro q q' member now hq h
    obtain ⟨hndA, hndR, hdisj, hvote, _⟩ := hq
    obtain ⟨hndA', hndR', hdisj'⟩ :=
      LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup
        ms q q' member now hndA hndR hdisj h
    refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
    · intro k hk
      exact hvote k (approved_mem_of_reject ms q q' member now h k hk)
    · intro t ht
      exact absurd ht (reject_not_approved ms q q' member now t h)
  have run_inv : ∀ (vs : List (Bool × Pubkey × Int)) (q q' : Proposal),
      Inv q →
      vs.foldlM (fun (r : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms r v.2.1 v.2.2 else proposalReject ms r v.2.1 v.2.2)
        q = .ok q' →
      Inv q' := by
    intro vs
    induction vs with
    | nil =>
        intro q q' hq h
        cases h
        exact hq
    | cons v vs ih =>
        intro q q' hq h
        obtain ⟨b, member, now⟩ := v
        cases b with
        | true =>
            have h' : (do
                let r ← proposalApprove ms q member now
                vs.foldlM (fun (r : Proposal) (v : Bool × Pubkey × Int) =>
                  if v.1 then proposalApprove ms r v.2.1 v.2.2
                  else proposalReject ms r v.2.1 v.2.2) r) = .ok q' := h
            cases hstep : proposalApprove ms q member now with
            | error e =>
                rw [hstep] at h'
                cases h'
            | ok r =>
                rw [hstep] at h'
                dsimp only [bind, Except.bind] at h'
                exact ih r q' (step_approve q r member now hq hstep) h'
        | false =>
            have h' : (do
                let r ← proposalReject ms q member now
                vs.foldlM (fun (r : Proposal) (v : Bool × Pubkey × Int) =>
                  if v.1 then proposalApprove ms r v.2.1 v.2.2
                  else proposalReject ms r v.2.1 v.2.2) r) = .ok q' := h
            cases hstep : proposalReject ms q member now with
            | error e =>
                rw [hstep] at h'
                cases h'
            | ok r =>
                rw [hstep] at h'
                dsimp only [bind, Except.bind] at h'
                exact ih r q' (step_reject q r member now hq hstep) h'
  have h0 : Inv p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro t ht
    dsimp only at ht
    cases ht
  obtain ⟨hnd, _, _, hvote, hthresh⟩ := run_inv votes p0 p h0 hrun
  exact ⟨hnd, hvote, hthresh ts happ⟩
