import LeanGuard

namespace LeanGuard

/-! Bounty b-034: dua transaksi yang decode ke message yang sama hanya
berbeda di byte signature. Strategi: buktikan decoder itu kanonik —
byte yang diterima persis encoding dari hasil decode-nya. -/

theorem aux34_bind_ok {α β : Type} (a : α) (f : α → Except Reason β) :
    (Except.ok a >>= f) = f a := rfl

theorem aux34_bind_error {α β : Type} (e : Reason) (f : α → Except Reason β) :
    (Except.error e >>= f) = Except.error e := rfl

theorem aux34_need_some {α : Type} (a : α) : need (some a) = Except.ok a := rfl

theorem aux34_need_none {α : Type} :
    need (none : Option α) = Except.error Reason.malformed := rfl

theorem aux34_decodeTx_eq (bs : Bytes) :
    decodeTx bs = (need (decCompact bs) >>= fun (ns, r1) =>
      need (takeN (64 * ns) r1) >>= fun (_, r2) =>
      decodeMessage r2 >>= fun m =>
      if ns ≠ m.header.numSig then Except.error Reason.signatureCount
      else Except.ok m) := rfl

theorem aux34_decodeMessage_nil :
    decodeMessage [] = Except.error Reason.malformed := rfl

theorem aux34_decodeMessage_lt {b0 : UInt8} {rest : Bytes} (h : b0 < 0x80) :
    decodeMessage (b0 :: rest) =
      (need (decodeBody (b0 :: rest)) >>= fun (header, keys, bh, ixs, r) =>
        if r ≠ [] then Except.error Reason.malformed
        else Except.ok { versioned := false, header, keys, blockhash := bh, ixs }) := by
  simp only [decodeMessage, h, ↓reduceIte]
  rfl

theorem aux34_decodeMessage_v0 {rest : Bytes} :
    decodeMessage (0x80 :: rest) =
      (need (decodeBody rest) >>= fun (header, keys, bh, ixs, r) =>
        lookupsTail r >>= fun _ =>
        Except.ok { versioned := true, header, keys, blockhash := bh, ixs }) := by
  simp only [decodeMessage]
  rfl

theorem aux34_decodeMessage_bad {b0 : UInt8} {rest : Bytes}
    (h1 : ¬ b0 < 0x80) (h2 : b0 ≠ 0x80) :
    decodeMessage (b0 :: rest) = Except.error Reason.unsupportedVersion := by
  simp only [decodeMessage, h1, h2, ↓reduceIte]
  rfl

/-- Encoding little-endian dari nilai yang didecode mengembalikan byte aslinya. -/
theorem aux34_encLE_decLE (bs : Bytes) : encLE bs.length (decLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := by
      have := UInt8.toNat_lt b
      omega
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp only [List.length_cons, decLE, encLE, hmod, hdiv, ih]
    simp

theorem aux34_decLE_lt (bs : Bytes) : decLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := by
      have := UInt8.toNat_lt b
      omega
    simp only [decLE, List.length_cons, Nat.pow_succ]
    omega

theorem aux34_takeN {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ bs = k ++ r := by
  unfold takeN at h
  by_cases hle : w ≤ bs.length
  · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [List.length_take, Nat.min_eq_left hle],
      (List.take_append_drop w bs).symm⟩
  · simp [hle] at h

theorem aux34_readLE {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) :
    n < 256 ^ w ∧ bs = encLE w n ++ r := by
  cases htake : takeN w bs with
  | none => simp [readLE, htake] at h
  | some x =>
    obtain ⟨k, r'⟩ := x
    simp only [readLE, htake, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hklen, hbs⟩ := aux34_takeN htake
    have henc : encLE w (decLE k) = k := by
      rw [← hklen]
      exact aux34_encLE_decLE k
    have hlt : decLE k < 256 ^ w := by
      rw [← hklen]
      exact aux34_decLE_lt k
    exact ⟨hlt, by rw [hbs, henc]⟩

theorem aux34_toNat_lt128 {b : UInt8} (h : b < 0x80) : b.toNat < 128 := by
  have := UInt8.lt_iff_toNat_lt.mp h
  simpa using this

theorem aux34_toNat_ge128 {b : UInt8} (h : ¬ b < 0x80) : 128 ≤ b.toNat := by
  obtain hlt | hge := Nat.lt_or_ge b.toNat 128
  · exfalso
    apply h
    rw [UInt8.lt_iff_toNat_lt]
    simpa using hlt
  · exact hge

theorem aux34_toNat_ne_zero {b : UInt8} (h : b ≠ 0) : b.toNat ≠ 0 := by
  intro ht
  apply h
  have h2 : UInt8.ofNat b.toNat = UInt8.ofNat 0 := by rw [ht]
  simpa using h2

/-- Compact-u16 yang diterima decoder persis encoding kanonik nilainya. -/
theorem aux34_decCompact {bs r : Bytes} {n : Nat}
    (h : decCompact bs = some (n, r)) :
    bs = encCompact n ++ r := by
  cases bs with
  | nil => simp [decCompact] at h
  | cons b0 bs =>
    by_cases h0 : b0 < 0x80
    · simp only [decCompact, h0, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb : b0.toNat < 128 := aux34_toNat_lt128 h0
      simp [encCompact, hb]
    · have hb0 : 128 ≤ b0.toNat ∧ b0.toNat < 256 := by
        have h1 := aux34_toNat_ge128 h0
        have h2 := UInt8.toNat_lt b0
        omega
      cases bs with
      | nil => simp [decCompact, h0] at h
      | cons b1 bs =>
        by_cases h1 : b1 < 0x80
        · by_cases hb1 : b1 = 0
          · simp [decCompact, h0, hb1] at h
          · simp only [decCompact, h0, h1, hb1, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb1' : 1 ≤ b1.toNat ∧ b1.toNat < 128 :=
              ⟨by have := aux34_toNat_ne_zero hb1; omega,
                aux34_toNat_lt128 h1⟩
            have hn1 : ¬ (b0.toNat - 128 + 128 * b1.toNat < 128) := by omega
            have hn2 : b0.toNat - 128 + 128 * b1.toNat < 16384 := by omega
            have hmod : (b0.toNat - 128 + 128 * b1.toNat) % 128
                = b0.toNat - 128 := by omega
            have hdiv : (b0.toNat - 128 + 128 * b1.toNat) / 128
                = b1.toNat := by omega
            have hback : b0.toNat - 128 + 128 = b0.toNat := by omega
            simp [encCompact, hn1, hn2, hmod, hdiv, hback]
        · have hb1' : 128 ≤ b1.toNat ∧ b1.toNat < 256 := by
            have hge := aux34_toNat_ge128 h1
            have hlt := UInt8.toNat_lt b1
            omega
          cases bs with
          | nil => simp [decCompact, h0, h1] at h
          | cons b2 bs =>
            by_cases h2 : b2 = 0 ∨ b2 > 3
            · simp [decCompact, h0, h1, h2] at h
            · simp only [decCompact, h0, h1, h2, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hb2 : 1 ≤ b2.toNat ∧ b2.toNat ≤ 3 := by
                have hne : b2 ≠ 0 := fun hb => h2 (Or.inl hb)
                have hle : ¬ b2 > 3 := fun hb => h2 (Or.inr hb)
                have hle' : b2.toNat ≤ 3 := by
                  obtain hlt | hge := Nat.lt_or_ge b2.toNat 4
                  · omega
                  · exfalso
                    apply hle
                    show (3 : UInt8) < b2
                    rw [UInt8.lt_iff_toNat_lt]
                    simpa using (show 3 < b2.toNat by omega)
                have hne' := aux34_toNat_ne_zero hne
                omega
              have hn1 : ¬ (b0.toNat - 128 + 128 * (b1.toNat - 128)
                  + 16384 * b2.toNat < 128) := by omega
              have hn2 : ¬ (b0.toNat - 128 + 128 * (b1.toNat - 128)
                  + 16384 * b2.toNat < 16384) := by omega
              have hmod : (b0.toNat - 128 + 128 * (b1.toNat - 128)
                  + 16384 * b2.toNat) % 128 = b0.toNat - 128 := by omega
              have hdivmod : (b0.toNat - 128 + 128 * (b1.toNat - 128)
                  + 16384 * b2.toNat) / 128 % 128 = b1.toNat - 128 := by omega
              have hdiv : (b0.toNat - 128 + 128 * (b1.toNat - 128)
                  + 16384 * b2.toNat) / 16384 = b2.toNat := by omega
              have hback0 : b0.toNat - 128 + 128 = b0.toNat := by omega
              have hback1 : b1.toNat - 128 + 128 = b1.toNat := by omega
              simp [encCompact, hn1, hn2, hmod, hdivmod, hdiv, hback0, hback1]

/-- Gabungan daftar byte-string. -/
def aux34_cat : List Bytes → Bytes
  | [] => []
  | x :: xs => x ++ aux34_cat xs

/-- Encoding kanonik satu instruksi. -/
def aux34_encIx (ix : CIx) : Bytes :=
  encLE 1 ix.progIdx ++ encCompact ix.accts.length
    ++ ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data

def aux34_encIxs : List CIx → Bytes
  | [] => []
  | ix :: ixs => aux34_encIx ix ++ aux34_encIxs ixs

/-- Encoding kanonik body message (header, keys, blockhash, instruksi). -/
def aux34_encBody (header : Header) (keys : List Pubkey) (bh : Bytes)
    (ixs : List CIx) : Bytes :=
  encLE 1 header.numSig ++ encLE 1 header.numROSigned
    ++ encLE 1 header.numROUnsigned ++ encCompact keys.length
    ++ aux34_cat keys ++ bh ++ encCompact ixs.length ++ aux34_encIxs ixs

/-- Encoding kanonik message utuh, termasuk byte versi dan tail v0. -/
def aux34_encMsg (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else [])
    ++ aux34_encBody m.header m.keys m.blockhash m.ixs
    ++ (if m.versioned then [0] else [])

theorem aux34_readKeys {n : Nat} :
    ∀ {bs : Bytes} {ks : List Pubkey} {r : Bytes},
      readKeys n bs = some (ks, r) → bs = aux34_cat ks ++ r ∧ ks.length = n := by
  induction n with
  | zero =>
    intro bs ks r h
    simp only [readKeys, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [aux34_cat]
  | succ n ih =>
    intro bs ks r h
    simp only [readKeys, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨k, r1⟩, hk, ⟨ks', r2⟩, hks, hfin⟩ := h
    obtain ⟨rfl, rfl⟩ := hfin
    dsimp only at *
    obtain ⟨_, hbs⟩ := aux34_takeN hk
    obtain ⟨hr1, hlen⟩ := ih hks
    refine ⟨?_, by simp [hlen]⟩
    rw [hbs, hr1]
    simp [aux34_cat, List.append_assoc]

theorem aux34_map_ofNat_toNat (bs : Bytes) :
    (bs.map UInt8.toNat).map UInt8.ofNat = bs := by
  rw [List.map_map]
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

theorem aux34_readIx {bs r : Bytes} {ix : CIx}
    (h : readIx bs = some (ix, r)) :
    bs = aux34_encIx ix ++ r := by
  simp only [readIx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p, r1⟩, hp, ⟨na, r2⟩, hna, ⟨as, r3⟩, has, ⟨nd, r4⟩, hnd,
    ⟨d, r5⟩, hd, hfin⟩ := h
  obtain ⟨rfl, rfl⟩ := hfin
  dsimp only at *
  obtain ⟨_, hbs⟩ := aux34_readLE hp
  have hr1 := aux34_decCompact hna
  obtain ⟨haslen, hr2⟩ := aux34_takeN has
  have hr3 := aux34_decCompact hnd
  obtain ⟨hdlen, hr4⟩ := aux34_takeN hd
  have hmap := aux34_map_ofNat_toNat as
  rw [hbs, hr1, hr2, hr3, hr4]
  simp [aux34_encIx, List.append_assoc, List.length_map, haslen, hdlen, hmap]

theorem aux34_readIxs {n : Nat} :
    ∀ {bs : Bytes} {ixs : List CIx} {r : Bytes},
      readIxs n bs = some (ixs, r) →
        bs = aux34_encIxs ixs ++ r ∧ ixs.length = n := by
  induction n with
  | zero =>
    intro bs ixs r h
    simp only [readIxs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [aux34_encIxs]
  | succ n ih =>
    intro bs ixs r h
    simp only [readIxs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ix, r1⟩, hix, ⟨ixs', r2⟩, hixs, hfin⟩ := h
    obtain ⟨rfl, rfl⟩ := hfin
    dsimp only at *
    have hbs := aux34_readIx hix
    obtain ⟨hr1, hlen⟩ := ih hixs
    refine ⟨?_, by simp [hlen]⟩
    rw [hbs, hr1]
    simp [aux34_encIxs, List.append_assoc]

theorem aux34_decodeBody {bs r : Bytes} {header : Header}
    {keys : List Pubkey} {bh : Bytes} {ixs : List CIx}
    (h : decodeBody bs = some (header, keys, bh, ixs, r)) :
    bs = aux34_encBody header keys bh ixs ++ r := by
  simp only [decodeBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨s, r1⟩, hs, ⟨ros, r2⟩, hros, ⟨rou, r3⟩, hrou, ⟨nk, r4⟩, hnk,
    ⟨keys', r5⟩, hkeys, ⟨bh', r6⟩, hbh, ⟨ni, r7⟩, hni, ⟨ixs', r8⟩, hixs,
    hfin⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hfin
  dsimp only at *
  obtain ⟨_, hbs⟩ := aux34_readLE hs
  obtain ⟨_, hr1⟩ := aux34_readLE hros
  obtain ⟨_, hr2⟩ := aux34_readLE hrou
  have hr3 := aux34_decCompact hnk
  obtain ⟨hr4, hkeyslen⟩ := aux34_readKeys hkeys
  obtain ⟨_, hr5⟩ := aux34_takeN hbh
  have hr6 := aux34_decCompact hni
  obtain ⟨hr7, hixslen⟩ := aux34_readIxs hixs
  rw [hbs, hr1, hr2, hr3, hr4, hr5, hr6, hr7, ← hkeyslen, ← hixslen]
  simp [aux34_encBody, List.append_assoc]

theorem aux34_lookupsTail {r : Bytes} (h : lookupsTail r = .ok ()) :
    r = [0] := by
  cases hdec : decCompact r with
  | none => simp [lookupsTail, hdec] at h
  | some x =>
    obtain ⟨n, r'⟩ := x
    cases n with
    | zero =>
      cases r' with
      | nil =>
        have hcanon := aux34_decCompact hdec
        simpa [encCompact] using hcanon
      | cons a r'' => simp [lookupsTail, hdec] at h
    | succ n => simp [lookupsTail, hdec] at h

/-- Message yang diterima decoder persis encoding kanoniknya. -/
theorem aux34_decodeMessage {bs : Bytes} {m : Msg}
    (h : decodeMessage bs = .ok m) :
    bs = aux34_encMsg m := by
  cases bs with
  | nil =>
    rw [aux34_decodeMessage_nil] at h
    cases h
  | cons b0 rest =>
    by_cases hlt : b0 < 0x80
    · rw [aux34_decodeMessage_lt hlt] at h
      cases hbody : decodeBody (b0 :: rest) with
      | none => simp [hbody, aux34_need_none, aux34_bind_error] at h
      | some x =>
        obtain ⟨header, keys, bh, ixs, r⟩ := x
        simp only [hbody, aux34_need_some, aux34_bind_ok] at h
        by_cases hr : r = []
        · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte,
            Except.ok.injEq] at h
          have hrecon := aux34_decodeBody hbody
          rw [hr, List.append_nil] at hrecon
          rw [hrecon, ← h]
          simp [aux34_encMsg]
        · have hrne : r ≠ [] := hr
          simp [hrne] at h
    · by_cases heq : b0 = 0x80
      · subst heq
        rw [aux34_decodeMessage_v0] at h
        cases hbody : decodeBody rest with
        | none => simp [hbody, aux34_need_none, aux34_bind_error] at h
        | some x =>
          obtain ⟨header, keys, bh, ixs, r⟩ := x
          simp only [hbody, aux34_need_some, aux34_bind_ok] at h
          cases htail : lookupsTail r with
          | error e => simp [htail, aux34_bind_error] at h
          | ok u =>
            simp only [htail, aux34_bind_ok, Except.ok.injEq] at h
            have hrecon := aux34_decodeBody hbody
            have htail' := aux34_lookupsTail htail
            rw [hrecon, htail', ← h]
            simp [aux34_encMsg]
      · rw [aux34_decodeMessage_bad hlt heq] at h
        cases h

/-- Transaksi yang diterima: count kanonik, signature, lalu message kanonik. -/
theorem aux34_decodeTx {bs : Bytes} {m : Msg}
    (h : decodeTx bs = .ok m) :
    ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
      bs = encCompact m.header.numSig ++ sigs ++ aux34_encMsg m := by
  rw [aux34_decodeTx_eq] at h
  cases hns : decCompact bs with
  | none => simp [hns, aux34_need_none, aux34_bind_error] at h
  | some x =>
    obtain ⟨ns, r1⟩ := x
    simp only [hns, aux34_need_some, aux34_bind_ok] at h
    cases htake : takeN (64 * ns) r1 with
    | none => simp [htake, aux34_need_none, aux34_bind_error] at h
    | some y =>
      obtain ⟨sigs, r2⟩ := y
      simp only [htake, aux34_need_some, aux34_bind_ok] at h
      cases hmsg : decodeMessage r2 with
      | error e => simp [hmsg, aux34_bind_error] at h
      | ok m' =>
        simp only [hmsg, aux34_bind_ok] at h
        by_cases hne : ns ≠ m'.header.numSig
        · simp [hne] at h
        · simp only [hne, ↓reduceIte, Except.ok.injEq] at h
          subst h
          have hns_eq : ns = m'.header.numSig := by
            simpa [ne_eq] using hne
          have hbs := aux34_decCompact hns
          obtain ⟨hsiglen, hr1⟩ := aux34_takeN htake
          have hr2 := aux34_decodeMessage hmsg
          refine ⟨sigs, by rw [hsiglen, hns_eq], ?_⟩
          rw [hbs, hr1, hr2, hns_eq]
          simp [List.append_assoc]

end LeanGuard

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hlen, hb⟩ := LeanGuard.aux34_decodeTx h
  obtain ⟨sigs', hlen', hb'⟩ := LeanGuard.aux34_decodeTx h'
  exact ⟨sigs, sigs', LeanGuard.aux34_encMsg m, hlen, hlen', hb, hb'⟩
