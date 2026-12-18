import LeanGuard

namespace LeanGuard

/-- Encoding little-endian dari nilai yang didecode mengembalikan byte aslinya. -/
theorem aux_encLE_decLE (bs : Bytes) : encLE bs.length (decLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := by have := UInt8.toNat_lt b; omega
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp only [List.length_cons, decLE, encLE, hmod, hdiv, ih]
    simp

theorem aux_decLE_lt (bs : Bytes) : decLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := by have := UInt8.toNat_lt b; omega
    simp only [decLE, List.length_cons, Nat.pow_succ]
    omega

theorem aux_takeN {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ bs = k ++ r := by
  unfold takeN at h
  by_cases hle : w ≤ bs.length
  · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [List.length_take, Nat.min_eq_left hle],
      (List.take_append_drop w bs).symm⟩
  · simp [hle] at h

theorem aux_readLE {w : Nat} {bs r : Bytes} {n : Nat} (h : readLE w bs = some (n, r)) :
    n < 256 ^ w ∧ bs = encLE w n ++ r := by
  cases htake : takeN w bs with
  | none => simp [readLE, htake] at h
  | some x =>
    obtain ⟨k, r'⟩ := x
    simp only [readLE, htake, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hklen, hbs⟩ := aux_takeN htake
    have henc : encLE w (decLE k) = k := by
      rw [← hklen]
      exact aux_encLE_decLE k
    have hlt : decLE k < 256 ^ w := by
      rw [← hklen]
      exact aux_decLE_lt k
    exact ⟨hlt, by rw [hbs, henc]⟩

theorem aux_done {α : Type} {a b : α} {r : Bytes} (h : done a r = some b) :
    r = [] ∧ b = a := by
  unfold done at h
  by_cases hr : r = []
  · simp [hr] at h
    exact ⟨hr, h.symm⟩
  · simp [hr] at h

/-- Satu `readLE` lalu `done`: bentuk cabang-cabang decoder yang paling umum. -/
theorem aux_readLE_done {α : Type} {w : Nat} {r : Bytes} {f : Nat → α} {op : α}
    (h : (do let (n, r') ← readLE w r; done (f n) r') = some op) :
    ∃ n, op = f n ∧ n < 256 ^ w ∧ r = encLE w n := by
  cases hread : readLE w r with
  | none => simp [hread] at h
  | some x =>
    obtain ⟨n, r'⟩ := x
    simp only [hread] at h
    obtain ⟨hr', rfl⟩ := aux_done h
    obtain ⟨hlt, hr⟩ := aux_readLE hread
    subst hr'
    exact ⟨n, rfl, hlt, by simpa using hr⟩

/-- Dua `readLE` berurutan lalu `done` (varian Checked). -/
theorem aux_readLE_readLE_done {α : Type} {w₁ w₂ : Nat} {r : Bytes}
    {f : Nat → Nat → α} {op : α}
    (h : (do let (a, r₁) ← readLE w₁ r; let (d, r₂) ← readLE w₂ r₁; done (f a d) r₂)
      = some op) :
    ∃ a d, op = f a d ∧ a < 256 ^ w₁ ∧ d < 256 ^ w₂ ∧
      r = encLE w₁ a ++ encLE w₂ d := by
  cases hread₁ : readLE w₁ r with
  | none => simp [hread₁] at h
  | some x =>
    obtain ⟨a, r₁⟩ := x
    simp only [hread₁] at h
    cases hread₂ : readLE w₂ r₁ with
    | none => simp [hread₂] at h
    | some y =>
      obtain ⟨d, r₂⟩ := y
      simp [hread₂] at h
      obtain ⟨hr₂, rfl⟩ := aux_done h
      obtain ⟨hlt₁, hr⟩ := aux_readLE hread₁
      obtain ⟨hlt₂, hr₁⟩ := aux_readLE hread₂
      subst hr₂
      exact ⟨a, d, rfl, hlt₁, hlt₂, by rw [hr, hr₁]; simp⟩

/-- Satu `takeN` lalu `done` (varian escrow berkunci/berargumen tetap). -/
theorem aux_takeN_done {α : Type} {w : Nat} {r : Bytes} {f : Bytes → α} {op : α}
    (h : (do let (k, r') ← takeN w r; done (f k) r') = some op) :
    ∃ k, op = f k ∧ k.length = w ∧ r = k := by
  cases htake : takeN w r with
  | none => simp [htake] at h
  | some x =>
    obtain ⟨k, r'⟩ := x
    simp only [htake] at h
    obtain ⟨hr', rfl⟩ := aux_done h
    obtain ⟨hklen, hr⟩ := aux_takeN htake
    subst hr'
    exact ⟨k, rfl, hklen, by simpa using hr⟩

theorem aux_decodeSystem {d : Bytes} {op : Op} (h : decodeSystem d = some op) :
    op.kind = .system ∧ op.WellFormed ∧ encodeOp op = d := by
  rcases d with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, r⟩⟩⟩⟩
  · simp [decodeSystem] at h
  · simp [decodeSystem] at h
  · simp [decodeSystem] at h
  · simp [decodeSystem] at h
  · by_cases h₀ : b₀ = 2
    · subst h₀
      by_cases h₁ : b₁ = 0
      · subst h₁
        by_cases h₂ : b₂ = 0
        · subst h₂
          by_cases h₃ : b₃ = 0
          · subst h₃
            simp only [decodeSystem] at h
            obtain ⟨n, rfl, hlt, hr⟩ := aux_readLE_done h
            refine ⟨rfl, ?_, ?_⟩
            · show n < 2 ^ 64
              omega
            · simp [encodeOp, hr]
          · exfalso
            unfold decodeSystem at h
            split at h <;> simp_all
        · exfalso
          unfold decodeSystem at h
          split at h <;> simp_all
      · exfalso
        unfold decodeSystem at h
        split at h <;> simp_all
    · exfalso
      unfold decodeSystem at h
      split at h <;> simp_all

theorem aux_decodeToken {d : Bytes} {op : Op} (h : decodeToken d = some op) :
    op.kind = .token ∧ op.WellFormed ∧ encodeOp op = d := by
  rcases d with _ | ⟨t, r⟩
  · simp [decodeToken] at h
  · by_cases ht : t = 3
    · subst ht
      simp only [decodeToken] at h
      obtain ⟨a, rfl, hlt, hr⟩ := aux_readLE_done h
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64
        omega
      · simp [encodeOp, hr]
    by_cases ht : t = 12
    · subst ht
      simp only [decodeToken] at h
      obtain ⟨a, d, rfl, hlt₁, hlt₂, hr⟩ := aux_readLE_readLE_done h
      refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
      · show a < 2 ^ 64
        omega
      · show d < 2 ^ 8
        omega
      · simp [encodeOp, hr]
    by_cases ht : t = 4
    · subst ht
      simp only [decodeToken] at h
      obtain ⟨a, rfl, hlt, hr⟩ := aux_readLE_done h
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64
        omega
      · simp [encodeOp, hr]
    by_cases ht : t = 13
    · subst ht
      simp only [decodeToken] at h
      obtain ⟨a, d, rfl, hlt₁, hlt₂, hr⟩ := aux_readLE_readLE_done h
      refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
      · show a < 2 ^ 64
        omega
      · show d < 2 ^ 8
        omega
      · simp [encodeOp, hr]
    by_cases ht : t = 6
    · subst ht
      simp only [decodeToken] at h
      cases hread : readLE 1 r with
      | none => simp [hread] at h
      | some x =>
        obtain ⟨a, r₁⟩ := x
        simp only [hread] at h
        obtain ⟨hlt, hr⟩ := aux_readLE hread
        cases hopt : decodeOptKey r₁ with
        | none => simp [hopt] at h
        | some y =>
          obtain ⟨k, r₂⟩ := y
          simp [hopt] at h
          obtain ⟨hr₂, rfl⟩ := aux_done h
          subst hr₂
          have ha : a < 2 ^ 8 := by omega
          cases k with
          | none =>
            have hr₁ : r₁ = [0] := by
              rcases r₁ with _ | ⟨b, r₁'⟩
              · simp [decodeOptKey] at hopt
              · by_cases hb : b = 0
                · subst hb
                  simp only [decodeOptKey, Option.some.injEq, Prod.mk.injEq] at hopt
                  obtain ⟨-, hr₁'⟩ := hopt
                  simp [hr₁']
                · exfalso
                  unfold decodeOptKey at hopt
                  split at hopt <;> simp_all
            refine ⟨rfl, ⟨ha, by simp⟩, ?_⟩
            simp [encodeOp, hr, hr₁]
          | some key =>
            have hkey : key.length = 32 ∧ r₁ = 1 :: key := by
              rcases r₁ with _ | ⟨b, r₁'⟩
              · simp [decodeOptKey] at hopt
              · by_cases hb : b = 1
                · subst hb
                  simp only [decodeOptKey, Option.map_eq_some_iff] at hopt
                  obtain ⟨⟨k', r₂'⟩, htake, hpair⟩ := hopt
                  simp only [Prod.mk.injEq] at hpair
                  obtain ⟨hpair1, rfl⟩ := hpair
                  injection hpair1 with hpair1'
                  subst hpair1'
                  obtain ⟨hklen, hr₁'⟩ := aux_takeN htake
                  exact ⟨hklen, by rw [hr₁']; simp⟩
                · exfalso
                  unfold decodeOptKey at hopt
                  split at hopt <;> simp_all
            refine ⟨rfl, ⟨ha, by
              intro key' hk
              injection hk with hk'
              subst hk'
              exact hkey.1⟩, ?_⟩
            simp [encodeOp, hr, hkey.2]
    by_cases ht : t = 9
    · subst ht
      simp only [decodeToken] at h
      obtain ⟨hr, rfl⟩ := aux_done h
      subst hr
      exact ⟨rfl, trivial, rfl⟩
    by_cases ht : t = 8
    · subst ht
      simp only [decodeToken] at h
      obtain ⟨a, rfl, hlt, hr⟩ := aux_readLE_done h
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64
        omega
      · simp [encodeOp, hr]
    by_cases ht : t = 15
    · subst ht
      simp only [decodeToken] at h
      obtain ⟨a, d, rfl, hlt₁, hlt₂, hr⟩ := aux_readLE_readLE_done h
      refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
      · show a < 2 ^ 64
        omega
      · show d < 2 ^ 8
        omega
      · simp [encodeOp, hr]
    · exfalso
      unfold decodeToken at h
      split at h <;> simp_all

theorem aux_decodeComputeBudget {d : Bytes} {op : Op}
    (h : decodeComputeBudget d = some op) :
    op.kind = .computeBudget ∧ op.WellFormed ∧ encodeOp op = d := by
  rcases d with _ | ⟨t, r⟩
  · simp [decodeComputeBudget] at h
  · by_cases ht : t = 2
    · subst ht
      simp only [decodeComputeBudget] at h
      obtain ⟨u, rfl, hlt, hr⟩ := aux_readLE_done h
      refine ⟨rfl, ?_, ?_⟩
      · show u < 2 ^ 32
        omega
      · simp [encodeOp, hr]
    by_cases ht : t = 3
    · subst ht
      simp only [decodeComputeBudget] at h
      obtain ⟨p, rfl, hlt, hr⟩ := aux_readLE_done h
      refine ⟨rfl, ?_, ?_⟩
      · show p < 2 ^ 64
        omega
      · simp [encodeOp, hr]
    · exfalso
      unfold decodeComputeBudget at h
      split at h <;> simp_all

theorem aux_decodeEsc {d : Bytes} {e : EscOp} (h : decodeEsc d = some e) :
    Op.WellFormed (.esc e) ∧ encodeOp (.esc e) = d := by
  rcases d with _ | ⟨t, r⟩
  · simp [decodeEsc] at h
  · by_cases ht : t = 0
    · subst ht
      simp only [decodeEsc] at h
      obtain ⟨a, rfl, hlen, hr⟩ := aux_takeN_done h
      exact ⟨hlen, by simp [encodeOp, hr]⟩
    by_cases ht : t = 1
    · subst ht
      simp only [decodeEsc] at h
      obtain ⟨k, rfl, hlen, hr⟩ := aux_takeN_done h
      exact ⟨hlen, by simp [encodeOp, hr]⟩
    by_cases ht : t = 2
    · subst ht
      simp only [decodeEsc] at h
      cases htake₁ : takeN 32 r with
      | none => simp [htake₁] at h
      | some x₁ =>
        obtain ⟨ph, r₁⟩ := x₁
        simp only [htake₁] at h
        cases htake₂ : takeN 32 r₁ with
        | none => simp [htake₂] at h
        | some x₂ =>
          obtain ⟨pay, r₂⟩ := x₂
          simp [htake₂] at h
          cases htake₃ : takeN 32 r₂ with
          | none => simp [htake₃] at h
          | some x₃ =>
            obtain ⟨salt, r₃⟩ := x₃
            simp only [htake₃, Option.bind_some] at h
            cases hread : readLE 4 r₃ with
            | none => simp [hread] at h
            | some x₄ =>
              obtain ⟨n, r₄⟩ := x₄
              simp only [hread, Option.bind_some] at h
              cases htake₄ : takeN n r₄ with
              | none => simp [htake₄] at h
              | some x₅ =>
                obtain ⟨proof, r₅⟩ := x₅
                simp only [htake₄, Option.bind_some] at h
                cases htake₅ : takeN 105 r₅ with
                | none => simp [htake₅] at h
                | some x₆ =>
                  obtain ⟨pv, r₆⟩ := x₆
                  simp only [htake₅, Option.bind_some] at h
                  obtain ⟨hr₆, rfl⟩ := aux_done h
                  subst hr₆
                  obtain ⟨hph, hr⟩ := aux_takeN htake₁
                  obtain ⟨hpay, hr₁⟩ := aux_takeN htake₂
                  obtain ⟨hsalt, hr₂⟩ := aux_takeN htake₃
                  obtain ⟨hn, hr₃⟩ := aux_readLE hread
                  obtain ⟨hproof, hr₄⟩ := aux_takeN htake₄
                  obtain ⟨hpv, hr₅⟩ := aux_takeN htake₅
                  have hn' : proof.length < 2 ^ 32 := by
                    rw [hproof]
                    omega
                  refine ⟨⟨hph, hpay, hsalt, hn', hpv⟩, ?_⟩
                  simp only [encodeOp]
                  rw [hr, hr₁, hr₂, hr₃, hr₄, hr₅, ← hproof]
                  simp
    by_cases ht : t = 3
    · subst ht
      rcases r with _ | ⟨x, r'⟩
      · simp only [decodeEsc, Option.some.injEq] at h
        subst h
        exact ⟨trivial, rfl⟩
      · exfalso
        unfold decodeEsc at h
        split at h <;> simp_all
    by_cases ht : t = 4
    · subst ht
      rcases r with _ | ⟨x, r'⟩
      · simp only [decodeEsc, Option.some.injEq] at h
        subst h
        exact ⟨trivial, rfl⟩
      · exfalso
        unfold decodeEsc at h
        split at h <;> simp_all
    by_cases ht : t = 5
    · subst ht
      simp only [decodeEsc] at h
      obtain ⟨k, rfl, hlen, hr⟩ := aux_takeN_done h
      exact ⟨hlen, by simp [encodeOp, hr]⟩
    · exfalso
      unfold decodeEsc at h
      split at h <;> simp_all

theorem aux_decodeAta {d : Bytes} {op : Op} (h : decodeAta d = some op) :
    op.kind = .ata ∧ op.WellFormed ∧ encodeOp op = d := by
  rcases d with _ | ⟨t, _ | ⟨x, r⟩⟩
  · simp [decodeAta] at h
  · by_cases ht : t = 1
    · subst ht
      simp only [decodeAta, Option.some.injEq] at h
      subst h
      exact ⟨rfl, trivial, rfl⟩
    · exfalso
      unfold decodeAta at h
      split at h <;> simp_all
  · exfalso
    unfold decodeAta at h
    split at h <;> simp_all

end LeanGuard

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    simp only [decodeOp] at h
    exact LeanGuard.aux_decodeSystem h
  | token =>
    simp only [decodeOp] at h
    exact LeanGuard.aux_decodeToken h
  | computeBudget =>
    simp only [decodeOp] at h
    exact LeanGuard.aux_decodeComputeBudget h
  | escrow =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨hwf, henc⟩ := LeanGuard.aux_decodeEsc he
    exact ⟨rfl, hwf, henc⟩
  | ata =>
    simp only [decodeOp] at h
    exact LeanGuard.aux_decodeAta h
  | memo =>
    simp only [decodeOp, Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
