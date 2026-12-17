import Proofs.Upper.BinaryInput.Codec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! An instrumented word parser. A scalar recursion charges dispatch,
bit access, and a linear allowance for arithmetic on the remaining
binary digits. Combining parsers charges constructor and branch overhead. -/

namespace VASS.Ordinary.Binary.Work

private abbrev Result (α : Type) := Option (α × Word) × ℕ
private abbrev Read (α : Type) := Word → Result α

private def emit (a : α) (w : Word) : Result α := (some (a, w), 1)
private def reject : Result α := (none, 1)

private def mapped (f : α → β) (extra : ℕ) (r : Result α) : Result β :=
  (r.1.map (fun x => (f x.1, x.2)), r.2 + extra)

private def appendRead (r : Read α) (s : α → Read β) (make : α → β → γ) : Read γ :=
  fun w =>
    let x := r w
    match x.1 with
    | none => (none, x.2 + 1)
    | some (a, rest) =>
      let y := s a rest
      (y.1.map (fun b => (make a b.1, b.2)), x.2 + y.2 + 2)

private theorem append_result (r : Read α) (s : α → Read β) (make : α → β → γ) (w : Word) :
    (appendRead r s make w).1 = (do
      let (a, rest) ← (r w).1
      let (b, rest) ← (s a rest).1
      pure (make a b, rest)) := by
  cases hr : (r w).1 with
  | none => simp [appendRead, hr]
  | some value =>
    obtain ⟨a, rest⟩ := value
    cases hs : (s a rest).1 <;> simp [appendRead, hr, hs]

private def Fits (r : Read α) (size : α → ℕ) (n k : ℕ) : Prop :=
  ∀ w : Word, w.length ≤ n →
    (r w).2 ≤ k ∧
    ∀ a tail, (r w).1 = some (a, tail) → size a + tail.length ≤ w.length

private theorem Fits.more (h : Fits r size n k) (hk : k ≤ l) : Fits r size n l :=
  fun w hw => ⟨(h w hw).1.trans hk, (h w hw).2⟩

private theorem append_fits (hr : Fits r aSize n k)
    (hs : ∀ a, aSize a ≤ n → Fits (s a) bSize n l)
    (hmake : ∀ a b, size (make a b) ≤ aSize a + bSize b) :
    Fits (appendRead r s make) size n (k + l + 2) := by
  intro w hw
  obtain ⟨hwork, hsize⟩ := hr w hw
  cases he : (r w).1 with
  | none =>
    refine ⟨?_, ?_⟩
    · simp [appendRead, he]
      omega
    · simp [appendRead, he]
  | some first =>
    obtain ⟨a, rest⟩ := first
    have hrest := hsize a rest he
    obtain ⟨hwork', hsize'⟩ := hs a (by omega) rest (by omega)
    simp only [appendRead, he]
    refine ⟨by omega, ?_⟩
    intro a' tail hout
    cases he' : (s a rest).1 with
    | none => simp [he'] at hout
    | some second =>
      obtain ⟨b, endWord⟩ := second
      simp [he'] at hout
      obtain ⟨rfl, rfl⟩ := hout
      have hrest' := hsize' b endWord he'
      have hcombine := hmake a b
      omega

private def readCount : Read ℕ
  | [] => reject
  | false :: w => emit 0 w
  | true :: w => mapped Nat.succ (w.length + 3) (readCount w)

private def readNat : Read ℕ
  | false :: w => emit 0 w
  | true :: b :: w => mapped (Nat.bit b) (w.length + 3) (readNat w)
  | _ => reject

private def signed (flag : Bool) (n : ℕ) : ℤ :=
  if flag then Int.negOfNat n else Int.ofNat n

private def readInt : Read ℤ
  | [] => reject
  | b :: w => mapped (signed b) (w.length + 3) (readNat w)

private theorem count_result (w : Word) : (readCount w).1 = Internal.readCount w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rfl
    · change ((readCount w).1.map (fun x => (x.1 + 1, x.2))) = (do
        let (a, rest) ← Internal.readCount w
        pure (a + 1, rest))
      rw [ih]
      cases Internal.readCount w <;> rfl

private theorem nat_result (w : Word) : (readNat w).1 = Internal.readNat w := by
  cases w with
  | nil => rfl
  | cons b w =>
    cases b
    · rfl
    · cases w with
      | nil => rfl
      | cons bit w =>
        change ((readNat w).1.map (fun x => (Nat.bit bit x.1, x.2))) = (do
          let (a, rest) ← Internal.readNat w
          pure (Nat.bit bit a, rest))
        rw [nat_result w]
        cases Internal.readNat w <;> rfl
termination_by w.length

private theorem int_result (w : Word) : (readInt w).1 = Internal.readInt w := by
  cases w with
  | nil => rfl
  | cons b w =>
    change ((readNat w).1.map (fun x => (signed b x.1, x.2))) = (do
      let (a, rest) ← Internal.readNat w
      pure (signed b a, rest))
    rw [nat_result]
    cases Internal.readNat w <;> rfl

private theorem scalar_add (s k : ℕ) (h : k ≤ (s + 2)^2) :
    k + (s + 3) ≤ (s + 1 + 2)^2 := by
  have h' : (s + 2)^2 + (s + 3) ≤ (s + 1 + 2)^2 := by nlinarith
  omega

private theorem count_spec (w : Word) : (readCount w).2 ≤ (w.length + 2)^2 ∧
    ∀ a tail, (readCount w).1 = some (a, tail) → a + tail.length ≤ w.length := by
  induction w with
  | nil => simp [readCount, reject]
  | cons b w ih =>
    cases b
    · simp [readCount, emit]
      exact Nat.one_le_pow _ _ (by omega)
    · constructor
      · exact scalar_add _ _ ih.1
      · intro a tail he
        cases hx : (readCount w).1 with
        | none => simp [readCount, mapped, hx] at he
        | some x =>
          obtain ⟨k, rest⟩ := x
          simp [readCount, mapped, hx] at he
          obtain ⟨rfl, rfl⟩ := he
          have hk := ih.2 k rest hx
          simp only [List.length_cons]
          omega

private theorem bit_size_le (b : Bool) (a : ℕ) : (Nat.bit b a).size ≤ a.size + 1 := by
  by_cases h : Nat.bit b a = 0
  · simp [h]
  · rw [Nat.size_bit h]

private theorem nat_spec (w : Word) : (readNat w).2 ≤ (w.length + 2)^2 ∧
    ∀ a tail, (readNat w).1 = some (a, tail) → a.size + 1 + tail.length ≤ w.length := by
  cases w with
  | nil => simp [readNat, reject]
  | cons b w =>
    cases b
    · simp [readNat, emit, Nat.add_comm]
      exact Nat.one_le_pow _ _ (by omega)
    · cases w with
      | nil => simp [readNat, reject]
      | cons bit w =>
        have ih := nat_spec w
        constructor
        · exact (scalar_add _ _ ih.1).trans (Nat.pow_le_pow_left (by simp) _)
        · intro a tail he
          cases hx : (readNat w).1 with
          | none => simp [readNat, mapped, hx] at he
          | some x =>
            obtain ⟨k, rest⟩ := x
            simp [readNat, mapped, hx] at he
            obtain ⟨rfl, rfl⟩ := he
            have hs := ih.2 k rest hx
            have hb := bit_size_le bit k
            simp only [List.length_cons]
            omega
termination_by w.length

private theorem signed_abs (b : Bool) (n : ℕ) : (signed b n).natAbs = n := by
  cases b <;> cases n <;> rfl

private theorem int_spec (w : Word) : (readInt w).2 ≤ (w.length + 2)^2 ∧
    ∀ a tail, (readInt w).1 = some (a, tail) → a.natAbs.size + 2 + tail.length ≤ w.length := by
  cases w with
  | nil => simp [readInt, reject]
  | cons b w =>
    have ih := nat_spec w
    constructor
    · exact scalar_add _ _ ih.1
    · intro a tail he
      cases hx : (readNat w).1 with
      | none => simp [readInt, mapped, hx] at he
      | some x =>
        obtain ⟨k, rest⟩ := x
        simp [readInt, mapped, hx] at he
        obtain ⟨rfl, rfl⟩ := he
        have hs := ih.2 k rest hx
        rw [signed_abs]
        simp only [List.length_cons]
        omega

private theorem count_fits (n : ℕ) : Fits readCount id n ((n + 2)^2) := by
  intro w hw
  exact ⟨(count_spec w).1.trans (Nat.pow_le_pow_left (by omega) _), (count_spec w).2⟩

private theorem nat_fits (n : ℕ) : Fits readNat (fun a => a.size + 1) n ((n + 2)^2) := by
  intro w hw
  exact ⟨(nat_spec w).1.trans (Nat.pow_le_pow_left (by omega) _), (nat_spec w).2⟩

private theorem int_fits (n : ℕ) : Fits readInt (fun a => a.natAbs.size + 2) n ((n + 2)^2) := by
  intro w hw
  exact ⟨(int_spec w).1.trans (Nat.pow_le_pow_left (by omega) _), (int_spec w).2⟩


private def foldCost (n k : ℕ) := (n + 1) * (k + 3)

private def readVector (r : Read α) : (n : ℕ) → Read (Fin n → α)
  | 0 => emit Fin.elim0
  | n + 1 => appendRead r (fun _ => readVector r n)
      (Fin.cons (α := fun _ : Fin (n + 1) => α))

private def readList (r : Read α) : ℕ → Read (List α)
  | 0 => emit []
  | n + 1 => appendRead r (fun _ => readList r n) List.cons

private theorem vector_result (r : Read α) (n : ℕ) (w : Word) :
    (readVector r n w).1 = Internal.readVector (fun w => (r w).1) n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [readVector, append_result]
    simp_rw [ih]
    rfl

private theorem list_result (r : Read α) (n : ℕ) (w : Word) :
    (readList r n w).1 = Internal.readList (fun w => (r w).1) n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [readList, append_result]
    simp_rw [ih]
    rfl

private theorem vector_fits (h : Fits r size n k) (d : ℕ) :
    Fits (readVector r d) (fun f => ∑ i, size (f i)) n (foldCost d k) := by
  induction d with
  | zero =>
    intro w hw
    simp [readVector, emit, foldCost]
  | succ d ih =>
    apply (append_fits h (fun _ _ => ih) ?_).more ?_
    · intro a b
      simp [Fin.sum_univ_succ]
    · simp only [foldCost, Nat.add_mul, Nat.one_mul]
      omega

private theorem list_fits (h : Fits r size n k) (d : ℕ) :
    Fits (readList r d) (fun xs => (xs.map size).sum) n (foldCost d k) := by
  induction d with
  | zero =>
    intro w hw
    simp [readList, emit, foldCost]
  | succ d ih =>
    apply (append_fits h (fun _ _ => ih) ?_).more ?_
    · intro a b
      simp
    · simp only [foldCost, Nat.add_mul, Nat.one_mul]
      omega

private theorem list_length (r : Read α) (n : ℕ) (w tail : Word) (xs : List α)
    (h : (readList r n w).1 = some (xs, tail)) : xs.length = n := by
  induction n generalizing w xs tail with
  | zero => simp [readList, emit] at h; simp [h.1.symm]
  | succ n ih =>
    rw [readList] at h
    cases he : (r w).1 with
    | none => simp [appendRead, he] at h
    | some x =>
      obtain ⟨a, rest⟩ := x
      cases he' : (readList r n rest).1 with
      | none => simp [appendRead, he, he'] at h
      | some y =>
        obtain ⟨b, endWord⟩ := y
        simp [appendRead, he, he'] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [List.length_cons, ih rest endWord b he']

private def readConfig (d : ℕ) : Read (Config d) :=
  appendRead readNat (fun _ => readVector readNat d) Config.mk

private def arcTail (d : ℕ) : Read (ℕ × (Fin d → ℤ)) :=
  appendRead readNat (fun _ => readVector readInt d) Prod.mk

private def readArc (d : ℕ) : Read (Arc d) :=
  appendRead readNat (fun _ => arcTail d) (fun src x => ⟨src, x.1, x.2⟩)

private theorem config_result (d : ℕ) (w : Word) :
    (readConfig d w).1 = Internal.readConfig d w := by
  rw [readConfig, append_result]
  simp_rw [vector_result, nat_result]
  rfl

private theorem arc_result (d : ℕ) (w : Word) :
    (readArc d w).1 = Internal.readArc d w := by
  rw [readArc, append_result]
  simp_rw [arcTail, append_result, vector_result, nat_result, int_result]
  change (do
    let (src, rest) ← Internal.readNat w
    let ((dst, change), rest) ← (do
      let (dst, rest) ← Internal.readNat rest
      let (change, rest) ← Internal.readVector Internal.readInt d rest
      pure ((dst, change), rest))
    pure ((⟨src, dst, change⟩ : Arc d), rest)) = _
  change _ = (do
    let (src, rest) ← Internal.readNat w
    let (dst, rest) ← Internal.readNat rest
    let (change, rest) ← Internal.readVector Internal.readInt d rest
    pure ((⟨src, dst, change⟩ : Arc d), rest))
  simp [Option.bind_assoc]

private def scalarCost (n : ℕ) := (n + 2)^2
private def configCost (d n : ℕ) := scalarCost n + foldCost d (scalarCost n) + 2
private def arcCost (d n : ℕ) := scalarCost n + configCost d n + 2

private theorem config_fits (d n : ℕ) : Fits (readConfig d) Config.size n (configCost d n) :=
  append_fits (nat_fits n) (fun _ _ => vector_fits (nat_fits n) d) (fun _ _ => le_rfl)

private theorem arc_fits (d n : ℕ) : Fits (readArc d) Arc.size n (arcCost d n) := by
  have hTail : Fits (arcTail d) (fun x => x.1.size + 1 + (∑ i, ((x.2 i).natAbs.size + 2))) n
      (configCost d n) :=
    append_fits (nat_fits n) (fun _ _ => vector_fits (int_fits n) d) (fun _ _ => le_rfl)
  apply append_fits (nat_fits n) (fun _ _ => hTail)
  intro a b
  simp only [Arc.size]
  omega


private def readHeader : Read (ℕ × ℕ) := appendRead readCount (fun _ => readCount) Prod.mk

private def readBody (d m : ℕ) : Read (Instance d) :=
  appendRead (readConfig d) (fun _ =>
    appendRead (readConfig d) (fun _ => readList (readArc d) m) Prod.mk)
    (fun source x => ⟨source, x.1, x.2⟩)

private def bodySize {d : ℕ} (A : Instance d) :=
  A.source.size + A.target.size + (A.graph.map Arc.size).sum

private def bodyCost (d m n : ℕ) :=
  configCost d n + (configCost d n + foldCost m (arcCost d n) + 2) + 2

private def rawCost (n : ℕ) :=
  scalarCost n + scalarCost n + 2 + bodyCost n n n + 2

private def readRaw : Read (Σ d, Instance d) := fun w =>
  let h := readHeader w
  match h.1 with
  | none => (none, h.2 + 1)
  | some ((d, m), rest) =>
    let body := readBody d m rest
    (body.1.map (fun x => (⟨d, x.1⟩, x.2)), h.2 + body.2 + 2)

private theorem header_result (w : Word) : (readHeader w).1 = (do
    let (d, rest) ← Internal.readCount w
    let (m, rest) ← Internal.readCount rest
    pure ((d, m), rest)) := by
  rw [readHeader, append_result]
  simp_rw [count_result]

private theorem body_result (d m : ℕ) (w : Word) : (readBody d m w).1 = (do
    let (source, rest) ← Internal.readConfig d w
    let (target, rest) ← Internal.readConfig d rest
    let (graph, rest) ← Internal.readList (Internal.readArc d) m rest
    pure (⟨source, target, graph⟩, rest)) := by
  rw [readBody, append_result]
  simp_rw [append_result, list_result, config_result, arc_result]
  simp [Option.bind_assoc]

private theorem raw_result (w : Word) : Internal.decodePayload w = (do
    let (A, rest) ← (readRaw w).1
    if rest.isEmpty then some A else none) := by
  change (do
    let (d, rest) ← Internal.readCount w
    let (m, rest) ← Internal.readCount rest
    let (source, rest) ← Internal.readConfig d rest
    let (target, rest) ← Internal.readConfig d rest
    let (graph, rest) ← Internal.readList (Internal.readArc d) m rest
    if rest.isEmpty then some (⟨d, ⟨source, target, graph⟩⟩ : Σ d, Instance d) else none) = _
  unfold readRaw
  simp only [header_result]
  cases h : Internal.readCount w with
  | none => rfl
  | some first =>
    obtain ⟨d, rest⟩ := first
    cases h' : Internal.readCount rest with
    | none => simp [Bind.bind, Option.bind, h']
    | some second =>
      obtain ⟨m, rest'⟩ := second
      simp only [Bind.bind, Option.bind_some, h']
      rw [body_result]
      simp [Option.bind_assoc, Option.map_eq_bind]

private theorem header_fits (n : ℕ) :
    Fits readHeader (fun p => p.1 + p.2) n (scalarCost n + scalarCost n + 2) :=
  append_fits (count_fits n) (fun _ _ => count_fits n) fun _ _ => le_rfl

private theorem body_fits (d m n : ℕ) : Fits (readBody d m) bodySize n (bodyCost d m n) := by
  have hTail : Fits (appendRead (readConfig d) (fun _ => readList (readArc d) m) Prod.mk)
      (fun x => x.1.size + (x.2.map Arc.size).sum) n
      (configCost d n + foldCost m (arcCost d n) + 2) :=
    append_fits (config_fits d n) (fun _ _ => list_fits (arc_fits d n) m) (fun _ _ => le_rfl)
  apply append_fits (config_fits d n) (fun _ _ => hTail)
  intro a b
  simp [bodySize, Nat.add_assoc]

private theorem body_length {d m : ℕ} (w tail : Word) (A : Instance d)
    (h : (readBody d m w).1 = some (A, tail)) : A.graph.length = m := by
  unfold readBody at h
  simp_rw [append_result] at h
  cases h₁ : (readConfig d w).1 with
  | none => simp [h₁] at h
  | some s =>
    obtain ⟨source, rest⟩ := s
    cases h₂ : (readConfig d rest).1 with
    | none => simp [h₁, h₂] at h
    | some t =>
      obtain ⟨target, rest'⟩ := t
      cases h₃ : (readList (readArc d) m rest').1 with
      | none => simp [h₁, h₂, h₃] at h
      | some g =>
        obtain ⟨graph, rest''⟩ := g
        simp [h₁, h₂, h₃] at h
        obtain ⟨rfl, rfl⟩ := h
        exact list_length (readArc d) m rest' rest'' graph h₃

private theorem bodyCost_mono (hd : d ≤ D) (hm : m ≤ M) :
    bodyCost d m n ≤ bodyCost D M n := by
  unfold bodyCost arcCost configCost foldCost
  gcongr

private theorem raw_spec (w : Word) : (readRaw w).2 ≤ rawCost w.length ∧
    ∀ (A : Σ d, Instance d) tail, (readRaw w).1 = some (A, tail) →
      A.2.size + tail.length ≤ w.length := by
  obtain ⟨hWork, hSize⟩ := header_fits w.length w le_rfl
  cases hh : (readHeader w).1 with
  | none =>
    refine ⟨?_, ?_⟩
    · simp [readRaw, hh, rawCost]
      omega
    · simp [readRaw, hh]
  | some out =>
    obtain ⟨⟨d, m⟩, rest⟩ := out
    have hs := hSize (d, m) rest hh
    change d + m + rest.length ≤ w.length at hs
    have hd : d ≤ w.length := by omega
    have hm : m ≤ w.length := by omega
    obtain ⟨hwork', hsize'⟩ := body_fits d m w.length rest (by omega)
    refine ⟨?_, ?_⟩
    · have hbody := bodyCost_mono (n := w.length) hd hm
      simp only [readRaw, hh, rawCost]
      omega
    · intro A tail h
      cases hb : (readBody d m rest).1 with
      | none => simp [readRaw, hh, hb] at h
      | some x =>
        obtain ⟨B, tail'⟩ := x
        simp [readRaw, hh, hb] at h
        obtain ⟨rfl, rfl⟩ := h
        have hbody := hsize' B tail' hb
        have hlen := body_length rest tail' B hb
        simp only [Instance.size, bodySize, hlen] at hbody ⊢
        omega


/-- Charge one pass for every binary division and constant work for each
continuation bit, plus allocation of the terminal marker. -/
private def bitWriteWork : Word → ℕ
  | [] => 2
  | _ :: bits => bitWriteWork bits + (bits.length + 7)

private theorem bitWrite_le (bits : Word) : bitWriteWork bits ≤ (bits.length + 3)^2 := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    have h : (bits.length + 3)^2 + (bits.length + 7) ≤ (bits.length + 1 + 3)^2 := by
      nlinarith [Nat.zero_le bits.length]
    exact (Nat.add_le_add_right ih _).trans h

private def natWriteWork (n : ℕ) := bitWriteWork n.bits
private def intWriteWork (z : ℤ) := natWriteWork z.natAbs + 1

private def configWriteWork {d : ℕ} (x : Config d) :=
  natWriteWork x.pc + (∑ i, (natWriteWork (x.stock i) + 3)) + 3

private def arcWriteWork {d : ℕ} (a : Arc d) :=
  natWriteWork a.src + natWriteWork a.dst + (∑ i, (intWriteWork (a.change i) + 3)) + 3

/-- Each header count needs one pass to allocate and one to append.
Field traversals are charged above. Six passes over the exact encoded
length cover concatenations, including the copies at record boundaries. -/
private def encoderWork {d : ℕ} (A : Instance d) :=
  (2*d + 2*A.graph.length + 6) + configWriteWork A.source + configWriteWork A.target +
    (A.graph.map arcWriteWork).sum + 4 + 6 * (encodeInstance A).length

private def fieldBudget (n : ℕ) := (n + 3)^2 + 6
private def configWriteBudget (n : ℕ) := fieldBudget n + n * fieldBudget n + 3
private def arcWriteBudget (n : ℕ) :=
  fieldBudget n + fieldBudget n + n * fieldBudget n + 3
private def encodeBudget (n : ℕ) :=
  (2*n + 2*n + 6) + configWriteBudget n + configWriteBudget n +
    n * arcWriteBudget n + 4 + 6 * (2 * (n + 1))

private theorem natWrite_le (h : a.size ≤ n) : natWriteWork a ≤ (n + 3)^2 := by
  have hb := bitWrite_le a.bits
  rw [Nat.size_eq_bits_len] at hb
  exact hb.trans (Nat.pow_le_pow_left (by omega) _)

private theorem config_write_le {d n : ℕ} (x : Config d) (hd : d ≤ n) (hx : x.size ≤ n) :
    configWriteWork x ≤ configWriteBudget n := by
  have hpc : x.pc.size ≤ n := by unfold Config.size at hx; omega
  have hsum :
      (∑ i, (natWriteWork (x.stock i) + 3)) ≤ ∑ _ : Fin d, fieldBudget n := by
    apply Finset.sum_le_sum
    intro i _
    have hi := Finset.single_le_sum (f := fun j => (x.stock j).size + 1)
      (fun j _ => Nat.zero_le ((x.stock j).size + 1)) (Finset.mem_univ i)
    change (x.stock i).size + 1 ≤ ∑ j, ((x.stock j).size + 1) at hi
    have hs : (x.stock i).size ≤ n := by unfold Config.size at hx; omega
    have hn := natWrite_le hs
    unfold fieldBudget
    omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmul := Nat.mul_le_mul_right (fieldBudget n) hd
  have hp : natWriteWork x.pc ≤ fieldBudget n := (natWrite_le hpc).trans (Nat.le_add_right ..)
  exact Nat.add_le_add_right (Nat.add_le_add hp (hsum.trans hmul)) 3

private theorem arc_write_le {d n : ℕ} (a : Arc d) (hd : d ≤ n) (ha : a.size ≤ n) :
    arcWriteWork a ≤ arcWriteBudget n := by
  have hs : a.src.size ≤ n := by unfold Arc.size at ha; omega
  have ht : a.dst.size ≤ n := by unfold Arc.size at ha; omega
  have hsum :
      (∑ i, (intWriteWork (a.change i) + 3)) ≤ ∑ _ : Fin d, fieldBudget n := by
    apply Finset.sum_le_sum
    intro i _
    have hi := Finset.single_le_sum (f := fun j => (a.change j).natAbs.size + 2)
      (fun j _ => Nat.zero_le ((a.change j).natAbs.size + 2)) (Finset.mem_univ i)
    change (a.change i).natAbs.size + 2 ≤ ∑ j, ((a.change j).natAbs.size + 2) at hi
    have hx : (a.change i).natAbs.size ≤ n := by unfold Arc.size at ha; omega
    have hn := natWrite_le hx
    unfold intWriteWork fieldBudget
    omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmul := Nat.mul_le_mul_right (fieldBudget n) hd
  have hsrc : natWriteWork a.src ≤ fieldBudget n := (natWrite_le hs).trans (Nat.le_add_right ..)
  have hdst : natWriteWork a.dst ≤ fieldBudget n := (natWrite_le ht).trans (Nat.le_add_right ..)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hsrc hdst) (hsum.trans hmul)) 3

private theorem list_sum_le_mul (f : α → ℕ) (xs : List α) (k : ℕ)
    (h : ∀ x ∈ xs, f x ≤ k) : (xs.map f).sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self)
    have ht := ih fun a ha => h a (List.mem_cons_of_mem x ha)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem encoder_work_le {d n : ℕ} (A : Instance d) (h : A.size ≤ n) :
    encoderWork A ≤ encodeBudget n := by
  have hd : d ≤ n := by unfold Instance.size at h; omega
  have hm : A.graph.length ≤ n := by unfold Instance.size at h; omega
  have hs := config_write_le A.source hd (by unfold Instance.size at h; omega)
  have ht := config_write_le A.target hd (by unfold Instance.size at h; omega)
  have hg : (A.graph.map arcWriteWork).sum ≤ A.graph.length * arcWriteBudget n := by
    apply list_sum_le_mul
    intro a ha
    have ha' := List.le_sum_of_mem (List.mem_map_of_mem (f := Arc.size) ha)
    exact arc_write_le a hd (by unfold Instance.size at h; omega)
  have hmul := Nat.mul_le_mul_right (arcWriteBudget n) hm
  have hw := length_encode_le A
  unfold encoderWork encodeBudget
  omega

private def compareWord : Word → Word → Bool × ℕ
  | [], [] => (true, 1)
  | b :: bs, c :: cs =>
    if b = c then
      let rest := compareWord bs cs
      (rest.1, rest.2 + 1)
    else (false, 1)
  | _, _ => (false, 1)

private theorem compare_spec (w v : Word) : (compareWord w v).1 = decide (w = v) ∧
    (compareWord w v).2 ≤ w.length + 1 := by
  induction w generalizing v with
  | nil => cases v <;> simp [compareWord]
  | cons b w ih =>
    cases v with
    | nil => simp [compareWord]
    | cons c v =>
      by_cases h : b = c
      · subst c
        simp only [compareWord, List.cons.injEq, true_and, List.length_cons]
        exact ⟨(ih v).1, Nat.add_le_add_right (ih v).2 1⟩
      · simp [compareWord, h]

private def decodeMeasured (w : Word) : Option (Σ d, Instance d) × ℕ :=
  let raw := readRaw w
  match raw.1 with
  | none => (none, raw.2 + 1)
  | some (A, rest) =>
    if rest.isEmpty then
      let compared := compareWord w (encodeInstance A.2)
      (if compared.1 then some A else none, raw.2 + encoderWork A.2 + compared.2 + 2)
    else (none, raw.2 + 1)

private theorem measured_result (w : Word) : (decodeMeasured w).1 = decodeInstance w := by
  unfold decodeMeasured decodeInstance
  change _ = (do
    let A ← Internal.decodePayload w
    if encodeInstance A.2 = w then some A else none)
  rw [raw_result]
  cases he : (readRaw w).1 with
  | none => simp [he]
  | some x =>
    obtain ⟨A, rest⟩ := x
    cases hr : rest.isEmpty
    · have hne : rest ≠ [] := fun e => by subst rest; cases hr
      simp [he, hr, hne]
    · have hnil : rest = [] := by simpa using hr
      subst rest
      by_cases hcan : encodeInstance A.2 = w
      · have hc : (compareWord w w).1 = true := (compare_spec w w).1.trans (by simp)
        simp [he, hcan, hc]
      · have hc : (compareWord w (encodeInstance A.2)).1 = false :=
          (compare_spec w (encodeInstance A.2)).1.trans (by simp [Ne.symm hcan])
        simp [he, hc, hcan]

private theorem measured_cost (w : Word) : (decodeMeasured w).2 ≤
    rawCost w.length + encodeBudget w.length + w.length + 3 := by
  obtain ⟨hwork, hsize⟩ := raw_spec w
  unfold decodeMeasured
  cases he : (readRaw w).1 with
  | none =>
    simp [he]
    omega
  | some x =>
    obtain ⟨A, rest⟩ := x
    have hs := hsize A rest he
    have hencode := encoder_work_le (n := w.length) A.2 (by omega)
    have hc := (compare_spec w (encodeInstance A.2)).2
    cases hr : rest.isEmpty <;> simp [he, hr] <;> omega


private def Polynomial (f : ℕ → ℕ) : Prop :=
  ∃ a : ℕ, ∀ n, f n ≤ (n + 2)^a

private theorem Polynomial.const (k : ℕ) : Polynomial (fun _ => k) := by
  refine ⟨k, fun n => ?_⟩
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)

private theorem Polynomial.id : Polynomial id :=
  ⟨1, fun _ => by simp⟩

private theorem Polynomial.add (hf : Polynomial f) (hg : Polynomial g) :
    Polynomial (fun n => f n + g n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun n => ?_⟩
  have h₁ : 1 ≤ n + 2 := by omega
  have ha' := (ha n).trans (Nat.pow_le_pow_right h₁ (Nat.le_add_right a b))
  have hb' := (hb n).trans (Nat.pow_le_pow_right h₁ (Nat.le_add_left b a))
  rw [pow_succ]
  have ht := Nat.mul_le_mul_left ((n + 2)^(a+b)) (show 2 ≤ n+2 by omega)
  rw [Nat.mul_comm _ 2, Nat.two_mul] at ht
  exact (Nat.add_le_add ha' hb').trans ht

private theorem Polynomial.mul (hf : Polynomial f) (hg : Polynomial g) :
    Polynomial (fun n => f n * g n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun n => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha n) (hb n)

private theorem Polynomial.pow (hf : Polynomial f) (k : ℕ) :
    Polynomial (fun n => f n ^ k) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a * k, fun n => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (ha n) _

private theorem fold_poly (hf : Polynomial f) (hg : Polynomial g) :
    Polynomial (fun n => foldCost (f n) (g n)) :=
  (hf.add (.const 1)).mul (hg.add (.const 3))

private theorem raw_poly : Polynomial rawCost := by
  have hscalar : Polynomial scalarCost := (Polynomial.id.add (.const 2)).pow 2
  have hconfig : Polynomial (fun n => configCost n n) :=
    (hscalar.add (fold_poly Polynomial.id hscalar)).add (.const 2)
  have harc : Polynomial (fun n => arcCost n n) :=
    (hscalar.add hconfig).add (.const 2)
  have hbody : Polynomial (fun n => bodyCost n n n) :=
    (hconfig.add ((hconfig.add (fold_poly Polynomial.id harc)).add (.const 2))).add (.const 2)
  exact ((((hscalar.add hscalar).add (.const 2)).add hbody).add (.const 2))

private theorem encode_poly : Polynomial encodeBudget := by
  have hfield : Polynomial fieldBudget :=
    ((Polynomial.id.add (.const 3)).pow 2).add (.const 6)
  have hconfig : Polynomial configWriteBudget :=
    (hfield.add (Polynomial.id.mul hfield)).add (.const 3)
  have harc : Polynomial arcWriteBudget :=
    ((hfield.add hfield).add (Polynomial.id.mul hfield)).add (.const 3)
  have hcount := (Polynomial.const 2).mul Polynomial.id
  have hheader := (hcount.add hcount).add (.const 6)
  have happend := (Polynomial.const 6).mul ((Polynomial.const 2).mul (Polynomial.id.add (.const 1)))
  exact ((((hheader.add hconfig).add hconfig).add (Polynomial.id.mul harc)).add (.const 4)).add happend

private theorem measured_poly : ∃ a : ℕ, ∀ w, (decodeMeasured w).2 ≤ (w.length + 2)^a := by
  obtain ⟨a, ha⟩ := (((raw_poly.add encode_poly).add Polynomial.id).add (.const 3))
  exact ⟨a, fun w => (measured_cost w).trans (ha w.length)⟩

end VASS.Ordinary.Binary.Work

namespace VASS.Ordinary.Binary

/-- The canonical decoder, together with its charged bit-parser and writer work. -/
def decodeWithWork (w : Word) : Option (Σ d, Instance d) × ℕ :=
  Work.decodeMeasured w

theorem decoder_result (w : Word) : (decodeWithWork w).1 = decodeInstance w :=
  Work.measured_result w

theorem decoder_work_le : ∃ a : ℕ, ∀ w, (decodeWithWork w).2 ≤ (w.length + 2)^a :=
  Work.measured_poly

end VASS.Ordinary.Binary
