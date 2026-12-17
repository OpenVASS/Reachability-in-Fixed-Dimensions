import Statements.Ordinary
import Statements.Hierarchy
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A self-delimiting binary format for ordinary VASS. The dimension and
number of edges are unary, matching the linear charges in Instance.size.
A magnitude is a sequence of little-endian bits, each preceded by one,
with zero marking the end. Signed fields have one additional sign bit.
Configurations and edge labels store all coordinates in order. -/

namespace VASS.Ordinary.Binary

private abbrev Reader (α : Type) := Word → Option (α × Word)

private def writeCount (n : ℕ) : Word := List.replicate n true ++ [false]

private def readCount : Reader ℕ
  | [] => none
  | false :: w => some (0, w)
  | true :: w => do
    let (n, rest) ← readCount w
    pure (n + 1, rest)

private theorem readCount_write (n : ℕ) (w : Word) :
    readCount (writeCount n ++ w) = some (n, w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show writeCount (n + 1) = true :: writeCount n by simp [writeCount, List.replicate_succ]]
    simp [readCount, ih]

private def writeBits : Word → Word
  | [] => [false]
  | b :: w => true :: b :: writeBits w

private def writeNat (n : ℕ) : Word := writeBits n.bits

private def readNat : Reader ℕ
  | false :: w => some (0, w)
  | true :: b :: w => do
    let (n, rest) ← readNat w
    pure (Nat.bit b n, rest)
  | _ => none

private theorem readNat_write (n : ℕ) (w : Word) :
    readNat (writeNat n ++ w) = some (n, w) := by
  induction n using Nat.binaryRec' with
  | zero => simp [writeNat, writeBits, readNat]
  | bit b n h ih =>
    rw [writeNat, Nat.bits_append_bit n b h]
    change readNat (true :: b :: (writeNat n ++ w)) = some (Nat.bit b n, w)
    simp [readNat, ih]

private theorem writeBits_length (w : Word) : (writeBits w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [writeBits, List.length_cons, ih]
    omega

private theorem writeNat_length (n : ℕ) : (writeNat n).length = 2 * n.size + 1 := by
  rw [writeNat, writeBits_length, Nat.size_eq_bits_len]

private def writeInt (z : ℤ) : Word :=
  match z with
  | .ofNat n => false :: writeNat n
  | .negSucc n => true :: writeNat (n + 1)

private def readInt : Reader ℤ
  | [] => none
  | b :: w => do
    let (n, rest) ← readNat w
    pure (if b then Int.negOfNat n else Int.ofNat n, rest)

private theorem readInt_write (z : ℤ) (w : Word) :
    readInt (writeInt z ++ w) = some (z, w) := by
  cases z <;> simp [writeInt, readInt, readNat_write, Int.negOfNat]

private theorem writeInt_length (z : ℤ) : (writeInt z).length = 2 * z.natAbs.size + 2 := by
  cases z <;> simp [writeInt, writeNat_length, Int.natAbs]

private def writeVector {α : Type} (write : α → Word) : (d : ℕ) → (Fin d → α) → Word
  | 0, _ => []
  | d + 1, f => write (f 0) ++ writeVector write d (Fin.tail f)

private def readVector {α : Type} (read : Reader α) : (d : ℕ) → Reader (Fin d → α)
  | 0, w => some (Fin.elim0, w)
  | d + 1, w => do
    let (x, rest) ← read w
    let (ys, rest) ← readVector read d rest
    pure (Fin.cons x ys, rest)

private theorem readVector_write {α : Type} (write : α → Word) (read : Reader α)
    (h : ∀ a w, read (write a ++ w) = some (a, w)) (d : ℕ) (f : Fin d → α) (w : Word) :
    readVector read d (writeVector write d f ++ w) = some (f, w) := by
  induction d generalizing w with
  | zero =>
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    subst f
    rfl
  | succ d ih =>
    simp [writeVector, readVector, List.append_assoc, h, ih, Fin.cons_self_tail]

private theorem writeVector_length {α : Type} (write : α → Word) (d : ℕ) (f : Fin d → α) :
    (writeVector write d f).length = ∑ i, (write (f i)).length := by
  induction d with
  | zero => simp [writeVector]
  | succ d ih => simp [writeVector, ih, Fin.sum_univ_succ, Fin.tail_def]

private theorem writeVector_bounds {α : Type} (write : α → Word) (size : α → ℕ)
    (h : ∀ a, size a ≤ (write a).length ∧ (write a).length ≤ 2 * size a)
    {d : ℕ} (f : Fin d → α) :
    (∑ i, size (f i)) ≤ (writeVector write d f).length ∧
      (writeVector write d f).length ≤ 2 * ∑ i, size (f i) := by
  rw [writeVector_length, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h (f i)).1,
    Finset.sum_le_sum fun i _ => (h (f i)).2⟩

private def writeList {α : Type} (write : α → Word) : List α → Word
  | [] => []
  | x :: xs => write x ++ writeList write xs

private def readList {α : Type} (read : Reader α) : ℕ → Reader (List α)
  | 0, w => some ([], w)
  | n + 1, w => do
    let (x, rest) ← read w
    let (xs, rest) ← readList read n rest
    pure (x :: xs, rest)

private theorem readList_write {α : Type} (write : α → Word) (read : Reader α)
    (h : ∀ a w, read (write a ++ w) = some (a, w)) (xs : List α) (w : Word) :
    readList read xs.length (writeList write xs ++ w) = some (xs, w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => simp [writeList, readList, List.append_assoc, h, ih]

private theorem writeList_bounds {α : Type} (write : α → Word) (size : α → ℕ)
    (h : ∀ a, size a ≤ (write a).length ∧ (write a).length ≤ 2 * size a) (xs : List α) :
    (xs.map size).sum ≤ (writeList write xs).length ∧
      (writeList write xs).length ≤ 2 * (xs.map size).sum := by
  induction xs with
  | nil => simp [writeList]
  | cons x xs ih =>
    obtain ⟨hlo, hhi⟩ := h x
    obtain ⟨ilo, ihi⟩ := ih
    simp only [List.map_cons, List.sum_cons, writeList, List.length_append]
    omega

private def writeConfig {d : ℕ} (x : Config d) : Word :=
  writeNat x.pc ++ writeVector writeNat d x.stock

private def readConfig (d : ℕ) : Reader (Config d) := fun w => do
  let (pc, rest) ← readNat w
  let (stock, rest) ← readVector readNat d rest
  pure (⟨pc, stock⟩, rest)

private theorem readConfig_write {d : ℕ} (x : Config d) (w : Word) :
    readConfig d (writeConfig x ++ w) = some (x, w) := by
  cases x
  simp [writeConfig, readConfig, List.append_assoc, readNat_write,
    readVector_write _ _ readNat_write]

private theorem writeNat_bounds (n : ℕ) : n.size + 1 ≤ (writeNat n).length ∧
    (writeNat n).length ≤ 2 * (n.size + 1) := by
  rw [writeNat_length]
  omega

private theorem writeInt_bounds (z : ℤ) : z.natAbs.size + 2 ≤ (writeInt z).length ∧
    (writeInt z).length ≤ 2 * (z.natAbs.size + 2) := by
  rw [writeInt_length]
  omega

private theorem writeConfig_bounds {d : ℕ} (x : Config d) :
    x.size ≤ (writeConfig x).length ∧ (writeConfig x).length ≤ 2 * x.size := by
  obtain ⟨hlo, hhi⟩ := writeVector_bounds _ _ writeNat_bounds x.stock
  simp only [writeConfig, Config.size, List.length_append, writeNat_length]
  omega

private def writeArc {d : ℕ} (a : Arc d) : Word :=
  writeNat a.src ++ writeNat a.dst ++ writeVector writeInt d a.change

private def readArc (d : ℕ) : Reader (Arc d) := fun w => do
  let (src, rest) ← readNat w
  let (dst, rest) ← readNat rest
  let (change, rest) ← readVector readInt d rest
  pure (⟨src, dst, change⟩, rest)

private theorem readArc_write {d : ℕ} (a : Arc d) (w : Word) :
    readArc d (writeArc a ++ w) = some (a, w) := by
  cases a
  simp [writeArc, readArc, List.append_assoc, readNat_write,
    readVector_write _ _ readInt_write]

private theorem writeArc_bounds {d : ℕ} (a : Arc d) :
    a.size ≤ (writeArc a).length ∧ (writeArc a).length ≤ 2 * a.size := by
  obtain ⟨hlo, hhi⟩ := writeVector_bounds _ _ writeInt_bounds a.change
  simp only [writeArc, Arc.size, List.length_append, writeNat_length]
  omega

/-- Includes both designated configurations even when the edge list is empty. -/
def encodeInstance {d : ℕ} (A : Instance d) : Word :=
  writeCount d ++ writeCount A.graph.length ++ writeConfig A.source ++ writeConfig A.target ++
    writeList writeArc A.graph

private def decodePayload (w : Word) : Option (Σ d, Instance d) := do
  let (d, rest) ← readCount w
  let (n, rest) ← readCount rest
  let (source, rest) ← readConfig d rest
  let (target, rest) ← readConfig d rest
  let (graph, rest) ← readList (readArc d) n rest
  if rest.isEmpty then some ⟨d, ⟨source, target, graph⟩⟩ else none

/-- Rejects unused bits, incomplete fields and noncanonical representations. -/
def decodeInstance (w : Word) : Option (Σ d, Instance d) := do
  let A ← decodePayload w
  if encodeInstance A.2 = w then some A else none

theorem decode_encode {d : ℕ} (A : Instance d) :
    decodeInstance (encodeInstance A) = some ⟨d, A⟩ := by
  have hgraph := readList_write writeArc (readArc d) readArc_write A.graph []
  have h : decodePayload (encodeInstance A) = some ⟨d, A⟩ := by
    have hgraph' : readList (readArc d) A.graph.length (writeList writeArc A.graph) =
        some (A.graph, []) := by simpa using hgraph
    cases A
    simp_all [encodeInstance, decodePayload, List.append_assoc, readCount_write, readConfig_write]
  simp [decodeInstance, h]

theorem decode_canonical {w : Word} {A : Σ d, Instance d}
    (h : decodeInstance w = some A) : encodeInstance A.2 = w := by
  unfold decodeInstance at h
  cases he : decodePayload w with
  | none => simp [he] at h
  | some B =>
    simp only [he] at h
    change (if encodeInstance B.2 = w then some B else none) = some A at h
    split at h
    next hb => exact (Option.some.inj h) ▸ hb
    next => simp at h

theorem encode_size_bounds {d : ℕ} (A : Instance d) :
    A.size ≤ (encodeInstance A).length ∧ (encodeInstance A).length ≤ 2 * (A.size + 1) := by
  obtain ⟨hslo, hshi⟩ := writeConfig_bounds A.source
  obtain ⟨htlo, hthi⟩ := writeConfig_bounds A.target
  obtain ⟨hglo, hghi⟩ := writeList_bounds _ _ writeArc_bounds A.graph
  simp only [encodeInstance, Instance.size, List.length_append, writeCount, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

theorem size_le_length_encode {d : ℕ} (A : Instance d) : A.size ≤ (encodeInstance A).length :=
  (encode_size_bounds A).1

theorem length_encode_le {d : ℕ} (A : Instance d) : (encodeInstance A).length ≤ 2 * (A.size + 1) :=
  (encode_size_bounds A).2

theorem decode_size_bounds {w : Word} {A : Σ d, Instance d} (h : decodeInstance w = some A) :
    A.2.size ≤ w.length ∧ w.length ≤ 2 * (A.2.size + 1) := by
  rw [← decode_canonical h]
  exact encode_size_bounds A.2

namespace Internal

abbrev readCount := VASS.Ordinary.Binary.readCount
abbrev readNat := VASS.Ordinary.Binary.readNat
abbrev readInt := VASS.Ordinary.Binary.readInt
abbrev readVector := @VASS.Ordinary.Binary.readVector
abbrev readList := @VASS.Ordinary.Binary.readList
abbrev readConfig := VASS.Ordinary.Binary.readConfig
abbrev readArc := VASS.Ordinary.Binary.readArc
abbrev decodePayload := VASS.Ordinary.Binary.decodePayload

end Internal

end VASS.Ordinary.Binary
