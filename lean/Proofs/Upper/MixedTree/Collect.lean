import Proofs.Upper.OuterLayer.Four

/-! Collect exactly the visits at low leaves. Occurrences are kept
in order, including repetitions. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

open Linear

variable {d h l L K n r m k : ℕ} {α : Type} {F : α → Journey d} {B : Fin n → Journey d}
  {s u v : Chain d} {t : Tree d α} {A : Head.Series d h} {x y z : Stocking d}

def visits : Chain d → List (Journey d)
  | .visit W => [W]
  | .bridge .. => []
  | .join u v => visits u ++ visits v

def gapVisits : Tree d α → List (Journey d)
  | .low s => visits s
  | .high _ => []
  | .join t u => gapVisits t ++ gapVisits u

def Covers (B : Fin n → Journey d) (ws : List (Journey d)) :=
  ∀ W ∈ ws, ∃ i, B i = W

theorem visits_count (s : Chain d) : (visits s).length ≤ s.size := by
  induction s with
  | visit => exact le_rfl
  | bridge => exact Nat.zero_le _
  | join s t hs ht =>
    rw [visits,List.length_append,Chain.size]
    exact Nat.add_le_add hs ht

theorem counts (t : Tree d α) (F : α → Journey d) :
    t.items.length + t.gapVisits.length ≤ (t.body F).size := by
  induction t with
  | low s =>
    rw [items,gapVisits,body,List.length_nil,zero_add]
    exact visits_count s
  | high => exact le_rfl
  | join s t hs ht =>
    rw [items,gapVisits,body,Chain.size,List.length_append,List.length_append]
    omega

theorem chain_listed (hs : Chain.Ready L s) (hl : L ≤ K) (hb : Covers B (visits s)) :
    Listed B K s := by
  induction s with
  | visit W => exact hb W List.mem_cons_self
  | bridge => exact fun i => (hs i).trans hl
  | join u v hu hv =>
    rw [visits] at hb
    exact ⟨hs.1,hu hs.2.1 (fun W hw => hb W (List.mem_append_left _ hw)),
      hv hs.2.2 (fun W hw => hb W (List.mem_append_right _ hw))⟩

theorem low_ready_at (hs : Chain.Ready L s) (ha : Chain.above r s = 0) (hl : L ≤ K) :
    ∀ W ∈ visits s, Chain.Ready K (.visit W) ∧ cycleRank W.graph < r := by
  induction s with
  | visit W =>
    intro Z hz
    obtain rfl := List.mem_singleton.mp hz
    obtain ⟨hg,hu,ht⟩ := hs
    refine ⟨⟨hg.trans hl,fun a h i => (hu a h i).trans hl,ht⟩,?_⟩
    rw [Chain.above] at ha
    split at ha <;> omega
  | bridge => exact fun W hw => False.elim (List.not_mem_nil hw)
  | join u v hu hv =>
    rw [visits]
    rw [Chain.above] at ha
    intro W hw
    rcases List.mem_append.mp hw with h|h
    · exact hu hs.2.1 (by omega) W h
    · exact hv hs.2.2 (by omega) W h

theorem catalogue_at (ht : t.ReadyAt F r L) (hl : L ≤ K) :
    ∀ W ∈ t.gapVisits, Chain.Ready K (.visit W) ∧ cycleRank W.graph < r := by
  induction t with
  | low => exact low_ready_at ht.1 ht.2 hl
  | high => exact fun _ h => False.elim (List.not_mem_nil h)
  | join t u ih jh =>
    rw [gapVisits]
    intro W hw
    rcases List.mem_append.mp hw with h|h
    · exact ih ht.2.1 W h
    · exact jh ht.2.2 W h

theorem low_ready (hs : Chain.Ready L s) (ha : Chain.above 4 s = 0) (hl : L ≤ K) :
    ∀ W ∈ visits s, Chain.Ready K (.visit W) ∧ cycleRank W.graph ≤ 3 := by
  intro W hw
  obtain ⟨hv,hr⟩ := low_ready_at hs ha hl W hw
  exact ⟨hv,by omega⟩

theorem catalogue (ht : t.Valid F L) (hl : L ≤ K) :
    ∀ W ∈ t.gapVisits, Chain.Ready K (.visit W) ∧ cycleRank W.graph ≤ 3 := by
  intro W hw
  obtain ⟨hv,hr⟩ := catalogue_at (ready_four.mpr ht) hl W hw
  exact ⟨hv,by omega⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
