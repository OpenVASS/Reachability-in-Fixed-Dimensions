import Statements.PieceWords
import Proofs.Upper.OutsidePayment.Theorem

/-! The division of a low portion uses only its total tested
variation. Each subinterval can be read back on the original
letter word with no increase in the number of visits. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {D : ℕ} {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}
variable {t₁ s₀ s₁ u₀ : ℕ} {G' K' : List (Arc d)} {A' : Chunk d}

theorem Pieces.append (h : Pieces V T α x p n)
    (h' : Pieces V T α (x+p.sum) q k) : Pieces V T α x (p++q) (n+k) := by
  induction h with
  | nil => simpa using h'
  | @cons y s t i he hh _ ih =>
    rw [List.sum_append,←add_assoc] at h'
    rw [List.append_assoc,Nat.succ_add]
    exact .cons he hh (ih h')

theorem Pieces.reduce (h : Pieces V T α x p n) (he : β ≤ α) : Pieces V T β x p n := by
  induction h with
  | nil => exact .nil _
  | cons hn hh _ ih =>
    exact .cons hn (hh.imp_left (fun h R hr he' u hu => he.trans (h R hr he' _ hu))) ih

theorem low_pieces : LowPieces := by
  intro d K V T x p α β ht hβ hp hf hh
  obtain ⟨n,hn,he⟩ := Ledger.omit_tests.1 _ _ _ _ K ht hβ hp hf hh
  refine ⟨n,hn,?_⟩
  clear hn hp hf hh
  induction he with
  | nil => exact .nil _
  | cons hn hsub hfree _ _ ih => exact .cons hn (.inr ⟨_,hsub,hfree⟩) ih

theorem all_cuts (hv : Visits G A a b cs) (hr : ∀ F ∈ cs, RegularCuts G A F) :
    AtCuts G A a b (moves cs) := by
  induction hv with
  | nil => exact .nil _
  | cons h _ ih =>
    rw [moves_cons]
    exact AtCuts.append (hr _ List.mem_cons_self)
      (ih fun F hF => hr F (List.mem_cons_of_mem _ hF))

theorem Compatible.slice (h : Compatible Z G A P L a b)
    (ha : a ≤ i) (hi : i ≤ j) (hb : j < b) (hm : AtCuts G A i (j+1) p) :
    ∃ ds : List (Visit d P), Visits G A i (j+1) ds ∧ PoolsAt G A ds ∧
      Subcones Z.cone ds ∧ ds.length ≤ L+1 ∧ moves ds = p := by
  obtain ⟨cs,hv,hp,hc,hn⟩ := h
  obtain ⟨ds,hd,hpo,he,hsub⟩ := hp.slice hv ha hi hb (hm.offered le_rfl le_rfl hi)
  have hlen : ds.length ≤ cs.length := by simpa only [List.length_map] using hsub.length_le
  refine ⟨ds,hd,hpo,?_,hlen.trans hn,he⟩
  intro Y hY
  obtain ⟨F,hF,he⟩ := List.mem_map.mp (hsub.subset (List.mem_map_of_mem hY))
  rw [←he]
  exact hc F hF

theorem cut_words : CutWords := by
  intro d P L a b G A Z cs hr hv hp hc hn
  have h : Compatible Z G A P L a b := ⟨cs,hv,hp,hc,hn⟩
  obtain ⟨ds,hd,_,_,hreg,hco,_⟩ := cut_offers G A cs hr hv hp
  exact ⟨h,moves ds,hco,all_cuts hd hreg,fun ha hi hb hm => h.slice ha hi hb hm⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
