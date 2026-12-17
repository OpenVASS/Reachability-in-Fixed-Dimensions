import Proofs.Upper.TilePacking.Greedy

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}
    {good ok : Row d → Prop} {X : Finset (Config d)}

theorem block (m : ℕ) (hw : Walk G p w q) (hl : Legal S x w)
    (hb : w.length ≤ b) : Cover G S p x w q m b (bases d G.length m) :=
  (block_aux hw hl (list_starts S m x hw) hb le_rfl).increase (card_starts ..)

theorem pack (m : ℕ) (hw : Walk G p w q) (hl : Legal S x w) (hn : w.length ≤ n*b) :
    Cover G S p x w q m b (n*bases d G.length m) := by
  induction n generalizing w p x with
  | zero =>
    rw [Nat.zero_mul] at hn ⊢
    exact Cover.skip hw hl (by omega)
  | succ n ih =>
    rw [Nat.succ_mul] at hn
    have hlen : (w.drop b).length ≤ n*b := by rw [List.length_drop]; omega
    rw [← List.take_append_drop b w] at hw hl ⊢
    obtain ⟨r,hu,hv⟩ := hw.cut
    rw [Nat.succ_mul,Nat.add_comm]
    exact (block m hu (left_legal hl) (List.length_take_le b w)).join
      (ih hv (right_legal hl) hlen)

theorem tile_packing : TilePacking :=
  fun _ _ _ _ _ _ m _ _ hw hl hn => pack m hw hl hn

end VASS.Ordinary.Travel.Pricing.Tiles
