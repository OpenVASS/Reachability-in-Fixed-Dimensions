import Proofs.Upper.ScannedInput.Offer
import Proofs.Upper.TimedSites.Plan

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d l r P D U L M X h B E N : ℕ} {G w : List (Arc d)} {x y : Config d}
  {F : Journey d} {H : Space d} {J W V : Finset (Fin d)}
  {A : Middle d} {T : Track d l} {C : Spine d l r}
  {c : ℕ → Row d} {t : List (Site d)} {m n : List (MovementPlan d)}
  {u : List (Slice d)} {α : Stock d}

theorem CoversClosed.reverse (hg : CoversClosed G H) : CoversClosed (back G) H := by
  intro p w hw
  have ht := hw.reverse
  rw [back_back] at ht
  have he : liftRow (effect (back w)) = -liftRow (effect w) := by
    ext i
    simp [liftRow]
  simpa only [he,neg_neg] using H.neg_mem (hg p _ ht)

theorem scanned_lines : ScannedLines := by
  obtain ⟨a,ha⟩ := offer_rule
  obtain ⟨b,hb⟩ := line_side
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨a',ha'⟩ := (e.add (((Bounds.Within.const 4).mul e).add (.const 2))).elementary a
  obtain ⟨b',hb'⟩ := e.add (e.mul (e.add (e.elementary b)))
  refine ⟨a',b',?_⟩
  intro d l F A T J W V H L P X h U hd hp hl hf hg hj hw hv hc ht h₁ h₂
  have hk : CoversClosed F.graph H := fun _ _ h => hg (closed_space h)
  have hm := hb _ _ _ _ _ _ _ _ _ _ _ _ hd hf.length hf.updates hk hc.left h₁
  have hn := hb _ _ _ _ _ _ _ _ _ _ _ _ hd
    (by rw [back_length];exact hf.length) (reverse_update hf.updates) hk.reverse hc.right h₂
  apply ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hp hl hf hg hj hw hv hc ht hm hn
  · exact (elementary_mono a (by change L+X+(4*d+2) ≤ L+X+(4*(L+X)+2);omega)).trans
      (ha' (L+X))
  · have hb₀ : L+U+(L+U)*(L+U+elementary b (L+U)) ≤ elementary b' (L+U) := hb' _
    exact (Nat.add_le_add (Nat.le_add_right L U)
      (Nat.mul_le_mul (by omega : d ≤ L+U)
        (Nat.add_le_add_right (Nat.le_add_left U L) _))).trans hb₀

end VASS.Ordinary.Raw.Terminal
