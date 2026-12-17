import Proofs.Upper.MixedCrossing.Restore
import Proofs.Upper.KernelRoom.Geometry
import Proofs.Upper.KernelRoom.Price
import Proofs.Upper.SelectionCrossing.Theorem

/-! A bound on the number of actual visits suffices, even when the
letter alphabet and the number of controls of the product depend
on the stored capacity. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}
variable {js : List (Journey d)} {bs : List (Arc d)}

theorem visits_width {m : ℕ} (hd : m ≤ k) :
    m * Scan.width d z ≤ Scan.width d (k+z) := by
  unfold Scan.width
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (hd.trans
    ((show k ≤ 2^k from Nat.lt_two_pow_self.le).trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ 4*d+8) _)))

theorem route_price :
    ∃ c, ∀ {d : ℕ} (G K : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (A C : Chunk d) (f : ℕ → ℕ) (n L r s h U g : ℕ)
      (js : List (Journey d)) (bs : List (Arc d)),
      2 ≤ r → d ≤ L → K.length ≤ L → BoundUpdates K L → cycleSpace G ≤ H →
      A.Good G s h U → ExactMap G K f A.after → C.forget f = A →
      Run K C.start C.word C.finish →
      rankOn (silentSpace H A.after) A.waiting = r+1 →
      InactiveRows K C.start (A.waiting \ working (silentSpace H A.after) A.waiting) →
      ComponentRoute K C.start C.word C.finish js bs → js.length ≤ elementary g n + 1 →
      Priced G J A n L r s h U c g := by
  obtain ⟨c,hc⟩ := peak_crossing
  refine ⟨c+1,?_⟩
  intro d G K H J A C f n L r s h U g js bs hr hd hl hv hg ha hm hf hw hproj hi hroute hcount
  let S := silentSpace H A.after
  let W := working S A.waiting
  have he : C.waiting = A.waiting := by rw [← hf]; rfl
  have hd' : C.after = A.after := by rw [← hf]; rfl
  have hsub : W ⊆ C.waiting := by rw [he]; exact working_sub ..
  have hf' : (C.keep W).after = ∅ := by
    unfold W S
    rw [← he,← hd']
    exact working_final H C
  have hp : rankOn S W = r+1 := (rank_working ..).trans hproj
  have hi' : InactiveRows K C.start (C.waiting \ W) := by rw [he]; exact hi
  have hu := working_good (hm.good hf ha hw) hsub hf' hp
  intro R p q z hR hs ht k hq
  have hgap : p + js.length * Scan.width d z ≤ q :=
    (Nat.add_le_add_left (visits_width hcount) _).trans hq
  obtain ⟨x,y,hx,hy,hxy,hcut⟩ := visit_crossing K S (C.keep W) L s h U r js bs R p q _
    hv hu (working_responsive S A.waiting) hp.le hf' hroute hs ht hgap
  obtain ⟨t,hpeaks,hn,hmat⟩ := hc K S (C.keep W) L s h U r _ _ hd hl hv (hm.space hg) hu hr hcut
  have hpart : Scales.Part G J A _ _ (R y) :=
    hm.cross_part hf hsub hi' ha ((hR hy).trans ht) hpeaks hn hmat
  have h₀ : s ≤ R x := hs.trans (hR hx)
  have h₁ : R x ≤ U := (hR (by omega : x ≤ q)).trans (ht.trans (WordCut.afford hu))
  have h₂ := (selectionCost.doubled (c := c) hr
    (by omega : L+s+(R x+L) ≤ L+R x+(L+R x))).trans
    (selectionCost.mono le_rfl le_rfl (Nat.succ_pos (elementary g n)) le_rfl)
  have h₃ := (selectionCost.doubled (c := c) hr
    (by omega : L+s+(R x+L)+U ≤ L+s+U+(L+s+U))).trans
    (selectionCost.mono le_rfl le_rfl (Nat.succ_pos (elementary g n)) le_rfl)
  exact ⟨x,y,⟨hx,hy,hxy⟩,part_reply (hpart.relax h₃ h₂ le_rfl)⟩

end VASS.Ordinary.Raw.Terminal.Outer
