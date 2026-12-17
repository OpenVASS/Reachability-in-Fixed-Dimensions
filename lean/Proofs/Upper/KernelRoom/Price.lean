import Statements.KernelRoom
import Proofs.Upper.StoredPeaks.Transfer
import Proofs.Upper.StoredPeaks.Crossing
import Proofs.Upper.RoomRequests.Pad
import Proofs.Upper.SelectionPart.Theorem

/-! Only products whose actual projected rank is one above the scan
index, whose graph is long, and which have no crossing need a payment
from the ledger. Earlier branches are handled on the product itself. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

theorem Priced.endpoint (hk : k ≤ elementary g n + 1)
    (hp : Scales.Part G J A (selectionCost c r k (L+s+U)) (selectionCost c r k (L+s)) h) :
    Priced G J A n L r s h U c g := by
  intro R p q z _ hs ht K hq
  refine ⟨p,q,⟨le_rfl,le_rfl,?_⟩,part_reply (hp.relax
    (selectionCost.mono le_rfl le_rfl hk le_rfl)
    (selectionCost.mono le_rfl le_rfl hk (Nat.add_le_add_left hs L)) ht)⟩
  exact (Nat.add_le_add_left (Scan.width_mono d (Nat.le_add_left z K)) p).trans hq

theorem priced_product {Q : ℕ → ℕ → Prop} (hh : RoomFamily Q) (b : ℕ) :
    ∃ c g, ∀ {d r : ℕ}, Q d r → ∀ (G K : List (Arc d)) (H : Space d) (J I W : Finset (Fin d))
      (A C : Chunk d) (n L P s h U : ℕ) (f : ℕ → ℕ),
      2 ≤ r → d ≤ n → P ≤ n → d ≤ L → P ≤ L → K.length ≤ L → BoundUpdates K L →
      cycleSpace K ≤ H → SmallSpace H L → Supported I H → Responsive I H →
      A.Good G s h U → StoredChunk G K f A.after A C → W ⊆ C.waiting →
      InactiveRows K C.start (C.waiting \ W) → J \ A.waiting ⊆ I \ A.waiting →
      (C.keep W).Good K s h U → rankOn H W = r+1 →
      (rankOn (cycleSpace K) W = r+1 → d+P+1 < K.length+d+1 →
        ¬Crosses K H (C.keep W) r (s+L) h →
        Late K H I (C.keep W) P (elementary b (L+s)) r (d+P+1) L s h U) →
      Priced G J A n L r s h U c g := by
  obtain ⟨e,he⟩ := actual_ledger
  obtain ⟨a,g,u,ha⟩ := hh b e
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨l,hl⟩ := (h.add h).add (h.elementary g)
  obtain ⟨p,hp⟩ := selection_part
  obtain ⟨q,hq⟩ := peak_crossing
  let c := a+e+u+p+q+1
  refine ⟨c,l,?_⟩
  intro d r hQ G K H J I W A C n L P s h U f hr hd hn hd' hn' hk hv hg small hj hw hc hs hm hi
    tests hgood hproj late
  have hwidth : n+n+elementary g n ≤ elementary l n := hl n
  have hcost : d+P+1 ≤ elementary l n + 1 := by omega
  have hg' := (rankOn_le hg W).trans hproj.le
  by_cases easy : rankOn (cycleSpace K) W ≤ r ∨ K.length+d+1 ≤ d+P+1
  · obtain ⟨t,ht⟩ := hp K (C.keep W) L s h U r (d+P+1) hd' hk hv hgood hr
      (Nat.succ_pos _) (easy.imp_right fun h => ⟨hg',h⟩)
    exact (Priced.endpoint hcost (hs.selected_part hm hi hc ht)).relax (by unfold c; omega) le_rfl
  by_cases hit : Crosses K H (C.keep W) r (s+L) h
  · obtain ⟨t,ht,hcount,hmat⟩ := hq K H (C.keep W) L s h U r _ _ hd' hk hv hg hgood hr hit
    have h₁ := selectionCost.doubled (c := q) hr (by omega : L+s+(s+L) ≤ L+s+(L+s))
    have h₂ := selectionCost.doubled (c := q) hr
      (by omega : L+s+(s+L)+U ≤ L+s+U+(L+s+U))
    have h₃ : Scales.Part G J A (selectionCost (q+1) r 1 (L+s+U))
        (selectionCost (q+1) r 1 (L+s)) h :=
      (hs.cross_part hm hi hc hgood.run ht hcount hmat).relax h₂ h₁ le_rfl
    exact (Priced.endpoint (Nat.succ_pos _) h₃).relax (by unfold c; omega) le_rfl
  have h₀ := late (by omega) (by omega) hit
  have later : Late K H I (C.keep W) P (elementary b (L+s)) r (d+P+1) L s h (s+U) :=
    { h₀ with good := hgood.relax le_rfl le_rfl (Nat.le_add_left ..) }
  obtain ⟨m,hledger⟩ := he K H (C.keep W) _ _ _ L hd' hk hv hg later.good
  have price : Priced G J A n L r s h U c g := by
    intro R i j z hR h₁ h₂ k h₃
    obtain ⟨x,y,hxy,hpay⟩ := ha hQ K H I (C.keep W) n L P s h (s+U) m hd hn hd' hn' hk hg
      small hj hw hr (Nat.le_add_right ..) later hledger R i j z hR h₁ h₂ h₃
    have hk' : 1 ≤ k := Nat.succ_pos _
    have hc' {t} (ht : t ≤ c) : elementary t (L+(s+U)) ≤ selectionCost c r k (L+s+U) := by
      rw [← Nat.add_assoc]
      exact selectionCost.pad hr hk' ht
    have hs' := h₁.trans (hR hxy.1)
    have hscale := (scale_cost (c := a) hr hk'
      (by omega : L+s+R x ≤ L+R x+(L+R x))).trans
      (selectionCost.mono (by unfold c; omega : a+1 ≤ c) le_rfl le_rfl le_rfl)
    exact ⟨x,y,hxy,part_reply ((hs.pay_part hm hi hc ((hR hxy.2.1).trans h₂) hpay
      tests hledger.finish (hc' (by unfold c; omega)) (hc' (by unfold c; omega))).relax
      le_rfl hscale le_rfl)⟩
  exact price.relax le_rfl ((Nat.le_add_left ..).trans hwidth)

end VASS.Ordinary.Raw.Terminal.Outer
