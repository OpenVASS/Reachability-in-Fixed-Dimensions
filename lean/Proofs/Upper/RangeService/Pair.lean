import Proofs.Upper.RangeService.Word
import Proofs.Upper.StockService.Targets

/-! All private movements lie in the silent space. On any smaller test set
of rank at most one the available direction gives selection at arbitrary
height, without another peak test. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d P a b c i j k h B K L N n M : ℕ} {G : List (Arc d)} {C : Chunk d}
  {H : Space d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m u v : List (Stock d)} {T W : Finset (Fin d)} {x y : Stock d} {α β : ℝ}

theorem easy_lines (hl : G.length ≤ M) (hv : BoundUpdates G M) (hg : cycleSpace G ≤ H)
    (ht : ∃ z ∈ silentSpace H C.waiting, Available T z)
    (hr : ∀ R, R ⊂ T → rankOn (silentSpace H C.waiting) R ≤ 1)
    (hB : B*(4*d+2) ≤ M) (hs : Visits G C a b cs)
    (hp : Ledger.Paid T x (moves cs)) (he : Easy T B x cs) :
    ∀ i j, i ≤ a → b ≤ j+1 → i ≤ j → Service G C T x i j M h (cs.length*M) (moves cs) := by
  obtain ⟨z,hz,ha⟩ := ht
  apply easy_service hB hs hp he
  intro i j R y u _ _ _ hR _ _ ho _ hx
  have hz' : Available R z := ⟨ha.1,fun k hk => ha.2 k (hR.1 hk)⟩
  exact line_service hl hv ho hx (silent_offers hg ho) (hr R hR) ⟨z,hz,hz'⟩

theorem easy_pair (hl : G.length ≤ M) (hv : BoundUpdates G M) (hg : cycleSpace G ≤ H)
    (ht : ∃ z ∈ silentSpace H C.waiting, Available T z) (hc : T.card ≤ 2)
    (hB : B*(4*d+2) ≤ M) (hs : Visits G C a b cs)
    (hp : Ledger.Paid T x (moves cs)) (he : Easy T B x cs) :
    ∀ i j, i ≤ a → b ≤ j+1 → i ≤ j → Service G C T x i j M h (cs.length*M) (moves cs) := by
  refine easy_lines hl hv hg ht ?_ hB hs hp he
  intro R hr
  have hh := Finset.card_lt_card hr
  exact (full_on_support (projected_support _ R)).1.trans (by omega)

end VASS.Ordinary.Raw.Terminal.Outer
