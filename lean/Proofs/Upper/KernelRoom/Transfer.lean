import Statements.KernelRoom
import Proofs.Upper.KernelRoom.Geometry
import Proofs.Upper.StoredLevels.Theorem

/-! All the information needed at the high-rank end of the product.
The old level is used only here. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

namespace KernelFrame

theorem transfer {Q : ℕ} (ha : KernelFrame G H J A P L r s h U b)
    (hs : StoredChunk G K f A.after A C) (hc : C.Good K s h U)
    (hj : Supported J H) (hK : Alphabet K Q) (hl : L ≤ M)
    (he : ∀ u v z, C.word = u ++ v → Run K C.start u z →
      Level (silentSpace H A.after) M z.stock) :
    let S := silentSpace H A.after
    let W := working S A.waiting
    let I := (J \ A.waiting) ∪ W
    Supported I S ∧ Responsive I S ∧ (C.keep W).Good K s h U ∧ rankOn S W = r+1 ∧
    (rankOn (cycleSpace K) W = r+1 → d+Q+1 < K.length+d+1 →
      ¬Crosses K S (C.keep W) r (s+M) h →
      Late K S I (C.keep W) Q (elementary b (M+s)) r (d+Q+1) M s h U) := by
  intro S W I
  have hw : C.waiting = A.waiting := by rw [← hs.forget]; rfl
  have hd : C.after = A.after := by rw [← hs.forget]; rfl
  have hW : W ⊆ C.waiting := by rw [hw]; exact working_sub ..
  have hfin : (C.keep W).after = ∅ := by
    unfold W S
    rw [← hw,← hd]
    exact working_final H C
  have hR : rankOn S W = r+1 := (rank_working ..).trans ha.residual
  have hu := working_good hc hW hfin hR
  have hS : Supported J S := fun _ hv => hj _ hv.1
  have hI : Supported I S := working_support hS _
  have hT : I \ W = J \ A.waiting := working_tests ..
  have hV : silentSpace S W = silentSpace H A.waiting := working_silent H ha.good.progress.1
  obtain ⟨a,hb,hsil,hv⟩ := ha.signs
  have hsign : liftMark a ∈ silentSpace S W := by rwa [hV]
  refine ⟨hI,working_active hsign.1 hv,hu,hR,?_⟩
  intro hact hlong hcut
  refine ⟨hu,hfin,fun _ hi => Finset.mem_union.mpr (.inr hi),?_,hact,?_,hR,?_,hlong,
    silent_support hI _,⟨a,hb.mono (elementary_mono b (Nat.add_le_add_right hl _)),hsign,?_⟩,
    hK,hcut⟩
  · intro u v z h₁ h₂
    exact StoredLevels.move_level (x := z) (he u v z h₁ h₂) (Nat.le_add_right ..)
  · change ¬Compressible (silentSpace S W) (I \ W)
    rw [hV,hT]
    exact ha.uncompressed
  · change dimension (silentSpace S W) = 3
    rw [hV]
    exact ha.silent
  change Available (I \ W) _
  rwa [hT]

end KernelFrame
end VASS.Ordinary.Raw.Terminal.Outer
