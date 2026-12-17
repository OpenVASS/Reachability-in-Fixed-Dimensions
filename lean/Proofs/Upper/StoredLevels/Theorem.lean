import Proofs.Upper.StoredLevels.Matrix
import Proofs.Upper.OuterCost.Chain
import Proofs.Upper.StoredChunk.Support

/-! A single elementary padding works for all dimensions and every
number of stored rows. All old cuts project to the prescribed level. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}
variable {C : Chunk d} {Q : List (Arc d)}

namespace StoredLevels

private structure Input where
  d : ℕ
  L : ℕ
  E : ℕ
  B : ℕ
  X : ℕ
  dim : d ≤ L
  size : L ≤ X
  rhs : E ≤ X+X*X
  cap : B ≤ X

theorem budget :
    ∃ c, ∀ d L E B X, d ≤ L → L ≤ X → E ≤ X+X*X → B ≤ X →
      minorSize d (minorSize d L) + offset d L E B ≤ elementary c X := by
  have h := elementary_start Input.X
  have hl : Bounds.Within (elementaryFamily Input.X) Input.L := h.lower Input.size
  have hd : Bounds.Within (elementaryFamily Input.X) Input.d := hl.lower Input.dim
  have he : Bounds.Within (elementaryFamily Input.X) Input.E := (h.add (h.mul h)).lower Input.rhs
  have hb : Bounds.Within (elementaryFamily Input.X) Input.B := h.lower Input.cap
  have hv := Outer.minor_bound hd hl
  have hm := hd.add hd
  have hw := hd.add ((Bounds.Within.const 2).mul hm)
  have hf := hm.mul (hw.mul (Framed.box_bound hw hm hv))
  have hr := (((hd.mul hv).mul he).add hb).mul hf
  obtain ⟨c,hc⟩ := (Outer.minor_bound hd hv).add hr
  exact ⟨c,fun d L E B X h₁ h₂ h₃ h₄ => hc ⟨d,L,E,B,X,h₁,h₂,h₃,h₄⟩⟩

theorem move_level (hx : Level H B x.stock) (hb : B ≤ L) : Level H L x.stock := by
  obtain ⟨v,hv,he⟩ := hx
  exact ⟨v,fun i => (hv i).trans (by exact_mod_cast hb),he⟩

theorem move_size (hx : SmallSpace H B) (hb : B ≤ L) : SmallSpace H L := by
  obtain ⟨S,hS,he⟩ := hx
  exact ⟨S,fun a ha i => (hS a ha i).trans hb,he⟩

end StoredLevels

open StoredLevels

theorem stored_levels : StoredLevels := by
  obtain ⟨c,hc⟩ := StoredLevels.budget
  refine ⟨c,?_⟩
  intro d H D L E B hd hs
  obtain ⟨hm,hx⟩ := simultaneous hs D
  refine ⟨move_size hm ((Nat.le_add_right ..).trans
    (hc d L 0 0 L hd le_rfl (Nat.zero_le _) (Nat.zero_le _))),?_⟩
  intro ξ hh hb
  obtain ⟨r,hr,he⟩ := hx ξ E B hh hb
  have h : StoredLevels.offset d L E B ≤ elementary c (L+E+B) := (Nat.le_add_left ..).trans
    (hc d L E B (L+E+B) hd (by omega) (by omega) (by omega))
  exact ⟨r,fun i => (hr i).trans (by exact_mod_cast h),he⟩

theorem stored_along : StoredAlong := by
  obtain ⟨c,hc⟩ := StoredLevels.budget
  refine ⟨c,?_⟩
  intro d G K H D A C f L s h U hd hs ht ha hD hlevel
  obtain ⟨hm,hx⟩ := simultaneous hs D
  refine ⟨move_size hm ((Nat.le_add_right ..).trans
    (hc d L 0 0 L hd le_rfl (Nat.zero_le _) (Nat.zero_le _))),?_⟩
  intro u v z he hu
  have hw : A.word = u.map (Travel.relabel f) ++ v.map (Travel.relabel f) := by
    rw [← ht.forget]
    change C.word.map _ = _
    rw [he,List.map_append]
  have hp : Run G A.start (u.map (Travel.relabel f)) (Placement.project f z) := by
    rw [← ht.forget]
    exact Placement.projectRun hu ht.edge
  have hy : Level H (L+L*L) z.stock := hlevel _ _ (Placement.project f z) hw hp
  have hz : ∀ i ∈ D, z.stock i ≤ s := fun _ hi => ha.small _ (hD hi) _ _ (Placement.project f z) hw hp
  have hn : L+L*L ≤ L+s + (L+s)*(L+s) := Nat.add_le_add
    (Nat.le_add_right ..) (Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_right ..))
  obtain ⟨r,hr,heq⟩ := hx _ _ _ hy hz
  have hbound : StoredLevels.offset d L (L+L*L) s ≤ elementary c (L+s) := (Nat.le_add_left ..).trans
    (hc d L _ s (L+s) hd (Nat.le_add_right ..) hn (Nat.le_add_left ..))
  exact ⟨r,fun i => (hr i).trans (by exact_mod_cast hbound),heq⟩

end VASS.Ordinary.Raw.Terminal
