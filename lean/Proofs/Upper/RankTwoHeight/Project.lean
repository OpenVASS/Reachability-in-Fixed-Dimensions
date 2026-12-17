import Proofs.Upper.RankTwoHeight.Readings
import Proofs.Upper.Blocks.Circulations

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}

namespace Heights

variable {f : Price d} {z : Stock d} {X Y Z : Stocking d}
variable {s : ℕ → Config d}

theorem projected (hl : G.length ≤ L) (hv : BoundUpdates G V) (W : Finset (Fin d)) :
    SmallSpace ((cycleSpace G).map (mask W)) (L*V) := by
  let proj (c : List (Arc d)) (i : Fin d) := if i ∈ W then effect c i else 0
  let S := {u : Price d | ∃ c, SimpleCycle G c ∧ proj c = u}
  have eq (c : List (Arc d)) : liftRow (proj c) = mask W (liftRow (effect c)) := by
    ext i;by_cases hi : i ∈ W <;> simp [mask_apply,proj,hi,liftRow]
  refine ⟨S,?_,?_⟩
  · rintro _ ⟨c,hc,rfl⟩ i
    by_cases hi : i ∈ W
    · simpa only [proj,if_pos hi] using hc.size hl hv i
    simp [proj,hi]
  · rw [cycleSpace,Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨c,hc,rfl⟩,rfl⟩
      exact ⟨_,⟨c,hc,rfl⟩,(eq c).symm⟩
    · rintro ⟨_,⟨c,hc,rfl⟩,rfl⟩
      exact ⟨_,⟨c,hc,rfl⟩,eq c⟩

theorem Readings.stream (ht : Readings G W p q x w s) (hv : BoundUpdates G V)
    (hc : ¬StrictCover G W p w) : Stream (fun _ => (cycleSpace G).map (mask W)) s V w.length := by
  refine ⟨fun _ ha => ht.step hv ha,?_,?_⟩
  · intro a b hab _ hp
    obtain ⟨v,_,hw,hv⟩ := ht.interval hab.le hp
    refine ⟨_,closed_space hw,?_⟩
    ext i
    by_cases hi : i ∈ W
    · rw [mask_apply,if_pos hi,Pi.sub_apply,liftRow,liftMark,liftMark,eq_sub_iff_add_eq,
        add_comm]
      exact_mod_cast (hv i hi).symm
    simp [mask_apply,hi,liftMark,ht.zero _ _ hi]
  · intro a b hab _ hp h i
    obtain ⟨v,he,hw,hv⟩ := ht.interval hab.le hp
    by_cases hi : i ∈ W
    · by_contra hne
      apply hc
      refine ⟨_,_,_,_,he,ht.pre a,hw,?_,i,hi,?_⟩
      · intro j hj
        have := hv j hj
        have := h j
        omega
      · have := hv i hi
        have := h i
        omega
    rw [ht.zero _ _ hi,ht.zero _ _ hi]

def cost (d L V : ℕ) := stepCost d (L*V) (L+1) V ^ (L+1)

theorem bound (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (hr : rankOn (cycleSpace G) W ≤ 2) (hw : Walk G p w q) (hx : Legal W x w)
    (ha : ∀ i ∈ W, x i ≤ A) (hc : ¬StrictCover G W p w) :
    Travel.Below W x w ((1+A) * cost d L V) := by
  obtain ⟨s,hs⟩ := readings hw hx
  have hu := by_controls (H := fun _ => (cycleSpace G).map (mask W)) (fun _ => hr)
    (fun _ => projected hl hv W) (hs.initial ha) (hs.stream hv hc)
    (hs.number hl) (hs.number hl)
  intro u v he i hi
  have hb := hu u.length (by rw [he,List.length_append];omega) i
  have ht := hs.exact u.length i hi
  rw [he,List.take_left] at ht
  rw [← ht]
  exact_mod_cast hb

end Heights
end VASS.Ordinary.Raw.Terminal
