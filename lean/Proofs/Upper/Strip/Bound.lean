import Proofs.Upper.Strip.Trace

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : Arc d}

theorem reading {s t : ℕ × ℕ} (hw : Trace (step G x i B) s w t) :
    w ⊆ G ∧ (t.2 : ℤ) = s.2 + effect w i := by
  induction hw with
  | nil => exact ⟨List.nil_subset _,by simp⟩
  | cons h _ ih =>
    obtain ⟨ha,y,z,hf,_,rfl,rfl,_⟩ := h
    refine ⟨List.cons_subset.mpr ⟨ha,ih.1⟩,?_⟩
    rw [ih.2,effect_cons,← add_assoc]
    exact congrArg (· + _) (hf.2.2 i)

theorem strip_bound : StripBound := by
  rintro d G w x y i B V hw hr hv hs u v z rfl hu
  obtain ⟨t,ht,_⟩ := (hs.trace hw hr (Located.initial G x)).cut
  obtain ⟨r,hg,hl⟩ := trim ht
  have h₁ := (reading ht).2
  obtain ⟨hsub,h₂⟩ := reading hg
  have h₃ := hu.effect_eq i
  have he : (z.stock i : ℤ) - x.stock i = effect r i := by
    dsimp only [point] at h₁ h₂
    omega
  rw [he]
  exact (effect_bound hsub i V (fun _ h => hv _ h _)).trans (Nat.mul_le_mul_right _ hl)

def capacity (s : ℕ) := s + s*(s*s)*s

theorem in_box (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hw : Run G x w y) (hr : ReachControl G y.pc x.pc) (hx : x.stock i ≤ B)
    (hs : Strip G x w i B) :
    Store.InBox G (Eliminate.unit i) (capacity (L+B)) x w := by
  intro u v z he hu
  have h := strip_bound G w x y i B L hw hr hv hs _ _ _ he hu
  have hL := Nat.le_add_right L B
  have hB := Nat.le_add_left B L
  have hm := h.trans (Nat.mul_le_mul (Nat.mul_le_mul (hl.trans hL)
    (Nat.mul_le_mul (hd.trans hL) hB)) hL)
  rw [Eliminate.read_unit,Int.natAbs_natCast,capacity]
  omega

open Store

theorem stored (hg : cycleRank G ≤ 2) (hi : Live G i) (Q : ℕ) :
    cycleRank (product G (Eliminate.unit i) Q) ≤ 1 := by
  obtain ⟨c,hc,he⟩ := hi
  have := cycleRank_store (f := Eliminate.unit i) Q
    ⟨c,hc,by rw [cost,Eliminate.pair_unit];exact he⟩
  omega

end VASS.Ordinary.Raw.Plane
