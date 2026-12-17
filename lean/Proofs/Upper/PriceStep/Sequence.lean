import Proofs.Upper.PriceStep.Count

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

variable {G T V : ℕ → ℕ}
    {U : ℕ}

def Sufficient (b : ℕ) :=
  ∀ i m, i ≤ m →
    totalCalls i ≤ elementary b m ∧
    Joint.bound m (i+1) ≤ elementary b m ∧
    Common.bound m (i+1) ≤ elementary b m

theorem sufficient : ∃ b, Sufficient b := by
  let X := {p : ℕ × ℕ // p.1 ≤ p.2}
  let s := fun p : X => p.val.2
  let I := fun p : X => p.val.1
  have h := elementary_start s
  obtain ⟨ht,hj,hc⟩ := common_bound (I:=I) (h.lower fun p => p.property) h
  obtain ⟨b,hb⟩ := ht.pair (hj.add hc)
  refine ⟨b,?_⟩
  intro i m hi
  have hx : totalCalls i ≤ elementary b m ∧
      jointCost i m + observationCost i m ≤ elementary b m := hb ⟨(i,m),hi⟩
  rw [← cast_joint,← cast_observation]
  exact ⟨hx.1,Nat.cast_le.mpr ((Nat.le_add_right ..).trans hx.2),
    Nat.cast_le.mpr ((Nat.le_add_left ..).trans hx.2)⟩

def Builds (a : ℕ) :=
  ∀ d k q x i j L B, d ≤ q → q ≤ x → i ≤ q → j ≤ q → L ≤ x → B ≤ x →
    ∀ f, Enough a f → ShortAt d k (elementary a q) f →
      ∃ S, ReadyStage d k i j L B (f^[calls i] x) S

theorem Builds.rounds (h : Builds a) (hf : Enough a f) (hs : ShortAt d k (elementary a q) f)
    (hd : d ≤ q) (hi : i ≤ q) (hj : j ≤ q) (hx : q ≤ x) (hl : L ≤ x) (hb : B ≤ x)
    (r : ℕ) (hc : f^[calls i*r] x ≤ C) (he : 1 ≤ E) (M : ℕ) :
    Rounds d i j (f^[calls i*r] x) r (start k i L B C E M) := by
  induction r generalizing x B with
  | zero => trivial
  | succ r ih =>
    obtain ⟨S,hS⟩ := h d k q x i j L B hd hx hi hj hl hb f hf hs
    rw [Nat.mul_succ,iterate_add_apply] at hc ⊢
    have hz : x ≤ f^[calls i] x := iterate_nat_le hf.ge (Nat.zero_le _) _
    have hu : f^[calls i] x ≤ f^[calls i*r] (f^[calls i] x) :=
      iterate_nat_le hf.ge (Nat.zero_le _) _
    exact ⟨S,(hS.stage C (hu.trans hc) E he M).mono (Nat.cast_le.mpr hu),
      ih (hx.trans hz) (hl.trans hz) hS.space hc⟩

theorem ShortAt.double (hs : ShortAt d k (elementary b q) f) (hf : Enough b f) (ha : a ≤ b) :
    ShortAt d k (elementary a q) (f^[2]) := by
  intro x hx l L hl hL
  have hq := ((Nat.le_add_right q a).trans (elementary_ge a q)).trans hx
  exact hs (f x) (hf.next hq) l L (hl.trans (Budget.elementary_index ha q)) (hL.trans (hf.ge _))

end CI

end VASS.Ordinary.Travel.Pricing
