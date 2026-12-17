import Proofs.Upper.RankSelection.Cost

/-! A failed cumulative test stores an active row without changing
the physical space used to measure stock rank. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

theorem SmallKernel.mono (hs : SmallKernel V L) (hl : L ≤ M) : SmallKernel V M := by
  obtain ⟨H,W,⟨s,hg,he⟩,rfl⟩ := hs
  exact ⟨H,W,⟨s,fun a ha i => (hg a ha i).trans hl,he⟩,rfl⟩

theorem Scene.store {i : Fin d} (sc : Scene G A H L)
    (o : PrivateStore G A H i b B K C) (hl : L ≤ M) (hk : K.length ≤ M) :
    Scene K C (silentSpace H {i}) M := by
  refine ⟨sc.dim.trans hl,hk,?_,o.space,o.run,?_,?_⟩
  · exact fun _ h j => (sc.updates _ (o.exactMap.edge _ h) j).trans hl
  · rw [o.start,o.active]
    exact fun _ h => (sc.entry _ (working_sub _ _ h)).trans hl
  rw [o.active]
  exact working_responsive _ _

theorem failure_size (e : ℕ) :
    ∃ f, ∀ L B, price e (L+L*Store.width B) ≤ price f (L+B) := by
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨u,hu⟩ := h.add (h.mul (((Bounds.Within.const 2).mul h).add (.const 1)))
  refine ⟨u+e+1,?_⟩
  intro L B
  apply price.nested (c := u) le_rfl
  apply le_trans _ (price.pad (le_refl u) (le_refl (L+B)))
  apply le_trans _ (hu (L+B))
  exact Nat.add_le_add (Nat.le_add_right ..) (Nat.mul_le_mul (Nat.le_add_right ..)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_left ..)) _))

theorem failed_plan (hr : 3 ≤ r) (ih : Ranked e c (r-1)) (sc : Scene G A H L)
    (hs : SmallKernel (silentSpace H A.waiting) L)
    (hz : ∃ z ∈ silentSpace H A.waiting, Available T z)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r+1)
    (hb : b ≤ A.word.length) (hf : ¬AllRaised G A B b) (ho : OfferedList G A a b m)
    (hx : x ∈ silentSpace H A.waiting) (hp : Ledger.Paid T x m)
    (hM : price e (L+L*Store.width B) ≤ M) :
    Plan G A T x a b m c (r-1) M M h := by
  unfold AllRaised at hf
  push Not at hf
  obtain ⟨i,hi,hf⟩ := hf
  obtain ⟨K,C,o⟩ := store_failure G A H i sc.run sc.space sc.active hb (le_refl B)
    (Unraised.mem.mpr ⟨hi,hf⟩)
  have hL : L ≤ L+L*Store.width B := Nat.le_add_right ..
  have sc' := sc.store o hL (o.length.trans ((Nat.mul_le_mul_right _ sc.length).trans
    (Nat.le_add_left ..)))
  have hl := o.count.ge
  refine Plan.lift (ih K C _ T x m sc' ?_ ?_ ?_ hl ((o.lists hl).mp ho) ?_ hp hM)
    o.toOfferStore hl
  · rw [o.silent];exact hs.mono hL
  · rw [o.silent];exact hz
  · rw [o.silent];have := o.projected;omega
  rw [o.silent];exact hx

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
