import Proofs.Upper.ReservedTests.Choice

/-! Private offers agree in the store. Projecting the selected
sites back preserves the entire movement list, including rows
invisible to the current tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}
variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

namespace Reservation

theorem Ready.store (hz : Z.Ready G A V T x a b p L)
    (o : OfferStore G A K C) (hb : b ≤ C.word.length) (hl : L ≤ M) :
    Z.Ready K C V T x a b p M := by
  refine ⟨hz.size.mono hl,?_,hz.funds,hz.grant⟩
  exact fun j hi hj v hv => hz.cover j hi hj v ((o.offers j (hj.trans hb) v).mpr hv)

theorem Plan.lift (hp : Z.Plan K C V T x a b m c j k L h) (o : OfferStore G A K C)
    (hb : b ≤ C.word.length) : Z.Plan G A V T x a b m c j k L h := by
  apply NestedWindows.map hp
  rintro M t _ _ ⟨u,ht,hn,he,hx⟩
  obtain ⟨v,hv,heq⟩ := o.lift a b M t u hb ht
  have hl := congrArg List.length heq
  simp only [List.length_map] at hl
  exact ⟨v,hv,hl.le.trans hn,heq.symm ▸ he,heq.symm ▸ hx⟩

theorem failed_plan (hr : 3 ≤ r) (ih : Inherited e c (r-1)) (sc : Scene G A H L)
    (hs : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (hb : b ≤ A.word.length) (hf : ¬AllRaised G A B b) (ho : OfferedList G A a b m)
    (hp : Ledger.Paid T x m) (hz : Z.Ready G A (silentSpace H A.waiting) T x a b m L)
    (hM : price e (L+L*Store.width B) ≤ M) :
    Z.Plan G A (silentSpace H A.waiting) T x a b m c (r-1) M M h := by
  unfold AllRaised at hf
  push Not at hf
  obtain ⟨i,hi,hf⟩ := hf
  obtain ⟨K,C,o⟩ := store_failure G A H i sc.run sc.space sc.active hb (le_refl B)
    (Unraised.mem.mpr ⟨hi,hf⟩)
  have hL : L ≤ L+L*Store.width B := Nat.le_add_right ..
  have sc' := sc.store o hL (o.length.trans ((Nat.mul_le_mul_right _ sc.length).trans
    (Nat.le_add_left ..)))
  have hl := o.count.ge
  apply Plan.lift _ o.toOfferStore hl
  rw [← o.silent]
  refine ih K C _ Z T x m sc' ?_ ?_ hl ((o.lists hl).mp ho) hp ?_ hM
  · rw [o.silent];exact hs.mono hL
  · rw [o.silent];have := o.projected;omega
  rw [o.silent];exact hz.store o.toOfferStore hl hL

theorem failed_test : FailedTest := by
  intro d L a b c e r B M h G A H Z T x m hr ih sc V hs hd
  exact failed_plan hr ih sc hs hd

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
