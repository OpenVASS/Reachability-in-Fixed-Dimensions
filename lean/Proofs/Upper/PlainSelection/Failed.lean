import Statements.PlainSelection
import Proofs.Upper.ReservedQuiet.Theorem

/-! With the ordinary charge the second failed peak test
already reaches the ordinary range of the preceding level. -/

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

namespace Plain

open Alphabet

variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

theorem failed (hr : 3 ≤ r) (ih : Inherited Base e c (r-1)) (sc : Scene G A H L)
    (hd : After r (rankOn H A.waiting) (silentSpace H A.waiting) T)
    (hb : b ≤ A.word.length) (hf : ¬AllRaised G A B b) (ho : OfferedList G A a b m)
    (hp : Ledger.Paid T x m) (hm : price e (L+L*Store.width B) ≤ M) :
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
  refine Plan.lift (ih K C _ T x m sc' ?_ hl ((o.lists hl).mp ho) hp hm)
    o.toOfferStore hl
  unfold Base
  rw [o.silent]
  have := o.projected
  unfold After at hd
  omega

theorem test (hr : 3 ≤ r) (ih : Inherited Base e c (r-1)) (sc : Scene G A H L)
    (hd : After r (rankOn H A.waiting) (silentSpace H A.waiting) T)
    (ht : Reservation.Test d L P e μ) :
    SelectionTest (held G A T c (r-1)) (unrestricted G A P) μ := by
  refine ⟨ht.increasing,ht.cap,ht.positive,?_⟩
  intro B h a l x cs hv hl hn hf _ hp
  have hs := Reservation.square_le L
  exact hold (failed hr ih sc hd hl hf (hv.source (hv.nonnil hn)) hp
    ((price.mono le_rfl (Nat.add_le_add hs (Nat.mul_le_mul_right _ hs))).trans (ht.failed B)))
    (List.length_pos_of_ne_nil hn)

theorem quiet (sc : Scene G A H L) (hs : SmallKernel (silentSpace H A.waiting) L)
    (hd : After r (rankOn H A.waiting) (silentSpace H A.waiting) T)
    (hP : P ≤ L) (hk : 1 ≤ k)
    (hX : travelFactor d (L+1) k n ≤ price e' L)
    (hM : ∀ B, price f₀ (L+B) ≤ μ B)
    (hw : QuietAt r c f₀ g₀ e') (hR : Monotone R₀)
    (hv : Visits G A a b cs) (hn : cs.length ≤ L+1)
    (hp : Ledger.Paid T x (moves cs)) (hq : Quiet T (L+1) k n x cs) :
    Query (held G A T c (r-1)) x a b cs μ R₀ s₀ t₀ (elementary g₀ (d+P)) := by
  by_cases hne : cs = []
  · subst cs
    cases hv
    exact Query.nil (fun _ hi => hp.start hi)
  obtain ⟨t,α,rfl,hat,_,_,hα,hf,he⟩ := quiet_input hq hk hn hv hne hp hX
  intro i j z _ _ hw'
  obtain ⟨u,v,hwin,hans⟩ := hw G A H T x cs α R₀ sc hs hd hP hat hv hn hp
    hα hf he hR i j z hw'
  exact ⟨u,v,hwin,hold (hans.relax le_rfl (hM _) (hM _) le_rfl) (List.length_pos_of_ne_nil hne)⟩

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
