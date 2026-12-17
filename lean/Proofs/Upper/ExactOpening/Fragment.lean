import Statements.ExactOpening
import Proofs.Upper.StockShare.Zero
import Proofs.Upper.OrdinarySplit.Theorem

/-! Zero credit and full protection turn a reserved plan into an
ordinary plan without requiring injectivity of the current tests. -/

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

theorem exact_fragment : ExactFragment := by
  intro d L a b e c j X h G A H T x m ih sc V hs hd hb ho hp hx hX
  let Z := Reservation.openPool (d := d) Finset.univ []
  have hz : Z.Ready G A V T x a b m L := by
    refine ⟨by simp [Z,Reservation.Sized,Reservation.openPool],
      fun _ _ _ v _ => univ_letter v,univ_letter _,?_⟩
    simpa [Z,Reservation.openPool,allowance] using
      hx.empty_share (Finset.subset_univ _) (fees Z.cone) (allowance m)
  apply NestedWindows.map (ih G A H Z T x m sc hs hd hb ho hp hz hX)
  rintro _ _ _ _ ⟨t,ht,hn,⟨f,g,u,v,he,_,_,hc⟩,hq⟩
  have h₀ : Supported Z.older V :=
    fun _ _ i hi => (hi (Finset.mem_univ i)).elim
  exact ⟨t,ht,hn,he.cancel_zero (by simpa [Z,Reservation.openPool] using hc) h₀,hq⟩

theorem exact_omissions (hr : 3 ≤ r) (ih : Reservation.Inherited e c (r-1))
    (sc : Scene G A H L) (hs : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (he : RankEases (silentSpace H A.waiting) T x m n)
    (hb : b ≤ A.word.length) (ho : OfferedList G A a b m) (hp : Ledger.Paid T x m) :
    Plan G A T x a b m c (r-1) (n*price e L) (price e L) h := by
  induction he generalizing a with
  | nil x _ =>
    cases ho with
    | nil hab => exact NestedWindows.fixed stable (Service.nil hab (fun _ hi => hp.start hi))
  | @cons x u v n D _ _ hk hx _ hf hp' _ next =>
    obtain ⟨i,_,hi,h₁,h₂⟩ := offered_split ho
    have h₃ := exact_fragment (h := h) G A H D x u ih sc hs (by omega) (hi.trans hb) h₁ hp'
      ⟨_,hx,fun _ _ => rfl⟩ le_rfl
    rw [Nat.succ_mul,Nat.add_comm (n*price e L)]
    exact (h₃.restore hf).append (next h₂ hp.last) le_rfl

end VASS.Ordinary.Raw.Terminal.Redemption
