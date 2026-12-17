import Proofs.Upper.AffineBase.Plane

/-! OH §2. At projected rank four the movement on the stock tests
is at most a line. The positive plane argument applies even if
that line has both signs and the starting stock is arbitrary. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}
variable {i₀ : Fin d} {Z : Space d}

theorem stationary (sc : Scene G A H L) (ht : rankOn (silentSpace H A.waiting) T = 0)
    (ho : OfferedList G A a b m) (hp : Ledger.Paid T x m) :
    Service G A T x a b L h (4*d+2) m := by
  have hm := silent_offers sc.space ho
  have hu : ∀ i, m.get i ∈ silentSpace H A.waiting := fun i => hm _ (List.get_mem m i)
  rw [← List.ofFn_get m] at hp ho ⊢
  obtain ⟨w,hw⟩ := line_stock _ T x m.get hu ((test_iff _).mp hp) (.inl ht)
  exact saved_service sc.length sc.updates ho hw

theorem Plan.recover (hs : Plan G A D y a b m c j k L h)
    (he : ∀ i ∈ D, y i = x i) (hf : FreeOrder (T \ D) x m) :
    Plan G A T x a b m c j k L h := by
  apply Plan.restore _ hf
  apply NestedWindows.map hs
  rintro _ _ _ _ ⟨t,ht,hn,hp,hq⟩
  exact ⟨t,ht,hn,hp,hq.mono (fun i hi => (he i hi).le)⟩

theorem Scene.extend (sc : Scene G A H L) (hz : H ≤ Z) : Scene G A Z L := by
  refine { sc with space := sc.space.trans hz, active := ?_ }
  intro i hi
  obtain ⟨v,hv,h⟩ := sc.active i hi
  exact ⟨_,hz hv,h⟩

theorem affine_base : AffineBase := by
  obtain ⟨a,b,g,ha⟩ := planar_interval
  obtain ⟨u,hu⟩ := old_visits
  have hf := elementary_start (id : ℕ → ℕ)
  obtain ⟨v,hv⟩ := ((Bounds.Within.const 4).mul hf).add (.const 2)
  let e := a+g+v+1
  refine ⟨e,b+u,?_⟩
  intro c hc d L i j X h G A H T x m sc V hd hb ho hp hX
  have hl : L ≤ X := (price.base ..).trans hX
  have h₁ : 4*L+2 ≤ X :=
    (show 4*L+2 ≤ elementary v L from hv L).trans
      ((price.pad (by unfold e;omega) le_rfl).trans hX)
  by_cases ht : rankOn V T = 0
  · have := sc.dim
    exact Plan.single ((stationary (h := h) sc ht ho hp).relax hl le_rfl
      (by omega : 4*d+2 ≤ X)) (by decide) (by omega)
  by_cases hr : rankOn H A.waiting ≤ 3
  · exact Choice.finish
      (fun R hR => Choice.immediate (hu G A H T x m R sc hr hb ho hp hR) le_rfl
        (fun t => (show 1 ≤ L+1+L+L+t+u by omega).trans (selectionCost.ge ..)))
      le_rfl (by omega) (by omega)
      (fun _ => selectionCost.mono (by omega) le_rfl le_rfl (by omega))
  obtain ⟨D,_,Z,y,hz,he,hr',hy,hp',hpaid,heq,hfree⟩ :=
    with_opening T A.waiting (silent_offers sc.space ho) hp
  have sc' := sc.extend hz
  have h₂ : price a L+L ≤ X :=
    (price.add (price.mono (by omega : a ≤ a+g+v) le_rfl) (price.base ..)).trans hX
  have h₃ : elementary g L ≤ X := (price.pad (by unfold e;omega) le_rfl).trans hX
  have hs (R : ℕ → ℕ) (hR : Monotone R) := ha G A Z D R y m sc.dim sc.length sc.updates sc'.space
    sc.run sc.entry sc'.active (le_refl 2) (by omega) (by unfold V at *;omega) hp' hb ho hy hpaid hR
  apply Plan.recover _ heq hfree
  exact Choice.finish (fun R hR => Choice.immediate (hs R hR) le_rfl
    (fun t => (show 1 ≤ price a L+L+t+b by
      have hd' := (full_on_support (projected_support V T)).1.trans
        (T.card_le_univ.trans (Fintype.card_fin _).le)
      change rankOn V T ≤ d at hd'
      have := sc.dim
      omega).trans (selectionCost.ge ..)))
    le_rfl h₃ (by omega)
    (fun t => selectionCost.mono (by omega) le_rfl le_rfl (Nat.add_le_add_right h₂ t))

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
