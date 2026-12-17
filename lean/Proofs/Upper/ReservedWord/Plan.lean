import Proofs.Upper.ReservedWord.Projection

/-! A reserved answer is monotone in its size and peak thresholds.
Ordinary answers use no withdrawals. At an injective projection
the ordinary answer is recovered by cancellation. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}

namespace Reservation

theorem Serves.relax (h₀ : Z.Serves G A V T x a b M h N m)
    (hm : M ≤ M') (ht : h' ≤ h) (hn : N ≤ n) : Z.Serves G A V T x a b M' h' n m := by
  obtain ⟨t,h₁,h₂,h₃⟩ := h₀
  exact ⟨t,h₁.relax hm ht,h₂.trans hn,h₃⟩

theorem Serves.mono (h₀ : Z.Serves G A V T x a b M h N m)
    (hi : i ≤ a) (hl : b ≤ l) : Z.Serves G A V T x i l M h N m := by
  obtain ⟨t,h₁,h₂⟩ := h₀
  exact ⟨t,h₁.sub hi hl,h₂⟩

theorem service_stable :
    Stable (fun M t => Z.Serves G A V T x a b M t (k*M^j) m) :=
  fun hm ht hh => hh.relax hm ht (Nat.mul_le_mul_left k (Nat.pow_le_pow_left hm j))

theorem Plan.relax (hp : Z.Plan G A V T x a b m c j k L h)
    (hc : c ≤ c') (hk : k ≤ k') (hl : L ≤ L') (ht : h' ≤ h) :
    Z.Plan G A V T x a b m c' j k' L' h' := by
  apply (NestedWindows.relax hp service_stable hc hk hl ht).map
  exact fun _ _ _ _ h' => h'.relax le_rfl le_rfl (Nat.mul_le_mul_right _ hk)

theorem Ready.reserve (hz : Z.Ready G A V T x a b m B)
    (hs : Service G A T x a b M h N m) : Z.Serves G A V T x a b M h N m := by
  obtain ⟨t,ht,hn,hp,hq⟩ := hs
  exact ⟨t,ht,hn,hz.immediate hp,hq⟩

theorem Ready.ordinary (hz : Z.Ready G A V T x a b m B)
    (hs : RankSelection.Plan G A T x a b m c j k L h) : Z.Plan G A V T x a b m c j k L h :=
  NestedWindows.map hs (fun _ _ _ _ hh => hz.reserve hh)

theorem Serves.cancel (hs : Z.Serves G A V T x a b M h N m) (ht : Supported T V) :
    Service G A T x a b M h N m := by
  obtain ⟨t,hw,hn,hp,hq⟩ := hs
  exact ⟨t,hw,hn,hp.account.cancel ht,hq⟩

theorem Plan.cancel (hs : Z.Plan G A V T x a b m c j k L h) (ht : Supported T V) :
    RankSelection.Plan G A T x a b m c j k L h :=
  NestedWindows.map hs (fun _ _ _ _ hh => hh.cancel ht)

theorem inherited_base : ∃ e b, ∀ c, b ≤ c → Inherited e c 2 := by
  obtain ⟨e,b,h⟩ := affine_base
  refine ⟨e,b,?_⟩
  intro c hc d L a l X h' G A H Z T x m sc V _ hd hl ho hp hz hX
  exact hz.ordinary (h c hc G A H T x m sc hd hl ho hp hX)

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
