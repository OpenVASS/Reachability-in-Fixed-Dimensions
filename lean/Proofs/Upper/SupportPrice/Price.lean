import Proofs.Upper.SupportPrice.Access
import Proofs.Upper.MixedCrossing.Route
import Proofs.Upper.RankDefect.Loss

/-! At excess one, a bounded support and the absence of a one-way
drift give a price directly. The threshold for the drift depends on
the initial size, while the stored height can be arbitrarily large. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}
variable {a₀ e : ℕ}

theorem support_price (a₀ e : ℕ) :
    ∃ c g, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
        (A : Chunk d) (i : Fin d) (n L r s h U : ℕ),
      2 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → BoundUpdates G n →
      cycleSpace G ≤ H → A.Good G s h U → i ∈ A.after →
      rankOn H A.after ≤ rankOn H {i} →
      rankOn (silentSpace H A.after) A.waiting = r+1 →
      (supportVisit A).graph.length ≤ n + elementary a₀ n →
      ¬Drift A i (elementary e n) → Priced G J A n L r s h U c g := by
  obtain ⟨c,hc⟩ := route_price
  obtain ⟨t,ht⟩ := support_access
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := h.add ((h.add (.const 1)).mul (h.elementary t))
  have hh := h.add (h.elementary a₀)
  obtain ⟨g,hg⟩ := (hh.mul ((h.elementary e).add (.const 1))).add (hh.elementary t)
  refine ⟨c+1+b+1,g,?_⟩
  intro d G H J A i n L r s h U hr hd hd' hl hv hv' hspace hu hi hD hR hsup hno
  let P := min (n + elementary a₀ n) L
  let M := L + (s+1)*elementary t P
  have hP : d ≤ P := le_min (hd.trans (Nat.le_add_right ..)) hd'
  have hp : (supportVisit A).graph.length ≤ P :=
    le_min hsup ((support_short hu.run.subset).trans hl)
  have hu' : BoundUpdates G P :=
    fun _ h j => le_min ((hv' _ h j).trans (Nat.le_add_right ..)) (hv _ h j)
  obtain ⟨K,f,C,js,bs,hK,hV,hm,hf,hw,hI,hroute,hcount⟩ :=
    ht G H A i P s h U _ hP hp hu' hspace hu hi hD hno
  have hL : L ≤ M := Nat.le_add_right ..
  have hl : K.length ≤ M := hK.trans (Nat.le_add_left ..)
  have hv : BoundUpdates K M := fun _ h i => (hV _ h i).trans ((min_le_right ..).trans hL)
  have h₀ : P ≤ n + elementary a₀ n := min_le_left ..
  have hn : js.length ≤ elementary g n + 1 := by
    apply le_trans _ (Nat.le_add_right ..)
    exact hcount.trans ((Nat.add_le_add (Nat.mul_le_mul_right _ h₀)
      (elementary_mono _ h₀)).trans (hg n))
  have hM : M ≤ elementary b (L+s) := by
    apply le_trans _ (hb (L+s))
    exact Nat.add_le_add (Nat.le_add_right ..) (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.le_add_left ..) _)
      (elementary_mono _ ((min_le_right ..).trans (Nat.le_add_right ..))))
  exact (hc G K H J A C f n M r s h U g js bs hr (hd'.trans hL) hl hv hspace hu hm hf hw
    hR hI hroute hn).expand hr hM

end VASS.Ordinary.Raw.Terminal.Outer
