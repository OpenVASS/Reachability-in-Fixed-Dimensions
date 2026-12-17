import Proofs.Upper.SignedSubstitutes.Length

/-! Erasure recovers a return on the same local graph,
including the sign restrictions on the original movement. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping

variable {d n P D a b L h k B M : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s : ℝ} {i : Fin d} {l : Fin n}
    {K H : Type} [Fintype K] [Fintype H]
    {t : K → Fin n} {w : K → List (Arc d)} {μ ν : K → ℝ}
    {e : K → Timeline.Step n (Fin d) (Charges d P)}
    {f : Fin n → Stock d} {u : List (Arc d)} {Q : Quote (Fin d) (Charges d P)}
open Travel.Pricing
variable {C : Pricing.Query (d+1) (Tests d P)} {r : ℕ} {y₀ : List (Arc (d+1))}

theorem axes_read (O : Finset (Fin d)) (y : List (Arc (d+1))) :
    readings (axes O) y = mask O (liftRow (effect (Inventory.erase y))) := by
  rw [← FL.axis_read]
  funext i
  rw [mask_at]
  by_cases hi : i ∈ O
  · have h : axes O i = FL.axis i := funext fun _ => if_pos hi
    rw [if_pos hi,readings,h]
    rfl
  have h : axes O i = fun _ => 0 := funext fun _ => if_neg hi
  rw [readings,h,if_neg hi]
  simp [reading,List.map_const']

theorem axes_limited (hg : BoundUpdates S.graph D) (hG : G ⊆ S.graph)
    (O : Finset (Fin d)) (l : Fin n) (u : List (Arc d)) :
    Pricing.Limited (FL.charged S G l u).graph (axes O) D := by
  intro i e he
  rw [axes]
  split
  · exact FL.axis_limited hg hG i e he
  simp

theorem local_substitute (hv : S.Valid) (hG : G ⊆ S.graph) (hl : G.length ≤ D)
    (hu : (FL.short S G).accepts l u) (hy : (FL.charged S G l u).substitute r y₀) :
    allowed S D l (Inventory.erase y₀) := by
  have h := Inventory.decode_substitute (Q := (FL.short S G).query l u)
    (E := feeMap S.letter (S.old l)) (FL.charge_nonneg hv hG hu) hy
  exact ⟨G,hG,hl,Retain.accepts_iff.mp h.1.1⟩

theorem coded (hv : S.Valid) (hg : BoundUpdates S.graph D) (hu : allowed S D l u)
    (O : Finset (Fin d)) (hD : D ≤ M) : ∃ C, Coded S D (FL.querySize d P M) O l u C := by
  obtain ⟨G,hG,hl,hu⟩ := hu
  have h : (FL.short S G).accepts l u := hu
  have hM : BoundUpdates S.graph M := fun e he i => (hg e he i).trans hD
  have hm : M ≤ FL.querySize d P M := by unfold FL.querySize pricedSize;omega
  refine ⟨FL.charged S G l u,FL.charged_ready hv hM hG (hl.trans hD) h,
    fun i e he => (axes_limited hM hG O l u i e he).trans hm,
    charged_length hM hG h,?_,?_⟩
  · rw [axes_read,FL.charged,Inventory.erase_word]
    rfl
  intro r y hy
  obtain ⟨_,hs,hpay⟩ := FL.charged_substitute hv hG h hy
  exact ⟨Inventory.erase y,local_substitute hv hG hl h hy,hs,Inventory.erase_length y,
    axes_read ..,hpay⟩

theorem signed_substitutes : SignedSubstitutes := by
  obtain ⟨b,hb⟩ := priced_bound
  have h := (elementary_start (id : ℕ → ℕ)).elementary b
  obtain ⟨c,hc⟩ := (h.add h).add (.const 1)
  refine ⟨c,?_⟩
  intro d P D hd hp
  have h₁ := hb d P (D+1) (hd.trans (Nat.le_succ _)) hp
  have h₂ : Fintype.card (Fee d P) ≤ pricedSize d P (D+1) := by unfold pricedSize;omega
  obtain ⟨hl,hL,ht⟩ := FL.query_sizes d P (D+1)
  exact ⟨_,(Nat.add_le_add_right (Nat.add_le_add h₁ (h₂.trans h₁)) 1).trans (hc (D+1)),
    hl,hL,ht,fun _ O _ _ hv hg hu => coded hv hg hu O (Nat.le_succ _)⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
