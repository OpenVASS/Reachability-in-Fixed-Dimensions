import Proofs.Upper.NestedReply.Relax

/-! In the full case use the actual cycle generators. The opening
shift and the error of the actual ledger are paid at the initial
ceiling, separately from the estimate on selected sites. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z M N : ℕ}

theorem nested_full (b : ℕ) :
    ∃ c g, ∀ {d r : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L P s h U : ℕ),
      3 ≤ r → d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L →
      cycleSpace G = H → Responsive J H →
      Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
      NestedReply G J C n L r s h U c g := by
  obtain ⟨e,he⟩ := actual_ledger
  obtain ⟨u,shift⟩ := Redemption.shift_opening b e
  obtain ⟨a,f,g,ha⟩ := Alphabet.nested_selection
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨v,hv⟩ := ((h.add (h.mul h)).add h).add h
  let c := a+v+1+f+e+u
  refine ⟨c,g,?_⟩
  intro d r G H J C n L P s h U hr hd hp hd' hp' hl hV hg hw h₀ R p q z hR hs ht K hn
  let Y := L+L*L
  have hy : L ≤ Y := Nat.le_add_right ..
  have hsmall : SmallSpace H Y := hg ▸ cycle_size hl hV
  have later : Late G H J C P (elementary b (L+s)) r (d+P+1) L s h (s+U) :=
    { h₀ with good := h₀.good.relax le_rfl le_rfl (Nat.le_add_left ..) }
  obtain ⟨m,hm⟩ := he G H C _ _ _ L hd' hl hV hg.le later.good
  obtain ⟨α,hα,ha',_⟩ := shift G H J C hd' (Nat.le_add_right ..) hp' hl hg.le later
  let T := J \ C.waiting
  have hpaid : Ledger.Paid T α m := (hm.paid _).mono (fun i h => (ha' i h).1)
  have hdim : rankOn (silentSpace H C.waiting) T ≤ 3 := by
    rw [rank_supported later.support,later.silent]
  obtain ⟨a',_,hz,hz'⟩ := later.signs
  obtain ⟨x,y,hxy,hpay⟩ := ha G C H T α m R p q z hd hp (hd'.trans hy) (hp'.trans hy)
    (hl.trans hy) later.letters.1 (fun Z hz => (later.letters.2 G (List.Subset.refl _) Z hz).1)
    hg.le hsmall later.good.run later.good.entry (fun _ hi => hw _ (later.waiting hi)) hr
    later.projected.le hdim ⟨_,hz,hz'⟩ hm.source hα hpaid hR hn
  have hr' : 2 ≤ r := by omega
  have hk : 1 ≤ K := Nat.succ_pos _
  have hcost : selectionCost a r 1 (Y+s+R x) ≤ selectionCost c r K (L+R x) := by
    have h₁ : Y+s+R x ≤ elementary v (L+R x) := by
      have hs' := hs.trans (hR hxy.1)
      have hm := Nat.mul_le_mul (Nat.le_add_right L (R x)) (Nat.le_add_right L (R x))
      apply le_trans _ (hv (L+R x))
      change Y+s+R x ≤ (L+R x)+(L+R x)*(L+R x)+(L+R x)+(L+R x)
      unfold Y
      omega
    exact (expand_cost hr' le_rfl h₁).trans
      (selectionCost.mono (by unfold c;omega) le_rfl hk le_rfl)
  have hc {t} (ht : t ≤ c) : elementary t (L+(s+U)) ≤ selectionCost c r K (L+s+U) := by
    rw [←Nat.add_assoc]
    exact selectionCost.pad hr' hk ht
  refine ⟨x,y,hxy,?_⟩
  apply (hpay.relax Alphabet.service_stable (by unfold c;omega : f ≤ c)
    (Nat.mul_le_mul hcost hcost) hcost le_rfl).map
  intro N t _ ht' hs'
  obtain ⟨l,hl',hn',heq,hp''⟩ := hs'
  have pay : Payment G J C (elementary u (L+(s+U))) N t m :=
    ⟨l,hl',hn',heq.1,hp''.mono (fun i h => (ha' i h).2)⟩
  exact part_reply (hm.part_room later.good (ht'.trans ((hR hxy.2.1).trans ht)) pay
    (hc (by unfold c;omega)) (hc (by unfold c;omega)))

end VASS.Ordinary.Raw.Terminal.Outer
