import Proofs.Upper.HigherRequests.Interval

/-! Charge an elementary change in the current size to the numerical
iteration constant. This does not change the number of scale tests. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z : ℕ}

open Budget Function

theorem expand_cost {X Y : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hY : Y ≤ elementary b X) :
    selectionCost c r k Y ≤ selectionCost (c+b+1) r k X := by
  let Z := (F r)^[b] (X+(c+b+1))
  have h₁ : Y ≤ Z :=
    hY.trans (iter_both hr le_rfl (by omega : X+b ≤ X+(c+b+1)))
  have h₂ : c ≤ Z := (show c ≤ X+(c+b+1) by omega).trans (grow ..)
  have h₃ := (F_two_add h₁ h₂).trans (F_index hr _)
  have h₄ : c*k+(b+1) ≤ (c+b+1)*k := by
    rw [Nat.add_assoc,Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hk) _
  unfold selectionCost
  apply le_trans _ (iter_both (le_refl r) h₄ (le_refl (X+(c+b+1))))
  rw [iterate_add_apply,iterate_succ_apply' (F r) b]
  exact iter_both (le_refl r) le_rfl h₃

theorem Priced.expand {M : ℕ} (hprice : Priced G J C n M r s h U c g)
    (hr : 2 ≤ r) (hM : M ≤ elementary b (L+s)) :
    Priced G J C n L r s h U (c+1+b+1) g := by
  intro R p q z hR hs ht K hq
  obtain ⟨x,y,hxy,hp⟩ := hprice R p q z hR hs ht hq
  have hc {v : ℕ} (hv : s ≤ v) :
      selectionCost c r K (M+v) ≤ selectionCost (c+1+b+1) r K (L+v) := by
    have hm := hM.trans (elementary_mono b (Nat.add_le_add_left hv L))
    have hn : v ≤ elementary b (L+v) := (show v ≤ L+v+b by omega).trans (elementary_ge ..)
    exact (scale_cost hr (Nat.succ_pos _) (Nat.add_le_add hm hn)).trans
      (expand_cost hr (Nat.succ_pos _) le_rfl)
  have he := hc (Nat.le_add_right s U)
  rw [← Nat.add_assoc,← Nat.add_assoc] at he
  exact ⟨x,y,hxy,part_reply (hp.part.relax he (hc (hs.trans (hR hxy.1))) le_rfl)⟩

theorem Late.enlarge_size {M : ℕ}
    (ha : Late G H J C P (elementary b (L+s)) r k L s h U) (hl : L ≤ M)
    (hn : ¬Crosses G H C r (s+M) h) :
    Late G H J C P (elementary b (M+s)) r k M s h U := by
  refine { ha with level := ?_,signs := ?_,noCut := hn }
  · intro u v z he hw
    obtain ⟨a,ha,hz⟩ := ha.level u v z he hw
    have hm := Nat.add_le_add hl (Nat.mul_le_mul hl hl)
    exact ⟨a,fun i => (ha i).trans (by exact_mod_cast hm),hz⟩
  obtain ⟨a,hb,hs,hv⟩ := ha.signs
  exact ⟨a,hb.mono (elementary_mono b (Nat.add_le_add_right hl _)),hs,hv⟩

theorem cycle_size (hl : G.length ≤ L) (hv : BoundUpdates G L) :
    SmallSpace (cycleSpace G) (L+L*L) := by
  have h := Heights.projected hl hv Finset.univ
  have he : (cycleSpace G).map (mask Finset.univ) = cycleSpace G := by
    have eq (u : Stock d) : mask Finset.univ u = u := by ext; simp [mask_apply]
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rwa [eq]
    · exact fun x hx => ⟨x,hx,eq x⟩
  rw [he] at h
  obtain ⟨a,ha,hg⟩ := h
  exact ⟨a,fun f hf i => (ha f hf i).trans (Nat.le_add_left ..),hg⟩

end VASS.Ordinary.Raw.Terminal.Outer
