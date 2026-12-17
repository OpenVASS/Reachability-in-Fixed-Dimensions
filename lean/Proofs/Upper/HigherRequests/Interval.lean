import Statements.HigherRequests
import Proofs.Upper.RankDefect.Budget

/-! Extend the scale interval by one place at each end. This lets a
request whose sweep is fixed on the larger interval answer a question
inside the original interval with no additional tests. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z : ℕ}

theorem part_reply {M T : ℕ} (hp : Scales.Part G J C E M T) : Reply G J C E M T := by
  obtain ⟨t,hl,hc⟩ := hp
  exact ⟨t,hl,hc.count,hc.paid,hc.finish⟩

theorem Priced.relax {c' g' : ℕ} (hp : Priced G J C n L r s h U c g)
    (hc : c ≤ c') (hg : elementary g n ≤ elementary g' n) :
    Priced G J C n L r s h U c' g' := by
  intro R p q z hR hs ht K hn
  have hK := Nat.succ_le_succ hg
  obtain ⟨x,y,hxy,h⟩ := hp R p q z hR hs ht
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hK z)) p).trans hn)
  exact ⟨x,y,hxy,part_reply (h.part.relax (selectionCost.mono hc le_rfl hK le_rfl)
    (selectionCost.mono hc le_rfl hK le_rfl) le_rfl)⟩

theorem extend_interval (hR : Monotone R) (hpq : p ≤ q) (hs : s ≤ R p) (ht : R q ≤ h) :
    ∃ f : ℕ → ℕ, Monotone f ∧ f p = s ∧ f (q+2) = h ∧
      ∀ i, p+1 ≤ i → i ≤ q+1 → f i = R (i-1) := by
  let f (i : ℕ) := if i ≤ p then s else if q+1 < i then h else R (i-1)
  refine ⟨f,?_,by simp [f],by simp [f,show ¬q+2 ≤ p by omega],?_⟩
  · intro i j hij
    unfold f
    split_ifs
    all_goals first
      | exact le_rfl
      | omega
      | exact hs.trans ((hR hpq).trans ht)
      | exact hs.trans (hR (by omega))
      | exact (hR (by omega)).trans ht
      | exact hR (by omega)
  · intro i hi hj
    simp [f,show ¬i ≤ p by omega,show ¬q+1 < i by omega]

theorem Priced.of_request (hk : k ≤ elementary g n + 1)
    (hh : ∀ (R : ℕ → ℕ) (p q : ℕ), Monotone R → R p = s → R q = h →
      Scales.Request d p q k (fun x y =>
        Scales.Part G J C (selectionCost c r (elementary g n + 1) (L+s+U))
          (Scales.budget c r (elementary g n + 1) L R x) (R y))) :
    Priced G J C n L r s h U c g := by
  intro R p q z hR hs ht K hn
  have hpq : p ≤ q := by omega
  obtain ⟨f,hf,h₁,h₂,h₃⟩ := extend_interval hR hpq hs ht
  have hwidth := (Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hk z)) p).trans hn
  obtain ⟨x,y,hxy,h⟩ := hh f p (q+2) hf h₁ h₂ (p+1) (q+1) z (by omega) (by omega)
    (by omega)
  obtain ⟨hx,hy,hz⟩ := hxy
  unfold Scales.budget at h
  rw [h₃ x hx (by omega),h₃ y (by omega) hy] at h
  exact ⟨x-1,y-1,⟨by omega,by omega,by omega⟩,part_reply h⟩

end VASS.Ordinary.Raw.Terminal.Outer
