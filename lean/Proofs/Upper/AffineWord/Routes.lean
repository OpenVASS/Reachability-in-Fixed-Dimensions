import Proofs.Upper.AffineWord.Slot

/-! The short source can spend one test per original component.
For a large store in the mixed-sign case, use the same bridge list
on the actual cut interval. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {U E n' : ℕ} {J : Finset (Fin d)}

theorem WordRule.short (hw : WordRule c w g) :
    ∃ f k, ∀ {d r L n : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
    4 ≤ r → Scene G A H L → d ≤ n → G.length ≤ n → BoundUpdates G n →
    let V := silentSpace H A.waiting
    Supported T V → dimension H ≤ 2*r+1 →
    OfferedList G A 0 A.word.length m → x ∈ silentSpace ⊤ A.waiting →
    Ledger.Paid T x m → Monotone R →
    Choice G A T x 0 A.word.length m c (r-1) (fun B => price f (L+B)) R (elementary k n) 1 := by
  obtain ⟨f,v,hf⟩ := hw.slot
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨k,hk⟩ := (e.add (.const 1)).mul (e.elementary v)
  refine ⟨f+2,k,?_⟩
  intro d r L n G A H T x m R hr sc hd hl hv V hs hh ho hx hp hR
  let P := min n L
  have hP : d ≤ P := le_min hd sc.dim
  have hl' : G.length ≤ P := le_min hl sc.length
  have hv' : BoundUpdates G P := fun _ ha j => le_min (hv _ ha j) (sc.updates _ ha j)
  let μ := fun B => price f (L+B)
  have hμ : Monotone μ := fun _ _ h => price.mono le_rfl (Nat.add_le_add_left h _)
  have hgo : AtSlot G A ⊤ T c (r-1) μ R (elementary v P) := by
    intro i l y t hslot h₁ _ h₂
    exact hf G A H T y t R hr sc hP (min_le_right ..) hl' hv' hs
      ((rank_sum H _).le.trans hh) hslot h₁ h₂ hR
  apply (interval hgo hμ hR le_top hl' sc.run le_rfl ho hx hp).relax
  · exact (Nat.mul_le_mul (Nat.succ_le_succ (min_le_left ..))
      (elementary_mono _ (min_le_left ..))).trans (hk n)
  · exact fun _ => price.mono (by omega) le_rfl
  intro t
  rw [one_mul]
  have hp' : P ≤ L := min_le_right ..
  have h₁ : P+1 ≤ price (f+1) (L+t) :=
    (show P+1 ≤ L+t+(f+1) by omega).trans (selectionCost.ge ..)
  exact price.mul h₁ (price.mono (Nat.le_succ _) le_rfl)

theorem WordRule.native (hw : WordRule c w g) :
    ∃ k, ∀ {d r L n : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
    4 ≤ r → Scene G A H L → d ≤ n → Supported T (silentSpace H A.waiting) → dimension H = 2*r →
    ((∃ P, P ≤ n ∧ P ≤ L ∧ Alphabet G P) ∨ (∃ P, P ≤ n ∧ FewBridges G A.word P)) →
    OfferedList G A 0 A.word.length m → Ledger.Paid T x m → Monotone R →
    Choice G A T x 0 A.word.length m c (r-1) (fun B => price w (L+B)) R (elementary k n) 1 := by
  obtain ⟨u,hu⟩ := Exchange.size
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨k,hk⟩ := (e.add ((e.add e).elementary u)).elementary g
  refine ⟨k,?_⟩
  intro d r L n G A H T x m R hr sc hd hs hh hkind ho hp hR
  let N := n + elementary u (n+n)
  obtain ⟨js,bs,ht⟩ := component_split _ _ _ _ sc.run
  have hq : ∃ P, P ≤ L ∧ BoundUpdates G P ∧ (∀ J ∈ js, J.graph.length ≤ P) ∧
      (P ≤ N ∨ js.length ≤ N) := by
    rcases hkind with ⟨P,hP,hP',ha⟩|⟨P,hP,hfew⟩
    · exact ⟨P,hP',ha.1,fun _ hj => (ha.2 G (List.Subset.refl _) _ (ht.slots _ hj)).1,
        .inl (hP.trans (Nat.le_add_right ..))⟩
    have hv := hfew.visits ht
    rw [FewBridges.limit] at hv
    have hb := (hu (d+P)).1.trans (elementary_mono _ (Nat.add_le_add hd hP))
    exact ⟨L,le_rfl,sc.updates,fun _ hj => (ht.slots _ hj).length_le.trans sc.length,
      .inr (hv.trans (hb.trans (Nat.le_add_left ..)))⟩
  obtain ⟨P,hP,hv,hj,hcount⟩ := hq
  obtain ⟨cs,hcs,hlen,hp'⟩ := pool_route hv hj ht.itinerary ht.slots ht.bridges
    (C := A) (.nil _) (by simp)
  have hpo : Pooled G A 0 A.word.length P js.length := ⟨cs,hcs,hlen.le,hp'⟩
  have hlen' := ht.count.trans (Nat.succ_le_succ sc.length)
  intro p q z hab
  have hw' : elementary g N ≤ elementary k n := hk n
  simp only [one_mul]
  exact hw r hr G A H T x m R sc ⟨hs,((rank_sum H _).trans hh).le⟩
    (hd.trans (Nat.le_add_right ..)) hP hlen' hcount hpo ho hp hR p q z
    ((Nat.add_le_add_left (Scan.width_mono _ (Nat.add_le_add_right hw' z)) p).trans hab)

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
