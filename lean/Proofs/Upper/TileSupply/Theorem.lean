import Proofs.Upper.TileSupply.Frequent

/-! Combine block extraction with the repeated-type estimate of CI. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}
    {good ok : Row d → Prop} {X : Finset (Config d)}
    {P N D : ℕ}

theorem demands_fit (hs : ∀ e ∈ s, P*R ≤ s.count e) (hn : as.length ≤ P)
    (ha : ∀ a ∈ as, a.pattern ∈ s ∧ a.copiesUsed ≤ R) : demand as ≤ s := by
  refine enough hs ?_ ?_
  · intro e he
    obtain ⟨a,ha',ha''⟩ := Multiset.mem_bind.mp he
    rw [(Multiset.mem_replicate.mp ha'').2]
    exact (ha a (Multiset.mem_coe.mp ha')).1
  unfold demand
  refine (bind_card _ _ (N := R) ?_).trans ?_
  · intro a ha'
    rw [need,Multiset.card_replicate]
    exact (ha a (Multiset.mem_coe.mp ha')).2
  simpa using Nat.mul_le_mul_right R hn

theorem retained (hp : Packed G S p x w q s) (hs : ∀ e ∈ s, e.Valid G S m b) (P R : ℕ) :
    Supply G S p x w q m b P R (frequent s (P*R)) := by
  have hl := frequent_le s (P*R)
  refine ⟨fun e he => hs e (Multiset.mem_of_le hl he),fun _ h => frequent_count h,
    (bind_le _ hl).trans hp.part,?_⟩
  intro as hn ha
  have hd := demands_fit (s := frequent s (P*R)) (R := R) (fun _ h => frequent_count h)
    hn (fun a h => (ha a h).2)
  exact hp.edit (fun a h => (ha a h).1) (hd.trans hl)

theorem Supply.le (hs : Supply G S p x w q m b P R s) : covered s ≤ w.length := by
  simpa only [covered,Multiset.coe_card] using Multiset.card_le_card hs.part

theorem supply (hl : G.length ≤ L) (hw : Walk G p w q) (he : Legal S x w) (hn : w.length ≤ n*b)
    (m P R : ℕ) :
    ∃ s, Supply G S p x w q m b P R s ∧ s.toFinset.card ≤ types d L m b ∧
      w.length ≤ covered s + missed (small S m) x w + loss d L m b n P R := by
  obtain ⟨s,hp,hs,hc⟩ := pack m hw he hn
  have h := retained hp hs P R
  refine ⟨_,h,count_patterns hl h.valid,?_⟩
  have hk := rare_loss hs (P*R)
  have h₁ := Nat.mul_le_mul_left n (bases_le m hl)
  have h₂ := Nat.mul_le_mul_right b (Nat.mul_le_mul_right (P*R) (count_patterns hl hs))
  unfold loss
  omega

theorem tile_supply : TileSupply := by
  intro d G S p x w q m b n P R L hl hw he hn
  exact supply hl hw he hn m P R

end VASS.Ordinary.Travel.Pricing.Tiles
