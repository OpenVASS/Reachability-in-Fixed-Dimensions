import Proofs.Upper.Abundance.Price
import Proofs.Upper.Raw.Inventory
import Proofs.Upper.Box.Capacity

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

open Travel
variable {L D X B V : ℕ} {U : Finset (Fin d)} {i : Fin d}

open Linear

def values (C : I → List (Arc d)) (j : Fin d) (i : I) := effect (C i) j

theorem read_values (C : I → List (Arc d)) (j : Fin d) (n : I → ℕ) :
    Linear.read (values C j) n = volume C n j := by simp [values,Linear.read,volume,mul_comm]

theorem prices (C : I → List (Arc d)) (n : I → ℕ) (f : Row d) :
    Linear.read (fun i => cost f (C i)) n = pairing f (volume C n) := by
  unfold Linear.read pairing volume cost
  simp only [pairing,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Catalogue.decompose (h : Catalogue G C) (hw : Run G x w y) :
    ∃ W n, Walk G x.pc W y.pc ∧ W.length ≤ G.length ∧
      Balance C W x y n ∧ ∀ j, effect w j = effect W j + volume C n j := by
  obtain ⟨W,cs,hW,hL,hc,hp⟩ := cycle_erasure _ _ _ _ hw.walk
  obtain ⟨n,_,he⟩ := h.tally cs hc
  have hj (i) : effect w i = effect W i + volume C n i := by
    rw [he,effect_perm hp,effect_append]
  exact ⟨W,n,hW,hW.length_le hL.of_append_left,
    fun i => by rw [hw.effect_eq,hj];omega,hj⟩

def rate (d L M : ℕ) := M+2*(L*(d*(M*L)))

theorem cut_cost (hw : Walk G p w q) (hW : Walk G p W q) (hL : W.length ≤ L)
    (he : ∀ j, effect w j = effect W j + volume C n j)
    (hl : G.length ≤ L) (hv : BoundUpdates G L) {f : Row d}
    (h : CycleNonnegative G f) (hf : ∀ i, (f i).natAbs ≤ B)
    (hc : Linear.read (fun i => cost f (C i)) n ≤ (t*B : ℕ)) :
    ∀ u v, w = u ++ v → (cost f u).natAbs ≤ (t+1)*rate d L B := by
  have hE (a : Arc d) (ha : a ∈ G) := pairing_bound hf (hv a ha)
  have hp := (cost_bound hW.subset hE).trans (Nat.mul_le_mul_right _ hL)
  rw [prices] at hc
  have heq : cost f w = cost f W + pairing f (volume C n) := by
    rw [cost,funext he,pairing_add];rfl
  rintro u v rfl
  obtain ⟨_,hu,hv'⟩ := hw.cut
  have h₁ := (h.loss hu hE)
  have h₂ := (h.loss hv' hE)
  have h₃ := Nat.mul_le_mul_right (d*(B*L)) hl
  rw [cost_append] at heq
  rw [rate,Nat.succ_mul,mul_add]
  omega

theorem Catalogue.alternative (h : Catalogue G C) (hw : Run G x w y)
    (hl : G.length ≤ L) (hv : BoundUpdates G L) (t : ℕ) :
    let B := marginSize d (Fintype.card I) (L*L)
    (∃ W n, Walk G x.pc W y.pc ∧ W.length ≤ L ∧ Balance C W x y n ∧ ∀ i, t ≤ n i) ∨
    ∃ f, (∀ i, (f i).natAbs ≤ B) ∧ LowCost G w f ((t+1)*rate d L B) := by
  intro B
  obtain ⟨W,n,hW,hL,hb,he⟩ := h.decompose hw
  have ha : Fits (L*L) (values C) := by
    intro j i
    obtain ⟨_,hc⟩ := (h.simple i).1
    exact (effect_bound hc.subset j L (fun _ hm => hv _ hm j)).trans
      (Nat.mul_le_mul_right _ ((h.simple i).length_le.trans hl))
  have ht := margin_alternative _ _ t n ha
  simp only [Fintype.card_fin] at ht
  rcases ht with ⟨m,hm,hk⟩ | ⟨f,hf,hg,⟨i,hi⟩,hk⟩
  · left
    refine ⟨W,m,hW,hL.trans hl,fun j => ?_,fun i => (hk i).1⟩
    rw [← read_values,hm,read_values];exact hb j
  · right
    have hpos : CycleNonnegative G f := by
      intro c hc
      obtain ⟨i,rfl⟩ := h.covers c hc
      exact hg i
    exact ⟨f,hf,hpos,⟨C i,h.simple i,hi⟩,cut_cost hw.walk hW (hL.trans hl) he hl hv hpos hf hk⟩

end VASS.Ordinary.Raw
