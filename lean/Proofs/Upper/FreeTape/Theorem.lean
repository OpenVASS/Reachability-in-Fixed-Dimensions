import Proofs.Upper.FreeTape.Split

namespace VASS.Ordinary.Raw.Reward.Layers

open Bounds Tape

theorem size_grains (c : ℕ) : ∃ a, ∀ L,
    let B := elementary c L
    let P := L*Nat.factorial (B*L)
    P+(B+1)+Line.dataSize (costBound P B) ≤ elementary a L := by
  have h := elementary_start (id : ℕ → ℕ)
  have hb := h.elementary c
  have hn := hb.mul h
  have hf := (hn.pow hn).lower (b := fun L => Nat.factorial (elementary c L*L))
    (fun L => Nat.factorial_le_pow _)
  have hp := h.mul hf
  have hh := hp.mul hb
  have hk := (hb.add hh).add hh
  have h₂ := (Within.const 2).mul hk
  exact (hp.add (hb.add (.const 1))).add (((Within.const 1).add h₂).add (h₂.mul hk))

theorem free_tape : FreeTape := by
  obtain ⟨c,hc⟩ := scheme_two
  obtain ⟨a,ha⟩ := size_grains c
  refine ⟨a,?_⟩
  intro d G π i j L x y w hL hd hl hv hr hp ho hw K
  let B := elementary c L
  let P := L*Nat.factorial (B*L)
  have hK : P+(B+1)+Line.dataSize (costBound P B) ≤ K := ha L
  have hb : L ≤ B := (Nat.le_add_right ..).trans (elementary_ge ..)
  obtain ⟨m,n,t,hm,hn,hm',hn',_,he⟩ := ho
  let p := n*Nat.factorial (B*L)
  let q := m*Nat.factorial (B*L)
  have h₁ : p ≤ P := Nat.mul_le_mul_right _ hn'
  have h₂ : q ≤ P := Nat.mul_le_mul_right _ hm'
  have h₃ : costBound p B ≤ costBound P B := by
    have := Nat.mul_le_mul_right B h₁
    unfold costBound;omega
  have h₄ : Line.dataSize (costBound p B) ≤ K := by
    have hh := Nat.mul_le_mul_left 2 h₃
    have := Nat.mul_le_mul hh h₃
    unfold Line.dataSize at *
    omega
  have h₅ : BoundUpdates G (costBound p B) :=
    fun _ h l => (hv _ h l).trans (hb.trans (by unfold costBound;omega))
  have hg : Grains G π i j p q B := by
    intro u b hu hlen
    have hh := hu.mono (Price.free_subset π G)
    have hs := (effect_bound hh.subset i L (fun _ e => hv _ e i)).trans
      (Nat.mul_le_mul_right _ hlen)
    exact expand hn hs (weighted he hu)
  have h₆ : cycleRank (unpaid π G) ≤ 2 := by
    change cycleRank (π.free G) ≤ 2
    have := hp.rank;omega
  have h₇ {x y w} (hr' : Run (unpaid π G) x w y) : Flat (unpaid π G) x y B :=
    hc _ _ _ _ L hd ((π.free_length G).trans hl)
      (fun _ e => hv _ (π.free_subset G e)) h₆ hr'
  obtain ⟨A,hA,h⟩ := Tape.split hp hg (hL.trans_le hb) h₅ h₄ h₇ hw
  exact ⟨p,q,A,Nat.mul_pos hn (Nat.factorial_pos _),h₁.trans (by omega),
    Nat.mul_pos hm (Nat.factorial_pos _),h₂.trans (by omega),
    hA.trans (Nat.mul_le_mul_left _ (by omega)),h⟩

end VASS.Ordinary.Raw.Reward.Layers
