import Proofs.Upper.Abundance.Growth

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

open Travel
variable {L D X B V : ℕ} {U : Finset (Fin d)} {i : Fin d}

open Linear

theorem Catalogue.size (h : Catalogue G C) (hl : G.length ≤ L) :
    single C ≤ Fintype.card I * L := by
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => L)
    (fun i _ => (h.simple i).length_le.trans hl))
  simp

theorem list_cycles (G : List (Arc d)) (hl : G.length ≤ L) :
    ∃ m, ∃ C : Fin m → List (Arc d), Catalogue G C ∧ m ≤ (L+1)^L := by
  obtain ⟨l,hm,he⟩ := cycle_list G
  exact ⟨l.length,l.get,⟨fun i => (he _).mp (l.get_mem i),
    fun a ha => List.mem_iff_get.mp ((he a).mpr ha)⟩,
    hm.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ hl) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hl))⟩

theorem abundance : Abundance := by
  obtain ⟨c,hc⟩ := rates
  refine ⟨c,?_⟩
  intro d G x y w L t hd hl hv hw b
  obtain ⟨m,C,h,hm⟩ := list_cycles G hl
  have h₁ := hc d L m hd hm
  have h₂ := h.size hl
  rw [Fintype.card_fin] at h₂
  have hb : rate d L (marginSize d m (L*L)) ≤ b := (Nat.le_add_left ..).trans h₁
  have hj := h.alternative hw hl hv t
  rw [Fintype.card_fin] at hj
  rcases hj with ⟨W,n,ha,he,hb',hn⟩ | ⟨f,hf,hg,hp,hs⟩
  · exact .inl ⟨m,C,W,n,h,by unfold b;omega,by unfold b;omega,ha,he,hb',hn⟩
  · exact .inr ⟨f,fun i => (hf i).trans ((Nat.le_add_right ..).trans hb),hg,hp,
      fun u v e => (hs u v e).trans (Nat.mul_le_mul_left _ hb)⟩

end VASS.Ordinary.Raw
