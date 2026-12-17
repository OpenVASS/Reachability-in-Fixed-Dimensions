import Proofs.Upper.Room.Split

namespace VASS.Ordinary.Raw.Reward

open Chain

variable {d L F D E B K M N R b r w : ℕ} {J : Journey d} {π : Price d}
    {i j k : Fin d} {σ : ℤ} {P Q : ℕ → ℕ → ℕ → ℕ → Prop}

def expense (L D M b : ℕ) := L+D+M+cutoff b+(b+b)+16

theorem close (hd : d ≤ L) (hv : BoundUpdates J.graph L)
    (h : AtFactor SmallFactor J r w D) (hD : 0 < D)
    (hf : Flat J.graph J.start J.finish ((r+1)*M))
    (hl : ∀ R, cutoff b ≤ R → 2^R ≤ r → 2^R ≤ w → ∃ A : Model d, A.Realizes J (b+b) R) :
    HasPorts J (expense L D M b) := by
  let N := expense L D M b
  obtain ⟨a,ha⟩ := binary r
  obtain ⟨c,hc⟩ := binary w
  obtain ⟨g,hg,hg'⟩ := h
  refine ⟨insert (r/D) (insert a (insert c g)),?_,?_⟩
  · have := Finset.card_insert_le c g
    have := Finset.card_insert_le a (insert c g)
    have := Finset.card_insert_le (r/D) (insert a (insert c g))
    unfold expense
    omega
  intro B R hb hn hr hx
  change N ≤ B at hn
  change B^N ≤ R at hr
  have he : L+D+M+cutoff b+(b+b)+16 ≤ N := le_rfl
  rcases hx _ (Finset.mem_insert_self ..) with h|h
  · have h₀ : r < (B+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (by omega)
    have h₁ : (r+1)*M ≤ B^4 := Price.scale_le hb (by omega) (by omega) h₀
    exact Flat.small hf hv hd (by omega) (by omega) (by decide : 0 < 4) h₁ (by omega) R
  have h₀ : D*R ≤ r := by rw [mul_comm];exact (Nat.le_div_iff_mul_le hD).mp h
  have h₁ := ha B R (hx a (by simp))
  have h₂ := hc B R (hx c (by simp))
  have h₃ := Gap.power (by omega : 0 < N) hn
  by_cases hp : 2^R ≤ r ∧ 2^R ≤ w
  · obtain ⟨A,hA⟩ := hl R (by omega) hp.1 hp.2
    exact ⟨A,hA.enlarge (by omega : b+b ≤ B^N)⟩
  have hs : SmallFactor r w B R := by unfold SmallFactor;tauto
  have hm := Nat.pow_le_pow_right (show 0 < B by omega) (show D ≤ N by omega)
  obtain ⟨A,hA⟩ := hg' B R hb (by omega) (hm.trans hr) (fun n h => hx n (by simp [h])) h₀ hs
  exact ⟨A,hA.enlarge hm⟩

end VASS.Ordinary.Raw.Reward
