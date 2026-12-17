import Proofs.Upper.Room.Square

namespace VASS.Ordinary.Raw.Reward

open Chain

variable {d L F D E B K M N R b r w : ℕ} {J : Journey d} {π : Price d}
    {i j k : Fin d} {σ : ℤ} {P Q : ℕ → ℕ → ℕ → ℕ → Prop}

theorem binary (n : ℕ) :
    ∃ a, ∀ B R : ℕ, (a ≤ B ∨ R ≤ a) → n < 2^(B+1) ∨ 2^R ≤ n := by
  have hex : ∃ t : ℕ, n < 2^(t+1) := ⟨n,Nat.lt_two_pow_self.trans_le
    (Gap.exp_mono (Nat.le_succ _))⟩
  by_cases hn : n = 0
  · exact ⟨0,fun _ _ _ => .inl (hn ▸ Nat.pow_pos (by decide))⟩
  refine ⟨Nat.find hex,?_⟩
  intro B R h
  rcases h with h|h
  · exact .inl ((Nat.find_spec hex).trans_le (Gap.exp_mono (Nat.succ_le_succ h)))
  right
  cases R with
  | zero => rw [pow_zero];omega
  | succ R => exact le_of_not_gt (Nat.find_min hex (show R < Nat.find hex from h))

def AtFactor (P : ℕ → ℕ → ℕ → ℕ → Prop) (J : Journey d) (r w D : ℕ) :=
  ∃ g : Finset ℕ, g.card ≤ D ∧ ∀ B R, 2 ≤ B → D ≤ B → B^D ≤ R →
    Avoids g B R → D*R ≤ r → P r w B R → ∃ A : Model d, A.Realizes J (B^D) R

theorem AtFactor.enlarge (h : AtFactor P J r w D) (he : D ≤ E) :
    AtFactor P J r w E := by
  obtain ⟨g,hg,h'⟩ := h
  refine ⟨g,hg.trans he,?_⟩
  intro B R hb hd hr ha hc hp
  have hm := Nat.pow_le_pow_right (show 0 < B by omega) he
  obtain ⟨A,hA⟩ := h' B R hb (he.trans hd) (hm.trans hr) ha
    ((Nat.mul_le_mul_right _ he).trans hc) hp
  exact ⟨_,hA.enlarge hm⟩

theorem AtFactor.of_ports (h : HasPorts J D) : AtFactor P J r w D := by
  obtain ⟨g,hg,h'⟩ := h
  exact ⟨g,hg,fun B R hb hd hr ha _ _ => h' B R hb hd hr ha⟩

theorem AtFactor.combine (h : AtFactor P J r w D) (h' : AtFactor Q J r w E) :
    AtFactor (fun a b c d => P a b c d ∨ Q a b c d) J r w (D+E) := by
  obtain ⟨g,hg,hg'⟩ := h
  obtain ⟨f,hf,hf'⟩ := h'
  refine ⟨g ∪ f,(Finset.card_union_le ..).trans (Nat.add_le_add hg hf),?_⟩
  intro B R hb hd hr ha hc hp
  have hB : 0 < B := by omega
  rcases hp with hp|hp
  · have hm := Nat.pow_le_pow_right hB (Nat.le_add_right D E)
    obtain ⟨A,hA⟩ := hg' B R hb (by omega) (hm.trans hr)
      (fun n hn => ha n (Finset.mem_union_left f hn))
      ((Nat.mul_le_mul_right _ (by omega)).trans hc) hp
    exact ⟨_,hA.enlarge hm⟩
  · have hm := Nat.pow_le_pow_right hB (Nat.le_add_left E D)
    obtain ⟨A,hA⟩ := hf' B R hb (by omega) (hm.trans hr)
      (fun n hn => ha n (Finset.mem_union_right g hn))
      ((Nat.mul_le_mul_right _ (by omega)).trans hc) hp
    exact ⟨_,hA.enlarge hm⟩

end VASS.Ordinary.Raw.Reward
