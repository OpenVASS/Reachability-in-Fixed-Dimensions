import Proofs.Upper.Gap.Test

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


namespace Gap

variable {A C D P R U W : ℕ}

theorem prepare (h : GapPorts k) :
    ∃ c a, ∀ {d : ℕ} (s : Chain d) (L T : ℕ),
      0 < L → d ≤ L → Ready L s → Test k L c (elementary a L) T s := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨g,hg⟩ := visit_rule
  have he := elementary_start (id : ℕ → ℕ)
  obtain ⟨a,ha⟩ := (he.elementary c).pair (he.elementary g)
  refine ⟨c,a,?_⟩
  intro d s L T hl hd h
  have hL := (Nat.le_add_right L a).trans (elementary_ge a L)
  have hb := hl.trans_le hL
  induction s with
  | bridge x y =>
    exact from_valid (edge_valid hl hd h) hL hb
  | visit J =>
    rcases le_or_gt (cycleRank J.graph) k with hk|hk
    · obtain ⟨f,hf,hf'⟩ := hc J L hl hd h hk
      have hm := (ha L).1
      refine .inl ⟨f,by rw [size,mul_one];exact hf.trans hm,?_⟩
      intro B R hB hD hr hq
      have he := Nat.pow_le_pow_right (show 0 < B by omega) hm
      obtain ⟨A,hA⟩ := hf' B R hB (hm.trans hD) (he.trans hr) hq
      exact ⟨_,from_ports hA he⟩
    obtain ⟨hn,hv,hs,hw,hh⟩ := h
    rcases hg J L T hd hn hv hs hw hh with hp|⟨K,hK⟩
    · have hm := (Nat.le_add_right L g).trans (elementary_ge g L)
      obtain ⟨A,hA⟩ := encode (s := visit J) (T := T) (hl.trans_le hm) (hd.trans hm) hp
      exact from_valid hA (ha L).2 hb
    · have h₁ : (T+1)*elementary g L ≤ (T+1)*elementary a L :=
        Nat.mul_le_mul_left _ (ha L).2
      obtain ⟨r,hr,he,hm⟩ := lower hK (Nat.le_add_right L _) (h₁.trans (Nat.le_add_left _ L))
      exact .inr ⟨_,Drop.leaf hr hk,he,by rw [size,add_comm];omega⟩
  | join s r ih jh => exact Test.join h (ih h.2.1) (jh h.2.2)

end Gap
end VASS.Ordinary.Raw.Chain
