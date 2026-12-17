import Proofs.Upper.Base.Drop

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


theorem Base.test (h : Base k) :
    ∃ a, ∀ {d : ℕ} (s : Chain d) (L T : ℕ),
      0 < L → d ≤ L → Ready L s → Check k L (elementary a L) T s := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := visit_rule
  have he := elementary_start (id : ℕ → ℕ)
  obtain ⟨a,ha⟩ := (he.elementary f).pair (he.elementary g)
  refine ⟨a,?_⟩
  intro d s L T hl hd h
  have hL := (Nat.le_add_right L a).trans (elementary_ge a L)
  have hb := hl.trans_le hL
  induction s with
  | bridge x y =>
    exact .inl ⟨_,edge_valid hb (hd.trans hL) (fun i => (h i).trans hL)⟩
  | visit J =>
    rcases le_or_gt (cycleRank J.graph) k with hk|hk
    · obtain ⟨A,hA⟩ := hf J L T hl hd h hk
      exact .inl ⟨_,hA.enlarge (ha L).1⟩
    obtain ⟨hn,hv,hs,hw,hh⟩ := h
    rcases hg J L T hd hn hv hs hw hh with hp|⟨K,hK⟩
    · have hm := (Nat.le_add_right L g).trans (elementary_ge g L)
      obtain ⟨A,hA⟩ := encode (s := visit J) (T := T) (hl.trans_le hm) (hd.trans hm) hp
      exact .inl ⟨_,hA.enlarge (ha L).2⟩
    · have h₁ : (T+1)*elementary g L ≤ (T+1)*elementary a L :=
        Nat.mul_le_mul_left _ (ha L).2
      obtain ⟨r,hr,he,hm⟩ := lower hK (Nat.le_add_right L _) (h₁.trans (Nat.le_add_left _ L))
      exact .inr ⟨_,Drop.leaf hr hk,he,by rw [size,add_comm];omega⟩
  | join s r ih jh => exact Check.combine h hb (ih h.2.1) (jh h.2.2)

theorem Base.step (h : Base k) :
    ∃ c, ∀ {d : ℕ} (s : Chain d) (L : ℕ), s.Problem L →
      let M := elementary c L
      s.Closed M ∨ ∃ r, r.Problem M ∧ Drop k r s := by
  obtain ⟨a,ha⟩ := h.test
  obtain ⟨b,hb⟩ := uniform
  obtain ⟨c,hc⟩ := next_size a b
  refine ⟨c,?_⟩
  intro d s L h M
  let B := elementary a L
  let T := elementary b B
  let N := (T+1)*B
  have h₁ : T ≤ M := (hc L).1
  have h₂ : L+2*N ≤ M := (hc L).2
  have hL : L ≤ M := by omega
  have hB : L ≤ B := (Nat.le_add_right ..).trans (elementary_ge a L)
  rcases ha s L T h.positive h.dim h.ready with ⟨A,hA⟩ | ⟨r,he,hr,hs⟩
  · left
    have hs := h.size.trans hB
    have hx := Model.close hA (h.positive.trans_le hB) (h.dim.trans hB)
      hs (h.first.mono hB) (h.last.mono hB) (hb B).1
    exact Exec.weaken hx (((Nat.mul_le_mul_left _ hs).trans (hb B).2).trans h₁)
  · refine .inr ⟨r,⟨h.positive.trans_le hL,h.dim.trans hL,?_,?_,?_,?_⟩,he⟩
    · exact hs.trans ((Nat.add_le_add_right h.size (2*N)).trans h₂)
    · rw [he.first];exact h.first.mono hL
    · rw [he.last];exact h.last.mono hL
    · exact hr.mono (show L+N ≤ M by omega)

end VASS.Ordinary.Raw.Chain
